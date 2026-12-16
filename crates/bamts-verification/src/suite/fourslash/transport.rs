use std::{
    io::{self, Write},
    path::Path,
};

use bamts_cli::api_server::{ChannelInput, Reaped, serve_reaped};
use serde::Serialize;
use serde_json::{Value, json};

use super::{fixture::Document, invalid};
use crate::{
    Result,
    suite::{OUTPUT_CAP_BYTES, TempDir, is_safe_logical_path},
};

#[derive(Serialize)]
pub(super) struct Query {
    pub method: &'static str,
    pub params: Value,
}

#[derive(Default)]
struct Output(Vec<u8>);

impl Write for Output {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > OUTPUT_CAP_BYTES - self.0.len() {
            return Err(io::Error::other("fourslash response exceeds output cap"));
        }
        self.0.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn exchange(root: &Path, files: &[Document], queries: &[Query]) -> Result<Output> {
    let mut bytes = Vec::new();
    let mut id = 0usize;
    let mut request = |method: &str, params: &Value| -> Result<()> {
        id += 1;
        let body = serde_json::to_vec(&json!({"id":id,"method":method,"params":params}))
            .map_err(|e| invalid(e.to_string()))?;
        write!(bytes, "Content-Length: {}\r\n\r\n", body.len())
            .map_err(|e| invalid(e.to_string()))?;
        if body.len() > OUTPUT_CAP_BYTES.saturating_sub(bytes.len()) {
            return Err(invalid("fourslash requests exceed the lane limit"));
        }
        bytes.extend_from_slice(&body);
        Ok(())
    };
    request("initialize", &json!({"root": root}))?;
    for file in files {
        request(
            "service/open",
            &json!({"path":file.path,"text":file.text.as_str(),"version":1}),
        )?;
    }
    for query in queries {
        request(query.method, &query.params)?;
    }
    request("shutdown", &Value::Null)?;
    let mut output = Output::default();
    let mut log = Output::default();
    let (served, reader) = serve_reaped(ChannelInput::from_bytes(bytes), &mut output, &mut log);
    served.map_err(|e| invalid(e.to_string()))?;
    if !matches!(reader, Reaped::Joined(Ok(()))) || !log.0.is_empty() {
        return Err(invalid(format!(
            "API reader {reader:?}: {}",
            String::from_utf8_lossy(&log.0)
        )));
    }
    Ok(output)
}

fn read_reply(bytes: &mut &[u8], id: usize) -> Result<Value> {
    let end = bytes
        .windows(4)
        .position(|b| b == b"\r\n\r\n")
        .ok_or_else(|| invalid(format!("missing response {id}")))?;
    let length = bytes[..end]
        .strip_prefix(b"Content-Length: ")
        .and_then(|field| std::str::from_utf8(field).ok())
        .and_then(|field| field.parse::<usize>().ok())
        .ok_or_else(|| invalid("invalid response length"))?;
    let (body, rest) = bytes[end + 4..]
        .split_at_checked(length)
        .ok_or_else(|| invalid("truncated response"))?;
    *bytes = rest;
    let mut response: Value = serde_json::from_slice(body).map_err(|e| invalid(e.to_string()))?;
    if response["jsonrpc"] != "2.0" || response["id"] != id || response.get("error").is_some() {
        return Err(invalid(format!("API response {id}: {response}")));
    }
    response
        .get_mut("result")
        .map(Value::take)
        .ok_or_else(|| invalid("missing result"))
}

fn relative_paths(root: &Path, value: &mut Value) -> Result<()> {
    match value {
        Value::Array(items) => items
            .iter_mut()
            .try_for_each(|item| relative_paths(root, item)),
        Value::Object(fields) => {
            if let Some(path) = fields.get_mut("path") {
                let relative = path
                    .as_str()
                    .and_then(|s| Path::new(s).strip_prefix(root).ok())
                    .and_then(Path::to_str)
                    .ok_or_else(|| invalid("service returned a path outside its root"))?;
                let relative = relative.replace(std::path::MAIN_SEPARATOR, "/");
                if !is_safe_logical_path(&relative) {
                    return Err(invalid("invalid document path"));
                }
                *path = Value::String(relative);
            }
            fields
                .values_mut()
                .try_for_each(|item| relative_paths(root, item))
        }
        _ => Ok(()),
    }
}

pub(super) fn query(files: &[Document], queries: &[Query]) -> Result<Vec<Value>> {
    let scratch = TempDir::new("fourslash-api")?;
    let root = scratch
        .path()
        .canonicalize()
        .map_err(|e| invalid(e.to_string()))?;
    let output = exchange(&root, files, queries)?;
    let mut bytes = output.0.as_slice();
    let mut id = 0;
    let mut next = || {
        id += 1;
        read_reply(&mut bytes, id)
    };
    let init = next()?;
    if init["root"].as_str().map(Path::new) != Some(&root) {
        return Err(invalid("API root mismatch"));
    }
    for file in files {
        let mut opened = next()?;
        relative_paths(&root, &mut opened)?;
        if opened["path"] != file.path || opened["version"] != 1 || opened["open"] != true {
            return Err(invalid(format!("API did not open `{}`", file.path)));
        }
    }
    let mut results = Vec::with_capacity(queries.len());
    for _ in queries {
        let mut result = next()?;
        relative_paths(&root, &mut result)?;
        results.push(result);
    }
    if !next()?.is_null() || !bytes.is_empty() {
        return Err(invalid("invalid API shutdown or extra response"));
    }
    Ok(results)
}
