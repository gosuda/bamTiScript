use super::*;
use std::io::Cursor;

fn frame(value: &Value) -> Vec<u8> {
    let encoded = serde_json::to_vec(value).expect("json");
    let mut framed = format!("Content-Length: {}\r\n\r\n", encoded.len()).into_bytes();
    framed.extend_from_slice(&encoded);
    framed
}

fn read_all(bytes: &[u8]) -> Vec<Value> {
    let mut cursor = Cursor::new(bytes);
    let mut messages = Vec::new();
    while let Ok(Some(raw)) = read_message(&mut cursor) {
        messages.push(serde_json::from_slice(&raw).expect("json"));
    }
    messages
}

fn initialize(root: &Path) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {
            "capabilities": {},
            "rootUri": path_to_uri(root)
        }
    })
}

fn results_with_id<'a>(messages: &'a [Value], id: &Value) -> Vec<&'a Value> {
    messages
        .iter()
        .filter(|message| message.get("id") == Some(id))
        .collect()
}

fn run_session(root: &Path, input: Vec<u8>) -> (Exit, Vec<Value>) {
    let mut output = Vec::new();
    let exit = run(Cursor::new(input), &mut output, root).expect("run");
    (exit, read_all(&output))
}

fn lifecycle_traffic(root: &Path, extra: &[Value]) -> (Exit, Vec<Value>) {
    let mut input = Vec::new();
    input.extend(frame(&initialize(root)));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    for message in extra {
        input.extend(frame(message));
    }
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 99,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    run_session(root, input)
}

fn open_document(uri: &str, text: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "typescript",
                "version": 1,
                "text": text
            }
        }
    })
}

fn change_document(uri: &str, version: u64, changes: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": uri, "version": version },
            "contentChanges": changes
        }
    })
}

#[test]
fn incremental_sync_and_extended_lsp_requests_round_trip() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("app.ts");
    let initial = "function greet(name: string): string {\n  return name;\n}\ngreet(\"hi\");\n";
    std::fs::write(&file, initial).expect("seed");
    let uri = path_to_uri(&file);
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, initial),
            change_document(
                &uri,
                2,
                json!([{
                    "range": {
                        "start": { "line": 3, "character": 7 },
                        "end": { "line": 3, "character": 9 }
                    },
                    "text": "world"
                }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 10,
                "method": "textDocument/prepareRename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 10 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 11,
                "method": "textDocument/signatureHelp",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 3, "character": 7 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 12,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 13,
                "method": "textDocument/documentHighlight",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 10 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 14,
                "method": "textDocument/diagnostic",
                "params": { "textDocument": { "uri": uri } }
            }),
        ],
    );
    let prep = results_with_id(&messages, &json!(10));
    assert_eq!(prep[0]["result"]["placeholder"], json!("greet"));
    let sig = results_with_id(&messages, &json!(11));
    assert_eq!(sig[0]["result"]["activeParameter"], json!(0));
    assert!(
        sig[0]["result"]["signatures"][0]["label"]
            .as_str()
            .is_some_and(|s| s.contains("greet"))
    );
    let syms = results_with_id(&messages, &json!(12));
    assert!(
        syms[0]["result"]
            .as_array()
            .is_some_and(|arr| arr.iter().any(|item| item["name"] == "greet"))
    );
    let hl = results_with_id(&messages, &json!(13));
    assert_eq!(hl[0]["result"].as_array().map(Vec::len), Some(2));
    let pull = results_with_id(&messages, &json!(14));
    assert_eq!(pull[0]["result"]["kind"], json!("full"));
}
