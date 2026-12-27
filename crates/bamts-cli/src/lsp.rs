//! Stdio LSP 3.17 adapter over [`bamts_compiler::service::ServiceState`].
//!
//! Checking stays in the compiler service. This module frames JSON-RPC,
//! maps document sync onto open/update/close, and forwards queries.

use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead, Read, Write},
    path::{Path, PathBuf},
    sync::Arc,
};

use bamts_compiler::checker::SymbolKind;
use bamts_compiler::diagnostic::DiagnosticSeverity;
use bamts_compiler::project::canonical::canonicalize;
use bamts_compiler::service::{
    DiagnosticEntry, DocumentSnapshot, Location, ServiceError, ServiceState,
    filesystem::{FileSystemError, OsFileSystem},
};
use bamts_compiler::source::{SourceText, TextRange, Utf16Pos};
use serde_json::{Value, json};

const MAX_MESSAGE_BYTES: usize = 16 * 1024 * 1024;
const MAX_HEADER_BYTES: usize = 8 * 1024;
const REQUEST_CANCELLED: i32 = -32800;

/// How the stdio loop finished.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Exit {
    /// Client sent `shutdown` then `exit`.
    Shutdown,
    /// Client sent `exit` without `shutdown`, or the stream ended uncleanly.
    Unrequested,
}

/// Runs one LSP session on `input`/`output` confined to `root`.
pub fn run(input: impl BufRead, output: impl Write, root: impl AsRef<Path>) -> io::Result<Exit> {
    let mut session = Session::new(root.as_ref())?;
    session.serve(input, output)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Lifecycle {
    AwaitingInitialize,
    AwaitingInitialized,
    Running,
    ShutdownRequested,
    Exited(Exit),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum RequestId {
    Null,
    Signed(i64),
    Unsigned(u64),
    String(String),
}

impl RequestId {
    fn parse(value: &Value) -> Option<Self> {
        match value {
            Value::Null => Some(Self::Null),
            Value::String(value) => Some(Self::String(value.clone())),
            Value::Number(value) => value
                .as_i64()
                .map(Self::Signed)
                .or_else(|| value.as_u64().map(Self::Unsigned)),
            _ => None,
        }
    }

    fn value(&self) -> Value {
        match self {
            Self::Null => Value::Null,
            Self::Signed(value) => json!(value),
            Self::Unsigned(value) => json!(value),
            Self::String(value) => json!(value),
        }
    }
}

struct Incoming {
    id: Option<RequestId>,
    method: String,
    params: Value,
}

struct Session {
    state: ServiceState<OsFileSystem>,
    snapshots: BTreeMap<PathBuf, Arc<DocumentSnapshot>>,
    process_root: PathBuf,
    workspace_root: PathBuf,
    lifecycle: Lifecycle,
    cancelled: BTreeSet<RequestId>,
    current_request: Option<RequestId>,
}

impl Session {
    fn new(root: &Path) -> io::Result<Self> {
        let process_root = canonicalize(root)?;
        let filesystem = OsFileSystem::new(&process_root).map_err(fs_io)?;
        Ok(Self {
            state: ServiceState::new(filesystem),
            snapshots: BTreeMap::new(),
            workspace_root: process_root.clone(),
            process_root,
            lifecycle: Lifecycle::AwaitingInitialize,
            cancelled: BTreeSet::new(),
            current_request: None,
        })
    }

    fn serve(&mut self, mut input: impl BufRead, mut output: impl Write) -> io::Result<Exit> {
        loop {
            let Some(raw) = read_message(&mut input)? else {
                return Ok(match self.lifecycle {
                    Lifecycle::Exited(exit) => exit,
                    Lifecycle::ShutdownRequested => Exit::Shutdown,
                    Lifecycle::AwaitingInitialize
                    | Lifecycle::AwaitingInitialized
                    | Lifecycle::Running => Exit::Unrequested,
                });
            };
            let parsed: Value = match serde_json::from_slice(&raw) {
                Ok(value) => value,
                Err(_) => {
                    write_json(
                        &mut output,
                        &error_response(Value::Null, -32700, "Parse error"),
                    )?;
                    continue;
                }
            };
            let responses = match validate_message(&parsed) {
                Ok(message) => self.dispatch(message),
                Err(response) => Some(vec![response]),
            };
            if let Some(responses) = responses {
                for response in responses {
                    write_json(&mut output, &response)?;
                }
            }
            if let Lifecycle::Exited(exit) = self.lifecycle {
                return Ok(exit);
            }
        }
    }

    fn dispatch(&mut self, message: Incoming) -> Option<Vec<Value>> {
        if message.method == "exit" {
            return self.exit(message.id, &message.params);
        }
        if message.method == "$/cancelRequest" {
            return self.cancel(message.id, &message.params);
        }

        match message.id {
            Some(id) => Some(vec![self.dispatch_request(
                id,
                &message.method,
                &message.params,
            )]),
            None => self.dispatch_notification(&message.method, &message.params),
        }
    }

    fn dispatch_request(&mut self, id: RequestId, method: &str, params: &Value) -> Value {
        if self.cancelled.remove(&id) {
            return error_response(id.value(), REQUEST_CANCELLED, "Request cancelled");
        }
        if matches!(
            method,
            "initialized"
                | "textDocument/didOpen"
                | "textDocument/didChange"
                | "textDocument/didClose"
                | "textDocument/didSave"
                | "workspace/didChangeWatchedFiles"
        ) {
            return error_response(id.value(), -32600, "LSP notification sent as a request");
        }
        self.current_request = Some(id.clone());
        let response = match self.lifecycle {
            Lifecycle::AwaitingInitialize => {
                if method == "initialize" {
                    self.initialize(id.value(), params)
                } else {
                    error_response(id.value(), -32002, "Server not initialized")
                }
            }
            Lifecycle::AwaitingInitialized => {
                if method == "initialize" {
                    error_response(id.value(), -32600, "Initialize request already received")
                } else {
                    error_response(id.value(), -32002, "Server not initialized")
                }
            }
            Lifecycle::Running => match method {
                "initialize" => {
                    error_response(id.value(), -32600, "Initialize request already received")
                }
                "shutdown" => {
                    self.lifecycle = Lifecycle::ShutdownRequested;
                    json!({ "jsonrpc": "2.0", "id": id.value(), "result": Value::Null })
                }
                "textDocument/completion" => self.completion(id.value(), params),
                "textDocument/definition" => self.definition(id.value(), params),
                "textDocument/hover" => self.hover(id.value(), params),
                "textDocument/references" => self.references(id.value(), params),
                "textDocument/prepareRename" => self.prepare_rename(id.value(), params),
                "textDocument/rename" => self.rename(id.value(), params),
                "textDocument/signatureHelp" => self.signature_help(id.value(), params),
                "textDocument/documentSymbol" => self.document_symbol(id.value(), params),
                "textDocument/documentHighlight" => self.document_highlight(id.value(), params),
                "textDocument/codeAction" => self.code_action(id.value(), params),
                "textDocument/diagnostic" => self.pull_diagnostic(id.value(), params),
                _ => error_response(id.value(), -32601, "Method not found"),
            },
            Lifecycle::ShutdownRequested | Lifecycle::Exited(_) => {
                error_response(id.value(), -32600, "Server has shut down")
            }
        };
        self.current_request = None;
        if self.cancelled.remove(&id) {
            error_response(id.value(), REQUEST_CANCELLED, "Request cancelled")
        } else {
            response
        }
    }

    fn dispatch_notification(&mut self, method: &str, params: &Value) -> Option<Vec<Value>> {
        match self.lifecycle {
            Lifecycle::AwaitingInitialize => None,
            Lifecycle::AwaitingInitialized => {
                if method == "initialized" {
                    self.lifecycle = Lifecycle::Running;
                    None
                } else {
                    None
                }
            }
            Lifecycle::Running => match method {
                "textDocument/didOpen" => self.did_open(params),
                "textDocument/didChange" => self.did_change(params),
                "textDocument/didClose" => self.did_close(params),
                "textDocument/didSave" => self.did_save(params),
                "workspace/didChangeWatchedFiles" => self.did_change_watched_files(params),
                "initialize" | "shutdown" => Some(vec![invalid_params_notification(format!(
                    "{method} must be sent as a request"
                ))]),
                // LSP 3.17: servers must ignore notifications they do not understand.
                _ => None,
            },
            Lifecycle::ShutdownRequested | Lifecycle::Exited(_) => None,
        }
    }

    fn initialize(&mut self, id: Value, params: &Value) -> Value {
        let root = match initialize_root(params, &self.process_root) {
            Ok(root) => root,
            Err(message) => return error_response(id, -32602, &message),
        };
        let filesystem = match OsFileSystem::new(&root) {
            Ok(filesystem) => filesystem,
            Err(error) => return error_response(id, -32603, &error.to_string()),
        };
        self.workspace_root = root.clone();
        self.state = ServiceState::new(filesystem);
        self.state.set_resolution_root(root);
        self.snapshots.clear();
        self.lifecycle = Lifecycle::AwaitingInitialized;
        json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": {
                "capabilities": {
                    "positionEncoding": "utf-16",
                    "textDocumentSync": {
                        "openClose": true,
                        "change": 2,
                        "save": { "includeText": false }
                    },
                    "completionProvider": { "triggerCharacters": [".", "\"", "'", "/"] },
                    "signatureHelpProvider": { "triggerCharacters": ["(", ","] },
                    "definitionProvider": true,
                    "hoverProvider": true,
                    "referencesProvider": true,
                    "renameProvider": { "prepareProvider": true },
                    "documentSymbolProvider": true,
                    "documentHighlightProvider": true,
                    "codeActionProvider": { "codeActionKinds": ["quickfix"] },
                    "diagnosticProvider": {
                        "interFileDependencies": true,
                        "workspaceDiagnostics": false
                    }
                },
                "serverInfo": { "name": "bamts-lsp", "version": "0.2.0" }
            }
        })
    }

    fn exit(&mut self, id: Option<RequestId>, params: &Value) -> Option<Vec<Value>> {
        if let Some(id) = id {
            return Some(vec![error_response(
                id.value(),
                -32600,
                "exit must be a notification",
            )]);
        }
        if !params.is_null() {
            return Some(vec![invalid_params_notification(
                "exit does not accept params".to_owned(),
            )]);
        }
        let exit = if self.lifecycle == Lifecycle::ShutdownRequested {
            Exit::Shutdown
        } else {
            Exit::Unrequested
        };
        self.lifecycle = Lifecycle::Exited(exit);
        None
    }

    fn cancel(&mut self, id: Option<RequestId>, params: &Value) -> Option<Vec<Value>> {
        if let Some(id) = id {
            return Some(vec![error_response(
                id.value(),
                -32600,
                "$/cancelRequest must be a notification",
            )]);
        }
        let Some(value) = params.get("id") else {
            return Some(vec![invalid_params_notification(
                "$/cancelRequest requires an id".to_owned(),
            )]);
        };
        let Some(cancelled) = RequestId::parse(value) else {
            return Some(vec![invalid_params_notification(
                "$/cancelRequest id must be a string or integer".to_owned(),
            )]);
        };
        if self.current_request.as_ref() == Some(&cancelled) || self.current_request.is_none() {
            self.cancelled.insert(cancelled);
        }
        None
    }

    fn document_path(&self, uri: &str) -> Result<PathBuf, String> {
        let path = uri_to_path(uri)?;
        canonicalize_confined(&path, &self.workspace_root)
    }

    fn did_open(&mut self, params: &Value) -> Option<Vec<Value>> {
        let Some(doc) = params.get("textDocument") else {
            return Some(vec![invalid_params_notification(
                "didOpen requires textDocument".to_owned(),
            )]);
        };
        let (Some(uri), Some(text)) = (
            doc.get("uri").and_then(Value::as_str),
            doc.get("text").and_then(Value::as_str),
        ) else {
            return Some(vec![invalid_params_notification(
                "didOpen requires uri and text".to_owned(),
            )]);
        };
        let Some(version) = doc.get("version").and_then(Value::as_u64) else {
            return Some(vec![invalid_params_notification(
                "didOpen requires an integer version".to_owned(),
            )]);
        };
        let path = match self.document_path(uri) {
            Ok(path) => path,
            Err(message) => return Some(vec![invalid_params_notification(message)]),
        };
        match self.state.open(&path, text, version) {
            Ok(snapshot) => {
                self.snapshots
                    .insert(snapshot.path().to_path_buf(), snapshot);
                Some(self.publish_with_dirty_importers(&path))
            }
            Err(error) => Some(vec![show_message(&error)]),
        }
    }

    fn did_change(&mut self, params: &Value) -> Option<Vec<Value>> {
        let Some(doc) = params.get("textDocument") else {
            return Some(vec![invalid_params_notification(
                "didChange requires textDocument".to_owned(),
            )]);
        };
        let (Some(uri), Some(version)) = (
            doc.get("uri").and_then(Value::as_str),
            doc.get("version").and_then(Value::as_u64),
        ) else {
            return Some(vec![invalid_params_notification(
                "didChange requires uri and version".to_owned(),
            )]);
        };
        let Some(changes) = params.get("contentChanges").and_then(Value::as_array) else {
            return Some(vec![invalid_params_notification(
                "didChange requires contentChanges".to_owned(),
            )]);
        };
        if changes.is_empty() {
            return Some(vec![invalid_params_notification(
                "didChange requires at least one content change".to_owned(),
            )]);
        }
        let path = match self.document_path(uri) {
            Ok(path) => path,
            Err(message) => return Some(vec![invalid_params_notification(message)]),
        };
        let base_text = self
            .snapshots
            .get(&path)
            .map(|snap| snap.source().source_text().as_str().to_owned());
        let next_text = match apply_incremental_changes(base_text, changes) {
            Ok(text) => text,
            Err(message) => return Some(vec![invalid_params_notification(message)]),
        };
        match self.state.update(&path, next_text, version) {
            Ok(snapshot) => {
                self.snapshots
                    .insert(snapshot.path().to_path_buf(), snapshot);
                Some(self.publish_with_dirty_importers(&path))
            }
            Err(error) => {
                // Republish the last good set so the editor and the server
                // stay coherent instead of silently diverging on a failed
                // recomputation.
                let mut notifications = vec![show_message(&error)];
                if self.snapshots.contains_key(&path) {
                    notifications.push(self.publish_diagnostics(&path));
                }
                Some(notifications)
            }
        }
    }

    fn did_close(&mut self, params: &Value) -> Option<Vec<Value>> {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|doc| doc.get("uri"))
            .and_then(Value::as_str)
        else {
            return Some(vec![invalid_params_notification(
                "didClose requires a uri".to_owned(),
            )]);
        };
        let path = match self.document_path(uri) {
            Ok(path) => path,
            Err(message) => return Some(vec![invalid_params_notification(message)]),
        };
        let canonical_uri = path_to_uri(&path);
        match self.state.close(&path) {
            Ok(()) => {
                self.snapshots.remove(&path);
                let mut notifications = vec![json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/publishDiagnostics",
                    "params": { "uri": canonical_uri, "diagnostics": [] }
                })];
                for dirty in self.state.take_dirty_importers() {
                    if let Some(updated) = self.state.snapshot().document(&dirty) {
                        self.snapshots
                            .insert(dirty.clone(), Arc::new(updated.clone()));
                    }
                    notifications.push(self.publish_diagnostics(&dirty));
                }
                Some(notifications)
            }
            // A failed close leaves the document open server-side, so the
            // published set must not be cleared while state disagrees.
            Err(error) => Some(vec![show_message(&error)]),
        }
    }
    fn publish_diagnostics(&mut self, path: &Path) -> Value {
        let uri = path_to_uri(path);
        let entries = match self.state.diagnostics(path) {
            Ok(entries) => entries,
            Err(_) => self
                .snapshots
                .get(path)
                .map(|snapshot| {
                    snapshot
                        .diagnostics()
                        .iter()
                        .map(|diagnostic| DiagnosticEntry {
                            path: snapshot.path().to_path_buf(),
                            range: diagnostic.range(),
                            code: diagnostic.code().as_str(),
                            severity: diagnostic.severity(),
                            message: diagnostic.message().to_owned(),
                        })
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default(),
        };
        let diagnostics = entries
            .iter()
            .filter_map(|entry| self.lsp_diagnostic(entry))
            .collect::<Vec<_>>();
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/publishDiagnostics",
            "params": { "uri": uri, "diagnostics": diagnostics }
        })
    }

    fn publish_with_dirty_importers(&mut self, primary: &Path) -> Vec<Value> {
        let mut notifications = vec![self.publish_diagnostics(primary)];
        for dirty in self.state.take_dirty_importers() {
            if dirty == primary {
                continue;
            }
            if let Some(updated) = self.state.snapshot().document(&dirty) {
                self.snapshots
                    .insert(dirty.clone(), Arc::new(updated.clone()));
            }
            notifications.push(self.publish_diagnostics(&dirty));
        }
        notifications
    }

    fn did_save(&mut self, params: &Value) -> Option<Vec<Value>> {
        let uri = params
            .get("textDocument")
            .and_then(|doc| doc.get("uri"))
            .and_then(Value::as_str)?;
        if let Ok(path) = self.document_path(uri)
            && path
                .file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|name| name == "tsconfig.json" || name == "bamts.toml")
        {
            self.state.reload_workspace_configs();
        }
        self.drain_dirty_notifications()
    }

    fn did_change_watched_files(&mut self, _params: &Value) -> Option<Vec<Value>> {
        self.state.reload_workspace_configs();
        self.drain_dirty_notifications()
    }

    fn drain_dirty_notifications(&mut self) -> Option<Vec<Value>> {
        let dirty = self.state.take_dirty_importers();
        if dirty.is_empty() {
            return None;
        }
        let mut notifications = Vec::with_capacity(dirty.len());
        for importer in dirty {
            if let Some(updated) = self.state.snapshot().document(&importer) {
                self.snapshots
                    .insert(importer.clone(), Arc::new(updated.clone()));
            }
            notifications.push(self.publish_diagnostics(&importer));
        }
        Some(notifications)
    }

    fn lsp_diagnostic(&self, entry: &DiagnosticEntry) -> Option<Value> {
        let snapshot = self.snapshots.get(&entry.path)?;
        let range = lsp_range(snapshot.source().source_text(), entry.range)?;
        let severity = match entry.severity {
            DiagnosticSeverity::Error => 1,
            DiagnosticSeverity::Warning => 2,
        };
        let mut payload = json!({
            "range": range,
            "severity": severity,
            "code": entry.code,
            "source": "bamts",
            "message": entry.message
        });
        if matches!(
            entry.code,
            "BAMTS-W067" | "BAMTS-W068" | "BAMTS-W069" | "BAMTS-W070" | "6133" | "6196" | "7027"
        ) {
            payload["tags"] = json!([1]);
        }
        Some(payload)
    }

    fn completion(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        match self.state.completions(&path, position) {
            Ok(items) => {
                let snapshot = self.snapshots.get(&path);
                let result: Vec<Value> = items
                    .into_iter()
                    .map(|item| {
                        let mut value = json!({
                            "label": item.name,
                            "kind": completion_kind(item.kind)
                        });
                        if let Some(snapshot) = snapshot
                            && let Some(range) =
                                lsp_range(snapshot.source().source_text(), item.replacement)
                        {
                            value["textEdit"] = json!({
                                "range": range,
                                "newText": item.name
                            });
                        }
                        value
                    })
                    .collect();
                json!({ "jsonrpc": "2.0", "id": id, "result": result })
            }
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn definition(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        match self.state.definition(&path, position) {
            Ok(Some(location)) => json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": self.lsp_location(&location)
            }),
            Ok(None) => json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null }),
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn hover(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        match self.state.quick_info(&path, position) {
            Ok(Some(info)) => {
                let mut result = json!({
                    "contents": { "kind": "plaintext", "value": info.display() }
                });
                if let Some(snapshot) = self.snapshots.get(&path)
                    && let Some(range) = lsp_range(snapshot.source().source_text(), info.range)
                {
                    result["range"] = range;
                }
                json!({ "jsonrpc": "2.0", "id": id, "result": result })
            }
            Ok(None) => json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null }),
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn references(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        let include_declaration = params
            .get("context")
            .and_then(|context| context.get("includeDeclaration"))
            .and_then(Value::as_bool)
            .unwrap_or(true);
        match self.state.references(&path, position) {
            Ok(mut locations) => {
                if !include_declaration {
                    locations.retain(|location| !location.is_declaration);
                }
                let result: Vec<Value> = locations
                    .iter()
                    .filter_map(|location| self.lsp_location(location))
                    .collect();
                json!({ "jsonrpc": "2.0", "id": id, "result": result })
            }
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn rename(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        let Some(new_name) = params.get("newName").and_then(Value::as_str) else {
            return error_response(id, -32602, "Invalid params");
        };
        match self.state.rename(&path, position, new_name) {
            Ok(result) => {
                let mut grouped: BTreeMap<String, Vec<(Utf16Pos, Utf16Pos, Value, String)>> =
                    BTreeMap::new();
                for edit in result.edit.edits {
                    let Some(snapshot) = self.snapshots.get(&edit.path) else {
                        continue;
                    };
                    let Some(range) = lsp_range(snapshot.source().source_text(), edit.range) else {
                        continue;
                    };
                    let uri = path_to_uri(&edit.path);
                    grouped.entry(uri).or_default().push((
                        edit.range.start(),
                        edit.range.end(),
                        range,
                        edit.replacement,
                    ));
                }
                let mut changes = serde_json::Map::new();
                for (uri, mut edits) in grouped {
                    edits.sort_by(|left, right| {
                        right.0.cmp(&left.0).then_with(|| right.1.cmp(&left.1))
                    });
                    edits.dedup_by(|left, right| left.0 == right.0 && left.1 == right.1);
                    let serialized = edits
                        .into_iter()
                        .map(|(_, _, range, new_text)| json!({ "range": range, "newText": new_text }))
                        .collect::<Vec<_>>();
                    changes.insert(uri, Value::Array(serialized));
                }
                json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": { "changes": changes }
                })
            }
            // Unavailability is a null result per the rename contract:
            // clients gray out the affordance rather than raise an error.
            Err(ServiceError::RenameUnavailable) => {
                json!({ "jsonrpc": "2.0", "id": id, "result": null })
            }
            Err(ServiceError::InvalidRename(message)) => error_response(id, -32602, &message),
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn prepare_rename(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        let Some(snapshot) = self.snapshots.get(&path).cloned() else {
            return json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null });
        };
        match self.state.quick_info(&path, position) {
            Ok(Some(info)) => {
                let Some(range) = lsp_range(snapshot.source().source_text(), info.range) else {
                    return json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null });
                };
                json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "result": {
                        "range": range,
                        "placeholder": info.name
                    }
                })
            }
            Ok(None) => json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null }),
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn signature_help(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        let Some(snapshot) = self.snapshots.get(&path).cloned() else {
            return json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null });
        };
        if snapshot
            .source()
            .source_text()
            .utf16_to_byte(position)
            .is_err()
        {
            return error_response(id, -32602, "Invalid params");
        }
        let Some((callee_utf16, commas)) = resolve_signature_call_site(snapshot.source(), position)
        else {
            return json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null });
        };
        match self.state.quick_info(&path, callee_utf16) {
            Ok(Some(info)) => json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "signatures": [{
                        "label": info.display()
                    }],
                    "activeSignature": 0,
                    "activeParameter": commas
                }
            }),
            Ok(None) => json!({ "jsonrpc": "2.0", "id": id, "result": Value::Null }),
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn document_symbol(&mut self, id: Value, params: &Value) -> Value {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|doc| doc.get("uri"))
            .and_then(Value::as_str)
        else {
            return error_response(id, -32602, "Invalid params");
        };
        let Ok(path) = self.document_path(uri) else {
            return error_response(id, -32602, "Invalid params");
        };
        let Some(snapshot) = self.snapshots.get(&path) else {
            return error_response(id, -32602, "Document not open");
        };
        let source_text = snapshot.source().source_text();
        let symbols: Vec<Value> = snapshot
            .semantic()
            .symbols()
            .iter()
            .filter(|sym| {
                !matches!(
                    sym.kind(),
                    SymbolKind::IntrinsicValue | SymbolKind::IntrinsicType
                ) && !sym.range().is_empty()
            })
            .filter_map(|sym| {
                let range = lsp_range(source_text, sym.range())?;
                Some(json!({
                    "name": sym.name(),
                    "kind": symbol_kind_lsp(sym.kind()),
                    "range": range,
                    "selectionRange": range
                }))
            })
            .collect();
        json!({ "jsonrpc": "2.0", "id": id, "result": symbols })
    }

    fn document_highlight(&mut self, id: Value, params: &Value) -> Value {
        let Some((path, position)) = self.doc_position(params) else {
            return error_response(id, -32602, "Invalid params");
        };
        let Some(snapshot) = self.snapshots.get(&path).cloned() else {
            return json!({ "jsonrpc": "2.0", "id": id, "result": [] });
        };
        match self.state.references(&path, position) {
            Ok(locations) => {
                let highlights: Vec<Value> = locations
                    .into_iter()
                    .filter(|loc| loc.path == path)
                    .filter_map(|loc| {
                        let range = lsp_range(snapshot.source().source_text(), loc.range)?;
                        let kind = if loc.is_declaration { 3 } else { 2 };
                        Some(json!({ "range": range, "kind": kind }))
                    })
                    .collect();
                json!({ "jsonrpc": "2.0", "id": id, "result": highlights })
            }
            Err(error) => error_response(id, -32603, &error.to_string()),
        }
    }

    fn code_action(&mut self, id: Value, params: &Value) -> Value {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|doc| doc.get("uri"))
            .and_then(Value::as_str)
        else {
            return error_response(id, -32602, "Invalid params");
        };
        let Ok(path) = self.document_path(uri) else {
            return error_response(id, -32602, "Invalid params");
        };
        let Some(snapshot) = self.snapshots.get(&path) else {
            return error_response(id, -32602, "Document not open");
        };
        let Some(req_range) = params.get("range") else {
            return error_response(id, -32602, "Invalid params");
        };
        let req_start_line = req_range
            .get("start")
            .and_then(|s| s.get("line"))
            .and_then(Value::as_u64);
        let req_end_line = req_range
            .get("end")
            .and_then(|s| s.get("line"))
            .and_then(Value::as_u64)
            .or(req_start_line);
        let source_text = snapshot.source().source_text();
        let canonical_uri = path_to_uri(&path);
        let mut actions = Vec::new();
        for diag in snapshot.diagnostics() {
            let Some(rule) = bamts_compiler::lint::rule_by_code(diag.code().as_str()) else {
                continue;
            };
            let Ok((diag_start_line, _)) = source_text.line_column(diag.range().start()) else {
                continue;
            };
            let diag_end_line = source_text
                .line_column(diag.range().end())
                .map_or(diag_start_line, |(line, _)| line);
            if let (Some(req_start), Some(req_end)) = (req_start_line, req_end_line) {
                let d_start = u64::try_from(diag_start_line).unwrap_or(u64::MAX);
                let d_end = u64::try_from(diag_end_line).unwrap_or(d_start);
                if d_end < req_start || d_start > req_end {
                    continue;
                }
            }
            let indent = line_leading_indent(source_text.as_str(), diag_start_line);
            let insert_pos = json!({ "line": diag_start_line, "character": 0 });
            let edit_range = json!({ "start": insert_pos, "end": insert_pos });
            let slug = rule.id().slug();
            let guidance = rule.sound_alternative();
            actions.push(json!({
                "title": format!("Suppress `{slug}` on next line ({guidance})"),
                "kind": "quickfix",
                "edit": {
                    "changes": {
                        canonical_uri.clone(): [{
                            "range": edit_range,
                            "newText": format!("{indent}// bamts-allow: {slug}\n")
                        }]
                    }
                }
            }));
        }
        json!({ "jsonrpc": "2.0", "id": id, "result": actions })
    }

    fn pull_diagnostic(&mut self, id: Value, params: &Value) -> Value {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|doc| doc.get("uri"))
            .and_then(Value::as_str)
        else {
            return error_response(id, -32602, "Invalid params");
        };
        let Ok(path) = self.document_path(uri) else {
            return error_response(id, -32602, "Invalid params");
        };
        let version = self.snapshots.get(&path).map_or(0, |snap| snap.version());
        let items = self
            .state
            .diagnostics(&path)
            .unwrap_or_default()
            .iter()
            .filter_map(|entry| self.lsp_diagnostic(entry))
            .collect::<Vec<_>>();
        let result_id = compute_diagnostic_result_id(version, &items);
        if params
            .get("previousResultId")
            .and_then(Value::as_str)
            .is_some_and(|prev| prev == result_id)
        {
            return json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": {
                    "kind": "unchanged",
                    "resultId": result_id
                }
            });
        }
        json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": {
                "kind": "full",
                "resultId": result_id,
                "items": items
            }
        })
    }

    fn lsp_location(&self, location: &Location) -> Option<Value> {
        let snapshot = self.snapshots.get(&location.path)?;
        let range = lsp_range(snapshot.source().source_text(), location.range)?;
        Some(json!({
            "uri": path_to_uri(&location.path),
            "range": range
        }))
    }

    fn doc_position(&self, params: &Value) -> Option<(PathBuf, Utf16Pos)> {
        let uri = params
            .get("textDocument")
            .and_then(|doc| doc.get("uri"))
            .and_then(Value::as_str)?;
        let position = params.get("position")?;
        let path = self.document_path(uri).ok()?;
        let line = u32::try_from(position.get("line").and_then(Value::as_u64)?).ok()?;
        let character = u32::try_from(position.get("character").and_then(Value::as_u64)?).ok()?;
        let snapshot = self.snapshots.get(&path)?;
        let position = lsp_position(snapshot.source().source_text().as_str(), line, character)?;
        Some((path.clone(), position))
    }
}

fn lsp_range(source: &SourceText, range: TextRange) -> Option<Value> {
    let (start_line, start_character) = source.line_column(range.start()).ok()?;
    let (end_line, end_character) = source.line_column(range.end()).ok()?;
    Some(json!({
        "start": { "line": start_line, "character": start_character },
        "end": { "line": end_line, "character": end_character }
    }))
}

fn lsp_position(source: &str, line: u32, character: u32) -> Option<Utf16Pos> {
    let requested_line = usize::try_from(line).ok()?;
    let requested_character = usize::try_from(character).ok()?;
    let mut current_line = 0usize;
    let mut current_character = 0usize;
    let mut utf16 = 0usize;
    let mut chars = source.chars().peekable();

    loop {
        let Some(ch) = chars.next() else {
            return (current_line == requested_line).then_some(Utf16Pos::new(utf16));
        };
        let ends_line = matches!(ch, '\r' | '\n' | '\u{2028}' | '\u{2029}');
        if current_line == requested_line && ends_line {
            return Some(Utf16Pos::new(utf16));
        }
        if ends_line {
            let width = if ch == '\r' && chars.peek() == Some(&'\n') {
                chars.next();
                2
            } else {
                1
            };
            utf16 += width;
            current_line += 1;
            current_character = 0;
            continue;
        }

        let width = ch.len_utf16();
        if current_line == requested_line {
            if current_character == requested_character {
                return Some(Utf16Pos::new(utf16));
            }
            if current_character < requested_character
                && requested_character < current_character + width
            {
                return None;
            }
            current_character += width;
        }
        utf16 += width;
    }
}

fn apply_incremental_changes(base: Option<String>, changes: &[Value]) -> Result<String, String> {
    let mut current = base.unwrap_or_default();
    for change in changes {
        let Some(text) = change.get("text").and_then(Value::as_str) else {
            return Err("content change requires text".to_owned());
        };
        if let Some(range_val) = change.get("range") {
            let Some(range_obj) = range_val.as_object() else {
                return Err("content change range must be an object".to_owned());
            };
            let start = range_obj
                .get("start")
                .ok_or_else(|| "range requires start".to_owned())?;
            let end = range_obj
                .get("end")
                .ok_or_else(|| "range requires end".to_owned())?;
            let start_line = u32::try_from(
                start
                    .get("line")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| "range.start.line must be u32".to_owned())?,
            )
            .map_err(|_| "range.start.line overflow".to_owned())?;
            let start_char = u32::try_from(
                start
                    .get("character")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| "range.start.character must be u32".to_owned())?,
            )
            .map_err(|_| "range.start.character overflow".to_owned())?;
            let end_line = u32::try_from(
                end.get("line")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| "range.end.line must be u32".to_owned())?,
            )
            .map_err(|_| "range.end.line overflow".to_owned())?;
            let end_char = u32::try_from(
                end.get("character")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| "range.end.character must be u32".to_owned())?,
            )
            .map_err(|_| "range.end.character overflow".to_owned())?;

            if (end_line, end_char) < (start_line, start_char) {
                return Err("incremental edit range end precedes start".to_owned());
            }
            let start_byte =
                lsp_position_byte(&current, start_line, start_char).ok_or_else(|| {
                    "incremental edit start splits a UTF-16 pair or exceeds buffer".to_owned()
                })?;
            let end_byte = lsp_position_byte(&current, end_line, end_char).ok_or_else(|| {
                "incremental edit end splits a UTF-16 pair or exceeds buffer".to_owned()
            })?;
            current.replace_range(start_byte..end_byte, text);
        } else if change.get("rangeLength").is_some() {
            return Err("rangeLength without range is not a valid LSP change".to_owned());
        } else {
            current = text.to_owned();
        }
    }
    Ok(current)
}

fn lsp_position_byte(text: &str, target_line: u32, target_char: u32) -> Option<usize> {
    let mut current_line = 0u32;
    let mut line_start_byte = 0usize;
    let bytes = text.as_bytes();
    let mut idx = 0usize;
    while current_line < target_line {
        if idx >= bytes.len() {
            return None;
        }
        match bytes[idx] {
            b'\r' => {
                idx += 1;
                if idx < bytes.len() && bytes[idx] == b'\n' {
                    idx += 1;
                }
                current_line += 1;
                line_start_byte = idx;
            }
            b'\n' => {
                idx += 1;
                current_line += 1;
                line_start_byte = idx;
            }
            0xE2 if idx + 2 < bytes.len()
                && bytes[idx + 1] == 0x80
                && (bytes[idx + 2] == 0xA8 || bytes[idx + 2] == 0xA9) =>
            {
                idx += 3;
                current_line += 1;
                line_start_byte = idx;
            }
            _ => idx += 1,
        }
    }
    let mut utf16_col = 0u32;
    for (rel_byte, ch) in text[line_start_byte..].char_indices() {
        if utf16_col == target_char {
            return Some(line_start_byte + rel_byte);
        }
        if matches!(ch, '\r' | '\n' | '\u{2028}' | '\u{2029}') {
            return Some(line_start_byte + rel_byte);
        }
        let width = u32::try_from(ch.len_utf16()).ok()?;
        utf16_col = utf16_col.checked_add(width)?;
        if utf16_col > target_char {
            return None;
        }
    }
    (utf16_col <= target_char).then_some(text.len())
}

fn line_leading_indent(text: &str, target_line: usize) -> &str {
    let Some(start_byte) = u32::try_from(target_line)
        .ok()
        .and_then(|line| lsp_position_byte(text, line, 0))
    else {
        return "";
    };
    let rest = &text[start_byte..];
    let indent_len = rest
        .bytes()
        .take_while(|byte| matches!(byte, b' ' | b'\t'))
        .count();
    &rest[..indent_len]
}

fn compute_diagnostic_result_id(version: u64, items: &[Value]) -> String {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in version.to_le_bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    if let Ok(encoded) = serde_json::to_vec(items) {
        for byte in encoded {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0100_0000_01b3);
        }
    }
    format!("bamts-v{version}-{hash:016x}")
}

fn resolve_signature_call_site(
    source: &bamts_compiler::syntax::SourceFile,
    position: Utf16Pos,
) -> Option<(Utf16Pos, u32)> {
    use bamts_compiler::syntax::TokenKind;

    let significant = source
        .tokens()
        .iter()
        .filter(|tok| {
            !tok.is_missing()
                && tok.range().start() < position
                && !matches!(
                    tok.kind(),
                    TokenKind::Whitespace
                        | TokenKind::LineComment
                        | TokenKind::BlockComment
                        | TokenKind::Shebang
                        | TokenKind::EndOfFile
                )
        })
        .collect::<Vec<_>>();

    let mut depth = 0i32;
    let mut open_idx = None;
    for (idx, tok) in significant.iter().enumerate().rev() {
        match tok.kind() {
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => depth += 1,
            TokenKind::LParen if depth == 0 => {
                open_idx = Some(idx);
                break;
            }
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth -= 1,
            _ => {}
        }
    }
    let open_idx = open_idx?;
    if open_idx == 0 {
        return None;
    }

    let mut callee_idx = open_idx - 1;
    let closing_angles = match significant[callee_idx].kind() {
        TokenKind::GreaterThan => 1i32,
        TokenKind::GreaterGreater => 2,
        TokenKind::GreaterGreaterGreater => 3,
        _ => 0,
    };
    if closing_angles > 0 {
        let mut angle_depth = closing_angles;
        let mut matched_less = None;
        let mut cursor = callee_idx;
        while cursor > 0 {
            cursor -= 1;
            match significant[cursor].kind() {
                TokenKind::GreaterThan => angle_depth += 1,
                TokenKind::GreaterGreater => angle_depth += 2,
                TokenKind::GreaterGreaterGreater => angle_depth += 3,
                TokenKind::LessThan => {
                    angle_depth -= 1;
                    if angle_depth == 0 {
                        matched_less = Some(cursor);
                        break;
                    }
                }
                TokenKind::Semicolon | TokenKind::LBrace | TokenKind::RBrace => break,
                _ => {}
            }
        }
        if let Some(less_idx) = matched_less {
            if less_idx == 0 {
                return None;
            }
            callee_idx = less_idx - 1;
        }
    }

    let callee_utf16 = significant[callee_idx].range().start();
    let args_slice = &significant[open_idx + 1..];
    let mut commas = 0u32;
    let mut group_depth = 0i32;
    let mut i = 0usize;
    while i < args_slice.len() {
        match args_slice[i].kind() {
            TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::LBrace
            | TokenKind::TemplateHead => {
                group_depth += 1;
            }
            TokenKind::RParen
            | TokenKind::RBracket
            | TokenKind::RBrace
            | TokenKind::TemplateTail => {
                group_depth = (group_depth - 1).max(0);
            }
            TokenKind::LessThan if group_depth == 0 => {
                if let Some(end) = type_argument_end(args_slice, i) {
                    i = end;
                    continue;
                }
            }
            TokenKind::Comma if group_depth == 0 => commas += 1,
            _ => {}
        }
        i += 1;
    }

    Some((callee_utf16, commas))
}

fn type_argument_end(tokens: &[&bamts_compiler::syntax::Token], start: usize) -> Option<usize> {
    use bamts_compiler::syntax::TokenKind;

    if start > 0
        && !matches!(
            tokens[start - 1].kind(),
            TokenKind::Identifier
                | TokenKind::EscapedReservedWord
                | TokenKind::PrivateIdentifier
                | TokenKind::RBracket
                | TokenKind::RParen
                | TokenKind::GreaterThan
                | TokenKind::GreaterGreater
                | TokenKind::GreaterGreaterGreater
                | TokenKind::Comma
        )
    {
        return None;
    }
    let mut angle = 0i32;
    let mut group = 0i32;
    let mut close = None;
    for idx in start..tokens.len() {
        match tokens[idx].kind() {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => group += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                if group == 0 {
                    return None;
                }
                group -= 1;
            }
            _ if group > 0 => {}
            TokenKind::LessThan => angle += 1,
            kind @ (TokenKind::GreaterThan
            | TokenKind::GreaterGreater
            | TokenKind::GreaterGreaterGreater) => {
                angle -= match kind {
                    TokenKind::GreaterThan => 1,
                    TokenKind::GreaterGreater => 2,
                    _ => 3,
                };
                if angle < 0 {
                    return None;
                }
                if angle == 0 {
                    close = Some(idx);
                    break;
                }
            }
            TokenKind::Semicolon
            | TokenKind::Eq
            | TokenKind::EqEq
            | TokenKind::EqEqEq
            | TokenKind::BangEq
            | TokenKind::BangEqEq
            | TokenKind::PlusEq
            | TokenKind::MinusEq
            | TokenKind::StarEq
            | TokenKind::StarStar
            | TokenKind::StarStarEq
            | TokenKind::Slash
            | TokenKind::SlashEq
            | TokenKind::Percent
            | TokenKind::PercentEq
            | TokenKind::Caret
            | TokenKind::CaretEq
            | TokenKind::AmpAmp
            | TokenKind::AmpAmpEq
            | TokenKind::PipePipe
            | TokenKind::PipePipeEq
            | TokenKind::QuestionQuestion
            | TokenKind::QuestionQuestionEq
            | TokenKind::QuestionDot
            | TokenKind::Bang
            | TokenKind::Tilde
            | TokenKind::PlusPlus
            | TokenKind::MinusMinus
            | TokenKind::LessLess
            | TokenKind::LessLessEq
            | TokenKind::LessThanEq
            | TokenKind::GreaterThanEq
            | TokenKind::GreaterGreaterEq
            | TokenKind::GreaterGreaterGreaterEq
            | TokenKind::Star
            | TokenKind::At => return None,
            TokenKind::Plus | TokenKind::Minus
                if idx > 0
                    && matches!(
                        tokens[idx - 1].kind(),
                        TokenKind::Identifier
                            | TokenKind::EscapedReservedWord
                            | TokenKind::PrivateIdentifier
                            | TokenKind::NumericLiteral
                            | TokenKind::BigIntLiteral
                            | TokenKind::StringLiteral
                            | TokenKind::RegularExpressionLiteral
                            | TokenKind::NoSubstitutionTemplate
                            | TokenKind::TemplateTail
                            | TokenKind::KwTrue
                            | TokenKind::KwFalse
                            | TokenKind::KwNull
                            | TokenKind::GreaterThan
                            | TokenKind::GreaterGreater
                            | TokenKind::GreaterGreaterGreater
                    ) =>
            {
                return None;
            }
            TokenKind::Comma
                if idx > 0
                    && matches!(
                        tokens[idx - 1].kind(),
                        TokenKind::LessThan | TokenKind::Comma
                    ) =>
            {
                return None;
            }
            _ => {}
        }
    }
    let close = close?;
    if close == start + 1 {
        return None;
    }
    if matches!(tokens[close - 1].kind(), TokenKind::Comma) {
        return None;
    }
    let after = tokens.get(close + 1)?;
    if !matches!(
        after.kind(),
        TokenKind::LParen
            | TokenKind::RParen
            | TokenKind::RBracket
            | TokenKind::RBrace
            | TokenKind::Dot
            | TokenKind::QuestionDot
            | TokenKind::Comma
            | TokenKind::Semicolon
            | TokenKind::Colon
            | TokenKind::Question
            | TokenKind::Arrow
            | TokenKind::Star
            | TokenKind::StarStar
            | TokenKind::Slash
            | TokenKind::Percent
            | TokenKind::LessThanEq
            | TokenKind::GreaterThanEq
            | TokenKind::LessLess
            | TokenKind::GreaterGreater
            | TokenKind::GreaterGreaterGreater
            | TokenKind::Eq
            | TokenKind::EqEq
            | TokenKind::EqEqEq
            | TokenKind::BangEq
            | TokenKind::BangEqEq
            | TokenKind::Amp
            | TokenKind::AmpAmp
            | TokenKind::Pipe
            | TokenKind::PipePipe
            | TokenKind::Caret
            | TokenKind::QuestionQuestion
            | TokenKind::PlusEq
            | TokenKind::MinusEq
            | TokenKind::StarEq
            | TokenKind::StarStarEq
            | TokenKind::SlashEq
            | TokenKind::PercentEq
            | TokenKind::LessLessEq
            | TokenKind::GreaterGreaterEq
            | TokenKind::GreaterGreaterGreaterEq
            | TokenKind::AmpEq
            | TokenKind::AmpAmpEq
            | TokenKind::PipeEq
            | TokenKind::PipePipeEq
            | TokenKind::CaretEq
            | TokenKind::QuestionQuestionEq
            | TokenKind::NoSubstitutionTemplate
            | TokenKind::TemplateHead
            | TokenKind::KwAs
            | TokenKind::KwSatisfies
            | TokenKind::KwInstanceof
            | TokenKind::KwIn
            | TokenKind::KwExtends
            | TokenKind::KwIs
    ) {
        return None;
    }
    Some(close + 1)
}

fn completion_kind(kind: SymbolKind) -> u32 {
    match kind {
        SymbolKind::Function => 3,
        SymbolKind::Class => 7,
        SymbolKind::Interface | SymbolKind::IntrinsicType => 8,
        SymbolKind::Namespace | SymbolKind::Import => 9,
        SymbolKind::Enum => 13,
        SymbolKind::EnumMember => 20,
        SymbolKind::Variable(bamts_compiler::syntax::VariableKind::Const) => 21,
        SymbolKind::TypeParameter | SymbolKind::TypeAlias => 25,
        SymbolKind::Variable(_) | SymbolKind::Parameter | SymbolKind::IntrinsicValue => 6,
    }
}

fn symbol_kind_lsp(kind: SymbolKind) -> u32 {
    match kind {
        SymbolKind::Namespace => 3,
        SymbolKind::Class => 5,
        SymbolKind::Interface | SymbolKind::IntrinsicType => 11,
        SymbolKind::Function => 12,
        SymbolKind::Variable(bamts_compiler::syntax::VariableKind::Const) => 14,
        SymbolKind::Enum => 10,
        SymbolKind::EnumMember => 22,
        SymbolKind::TypeParameter | SymbolKind::TypeAlias => 26,
        SymbolKind::Variable(_)
        | SymbolKind::Parameter
        | SymbolKind::IntrinsicValue
        | SymbolKind::Import => 13,
    }
}

fn uri_to_path(uri: &str) -> Result<PathBuf, String> {
    let rest = uri
        .strip_prefix("file://")
        .ok_or_else(|| format!("unsupported URI scheme: {uri}"))?;
    // RFC 8089: only the empty authority and `localhost` denote this
    // machine. Any other authority is a remote file; treating it as a
    // relative path would read and write under the server's working
    // directory instead.
    let path = match rest.split_once('/') {
        Some(("", path)) => path,
        Some(("localhost", path)) => path,
        Some((authority, _)) => {
            return Err(format!("nonlocal file URI authority: {authority}"));
        }
        None => return Err("file URI has no path".to_owned()),
    };
    let decoded = percent_decode(&format!("/{path}"))?;
    Ok(path_from_uri_text(decoded))
}

/// The file-system path that a decoded URI path names.
///
/// RFC 8089 spells a Windows drive path as `/C:/dir/file.ts`; clients that
/// percent-encode the colon send `/c:/dir/file.ts` after decoding. The leading
/// slash is not part of the path. Everywhere else the text is the path.
#[cfg(windows)]
fn path_from_uri_text(decoded: String) -> PathBuf {
    match drive_colon_index(&decoded) {
        Some(_) => PathBuf::from(&decoded[1..]),
        None => PathBuf::from(decoded),
    }
}

#[cfg(not(windows))]
fn path_from_uri_text(decoded: String) -> PathBuf {
    PathBuf::from(decoded)
}

/// The URI path text of `path`: segments are separated by `/`, and a Windows
/// drive path gains the leading slash that RFC 8089 puts before the drive letter.
#[cfg(windows)]
fn uri_path_text(path: &Path) -> String {
    let text = path.to_string_lossy().replace('\\', "/");
    let rooted = format!("/{text}");
    if drive_colon_index(&rooted).is_some() {
        rooted
    } else {
        text
    }
}

#[cfg(not(windows))]
fn uri_path_text(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

/// The byte index of the colon in a leading `/X:` drive designator that is
/// followed by `/` or ends the text.
#[cfg(windows)]
fn drive_colon_index(text: &str) -> Option<usize> {
    match text.as_bytes() {
        [b'/', drive, b':'] | [b'/', drive, b':', b'/', ..] if drive.is_ascii_alphabetic() => {
            Some(2)
        }
        _ => None,
    }
}

#[cfg(not(windows))]
fn drive_colon_index(_text: &str) -> Option<usize> {
    None
}

fn path_to_uri(path: &Path) -> String {
    let text = uri_path_text(path);
    let drive_colon = drive_colon_index(&text);
    let mut encoded = String::from("file://");
    for (index, ch) in text.char_indices() {
        match ch {
            'A'..='Z' | 'a'..='z' | '0'..='9' | '/' | '_' | '-' | '.' | '~' => encoded.push(ch),
            ':' if Some(index) == drive_colon => encoded.push(ch),
            _ => {
                for byte in ch.encode_utf8(&mut [0; 4]).bytes() {
                    encoded.push_str(&format!("%{byte:02X}"));
                }
            }
        }
    }
    encoded
}

fn percent_decode(input: &str) -> Result<String, String> {
    let mut output = Vec::new();
    let bytes = input.as_bytes();
    let mut index = 0;
    while index < bytes.len() {
        match bytes[index] {
            b'%' => {
                let hex = bytes
                    .get(index + 1..index + 3)
                    .ok_or_else(|| "truncated percent-encoding".to_owned())?;
                let text =
                    std::str::from_utf8(hex).map_err(|_| "invalid percent-encoding".to_owned())?;
                let value = u8::from_str_radix(text, 16)
                    .map_err(|_| "invalid percent-encoding".to_owned())?;
                output.push(value);
                index += 3;
            }
            byte => {
                output.push(byte);
                index += 1;
            }
        }
    }
    String::from_utf8(output).map_err(|_| "URI path is not UTF-8".to_owned())
}

fn read_message(input: &mut impl BufRead) -> io::Result<Option<Vec<u8>>> {
    let mut content_length = None;
    let mut header_bytes = 0;
    loop {
        let mut header = String::new();
        // Bound the read itself so a peer cannot grow an unterminated line.
        let remaining = (MAX_HEADER_BYTES - header_bytes + 1) as u64;
        let read = input.take(remaining).read_line(&mut header)?;
        if read == 0 {
            return if header_bytes == 0 {
                Ok(None)
            } else {
                Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "stream ended inside an LSP header",
                ))
            };
        }
        header_bytes += read;
        if header_bytes > MAX_HEADER_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "LSP header exceeds 8 KiB",
            ));
        }
        let header = header.trim_end_matches(['\r', '\n']);
        if header.is_empty() {
            break;
        }
        let Some((name, value)) = header.split_once(':') else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "LSP header line has no separator",
            ));
        };
        if name.eq_ignore_ascii_case("Content-Length") {
            if content_length.is_some() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "duplicate Content-Length",
                ));
            }
            content_length = Some(
                value
                    .trim()
                    .parse::<usize>()
                    .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?,
            );
        }
    }
    let Some(length) = content_length else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "missing Content-Length",
        ));
    };
    if length > MAX_MESSAGE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "LSP message exceeds 16 MiB",
        ));
    }
    let mut body = vec![0; length];
    input.read_exact(&mut body)?;
    Ok(Some(body))
}

fn write_json(output: &mut impl Write, value: &Value) -> io::Result<()> {
    let encoded = serde_json::to_vec(value)?;
    write!(output, "Content-Length: {}\r\n\r\n", encoded.len())?;
    output.write_all(&encoded)?;
    output.flush()
}

fn error_response(id: Value, code: i32, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": { "code": code, "message": message }
    })
}

fn invalid_params_notification(message: String) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "window/showMessage",
        "params": { "type": 1, "message": message }
    })
}

/// Validates the JSON-RPC 2.0 envelope of one decoded message.
///
/// LSP traffic is object-shaped requests (with `id`) and notifications
/// (without). Anything else — arrays, responses, wrong `jsonrpc` version,
/// non-string methods, malformed ids, unstructured params — is rejected with
/// the JSON-RPC "Invalid Request" error so the failure is deterministic
/// instead of silently interpreted.
fn validate_message(message: &Value) -> Result<Incoming, Value> {
    let invalid = |message: &str, id: Option<&RequestId>| {
        error_response(id.map_or(Value::Null, RequestId::value), -32600, message)
    };
    let Some(object) = message.as_object() else {
        return Err(invalid("Invalid Request: expected a JSON object", None));
    };
    // The id is parsed first so every later rejection can echo it back and
    // let clients correlate the failure; a malformed id answers as null.
    let id = object
        .get("id")
        .map(|value| {
            RequestId::parse(value).ok_or_else(|| {
                invalid(
                    "Invalid Request: id must be a string, integer, or null",
                    None,
                )
            })
        })
        .transpose()?;
    if object.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return Err(invalid(
            "Invalid Request: jsonrpc must be \"2.0\"",
            id.as_ref(),
        ));
    }
    let Some(method) = object.get("method").and_then(Value::as_str) else {
        return Err(invalid(
            "Invalid Request: method must be a string",
            id.as_ref(),
        ));
    };
    let params = match object.get("params") {
        None | Some(Value::Null) => Value::Null,
        Some(params @ (Value::Object(_) | Value::Array(_))) => params.clone(),
        Some(_) => {
            return Err(invalid(
                "Invalid Request: params must be structured",
                id.as_ref(),
            ));
        }
    };
    Ok(Incoming {
        id,
        method: method.to_owned(),
        params,
    })
}

/// Resolves the initialize root against the process root.
///
/// Precedence follows the protocol's evolution: `rootUri` first, the first
/// `workspaceFolders` entry when a modern client omits rootUri, legacy
/// `rootPath` next, and the process root when nothing names a workspace.
/// The resolved path is canonicalized and must remain within `root`.
fn initialize_root(params: &Value, process_root: &Path) -> Result<PathBuf, String> {
    if let Some(root_uri) = params.get("rootUri").filter(|value| !value.is_null()) {
        let uri = root_uri
            .as_str()
            .ok_or_else(|| "rootUri must be a string or null".to_owned())?;
        let path = uri_to_path(uri)?;
        return canonicalize_confined(&path, process_root);
    }
    if let Some(folder) = params
        .get("workspaceFolders")
        .and_then(Value::as_array)
        .and_then(|folders| folders.first())
    {
        let uri = folder
            .get("uri")
            .and_then(Value::as_str)
            .ok_or_else(|| "workspace folder requires a uri".to_owned())?;
        let path = uri_to_path(uri)?;
        return canonicalize_confined(&path, process_root);
    }
    if let Some(root_path) = params.get("rootPath").filter(|value| !value.is_null()) {
        let path = root_path
            .as_str()
            .ok_or_else(|| "rootPath must be a string or null".to_owned())?;
        return canonicalize_confined(Path::new(path), process_root);
    }
    Ok(process_root.to_path_buf())
}

/// Canonicalizes `path` and requires the result to stay within `root`.
///
/// Symlinks are resolved by canonicalization, so a link that escapes the
/// root is rejected just like a lexical `..` traversal.
fn canonicalize_confined(path: &Path, root: &Path) -> Result<PathBuf, String> {
    let canonical = canonicalize(path)
        .map_err(|error| format!("cannot canonicalize {}: {error}", path.display()))?;
    if canonical.strip_prefix(root).is_err() {
        return Err(format!(
            "path escapes the workspace root: {}",
            canonical.display()
        ));
    }
    Ok(canonical)
}

fn show_message(error: &ServiceError) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "window/showMessage",
        "params": { "type": 1, "message": error.to_string() }
    })
}

fn fs_io(error: FileSystemError) -> io::Error {
    io::Error::other(error)
}

#[cfg(test)]
mod tests;
