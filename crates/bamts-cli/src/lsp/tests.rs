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

fn error_codes(messages: &[Value], id: &Value) -> Vec<i64> {
    messages
        .iter()
        .filter(|message| message.get("id") == Some(id))
        .filter_map(|message| message["error"]["code"].as_i64())
        .collect()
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

fn query_request(id: i64, method: &str, uri: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "method": method,
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 0, "character": 0 }
        }
    })
}

fn show_message_texts(messages: &[Value]) -> Vec<String> {
    messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("window/showMessage")
        })
        .filter_map(|message| message["params"]["message"].as_str().map(str::to_owned))
        .collect()
}

#[test]
fn handshake_frames_lifecycle_and_exit() {
    let root = tempfile::tempdir().expect("temp");
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "exit"
    })));
    let mut output = Vec::new();
    let exit = run(Cursor::new(input), &mut output, root.path()).expect("run");
    assert_eq!(exit, Exit::Shutdown);
    let messages = read_all(&output);
    assert_eq!(
        messages[0]["result"]["capabilities"]["positionEncoding"],
        "utf-16"
    );
    assert_eq!(
        messages[0]["result"]["capabilities"]["textDocumentSync"]["change"],
        2
    );
    assert_eq!(messages[1]["id"], 2);
    assert!(messages[1]["result"].is_null());
}

#[test]
fn document_sync_publishes_diagnostics_from_service() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("case.ts");
    std::fs::write(&file, "const value: number = \"wrong\";\n").expect("seed");
    let uri = path_to_uri(&file);
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "typescript",
                "version": 1,
                "text": "const value: number = \"wrong\";\n"
            }
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": "const value: number = 1;\n" }]
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didClose",
        "params": { "textDocument": { "uri": uri } }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut output = Vec::new();
    run(Cursor::new(input), &mut output, root.path()).expect("run");
    let messages = read_all(&output);
    let publishes: Vec<&Value> = messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .collect();
    assert!(
        publishes[0]["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .any(|diagnostic| diagnostic["code"] == "BAMTS-C004"),
        "{publishes:?}"
    );
    assert!(
        publishes[2]["params"]["diagnostics"]
            .as_array()
            .expect("closed")
            .is_empty()
    );
}

#[test]
fn close_clears_diagnostics_under_the_canonical_uri() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("caf\u{e9}.ts");
    std::fs::write(&file, "const value: number = \"wrong\";\n").expect("seed");
    let canonical = path_to_uri(&file);
    let variant = canonical.replace("%C3%A9", "%c3%a9");
    assert_ne!(variant, canonical);
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": variant,
                "languageId": "typescript",
                "version": 1,
                "text": "const value: number = \"wrong\";\n"
            }
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didClose",
        "params": { "textDocument": { "uri": variant } }
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut output = Vec::new();
    run(Cursor::new(input), &mut output, root.path()).expect("run");
    let messages = read_all(&output);
    let publishes: Vec<&Value> = messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .collect();
    // The open and the clear must address the same canonical URI even
    // when the client spelled its escapes differently.
    assert_eq!(publishes.len(), 2, "{messages:?}");
    assert_eq!(publishes[0]["params"]["uri"], json!(canonical));
    assert!(
        publishes[0]["params"]["diagnostics"]
            .as_array()
            .expect("diagnostics")
            .iter()
            .any(|diagnostic| diagnostic["code"] == "BAMTS-C004")
    );
    assert_eq!(publishes[1]["params"]["uri"], json!(canonical));
    assert!(
        publishes[1]["params"]["diagnostics"]
            .as_array()
            .expect("cleared")
            .is_empty()
    );
}

#[test]
fn failed_recomputation_preserves_last_published_diagnostics() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("stale.ts");
    std::fs::write(&file, "const value: number = \"wrong\";\n").expect("seed");
    let uri = path_to_uri(&file);
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "typescript",
                "version": 1,
                "text": "const value: number = \"wrong\";\n"
            }
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": uri, "version": 1 },
            "contentChanges": [{ "text": "const value: number = \"also wrong\";\n" }]
        }
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut output = Vec::new();
    run(Cursor::new(input), &mut output, root.path()).expect("run");
    let messages = read_all(&output);
    let publishes: Vec<&Value> = messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .collect();
    assert_eq!(publishes.len(), 2, "{messages:?}");
    for publish in &publishes {
        assert!(
            publish["params"]["diagnostics"]
                .as_array()
                .expect("diagnostics")
                .iter()
                .any(|diagnostic| diagnostic["code"] == "BAMTS-C004"),
            "failed recomputation must preserve the last good set: {publishes:?}"
        );
    }
}

#[test]
fn unavailable_rename_returns_null_result() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("ren.ts");
    std::fs::write(&file, "const answer = 1;\n").expect("seed");
    let uri = path_to_uri(&file);
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "typescript",
                "version": 1,
                "text": "const answer = 1;\n"
            }
        }
    })));
    // Position 0 sits on the `const` keyword: nothing renames there.
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 7,
        "method": "textDocument/rename",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 0, "character": 0 },
            "newName": "renamed"
        }
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut output = Vec::new();
    run(Cursor::new(input), &mut output, root.path()).expect("run");
    let messages = read_all(&output);
    let rename_response = messages
        .iter()
        .find(|message| message.get("id") == Some(&json!(7)))
        .expect("rename response");
    assert!(
        rename_response.get("error").is_none(),
        "{rename_response:?}"
    );
    assert!(rename_response["result"].is_null(), "{rename_response:?}");
}

#[test]
fn nonlocal_file_uri_authorities_are_rejected() {
    assert_eq!(
        uri_to_path("file:///tmp/a.ts").expect("empty authority"),
        PathBuf::from("/tmp/a.ts")
    );
    assert_eq!(
        uri_to_path("file://localhost/tmp/a.ts").expect("localhost"),
        PathBuf::from("/tmp/a.ts")
    );
    let rejected = uri_to_path("file://evil.com/share.ts");
    assert!(
        rejected
            .as_deref()
            .is_err_and(|message| { message.contains("nonlocal file URI authority: evil.com") }),
        "{rejected:?}"
    );
    assert!(uri_to_path("file://evil.com").is_err());
}

#[test]
fn uris_round_trip_through_percent_encoding() {
    let path = Path::new("/tmp/a b/é~1.ts");
    let uri = path_to_uri(path);

    assert_eq!(uri, "file:///tmp/a%20b/%C3%A9~1.ts");
    assert_eq!(uri_to_path(&uri).expect("round trip"), path);
}

#[test]
#[cfg(windows)]
fn drive_paths_use_rfc_8089_uris_in_both_directions() {
    let path = Path::new(r"C:\Users\me\a b\é.ts");
    let uri = path_to_uri(path);

    assert_eq!(uri, "file:///C:/Users/me/a%20b/%C3%A9.ts");
    assert_eq!(uri_to_path(&uri).expect("round trip"), path);
    for client_uri in [
        "file:///C:/Users/me/a%20b/%C3%A9.ts",
        "file:///c%3A/Users/me/a%20b/%C3%A9.ts",
        "file:///c%3a/Users/me/a%20b/%C3%A9.ts",
    ] {
        let parsed = uri_to_path(client_uri).expect(client_uri);
        assert!(parsed.is_absolute(), "{client_uri} -> {}", parsed.display());
        assert!(
            parsed
                .to_string_lossy()
                .eq_ignore_ascii_case(&path.to_string_lossy().replace('\\', "/")),
            "{client_uri} -> {}",
            parsed.display()
        );
    }
    assert_eq!(path_to_uri(Path::new(r"D:\")), "file:///D:/");
    assert_eq!(
        uri_to_path("file:///D:").expect("drive root"),
        Path::new("D:")
    );
}

#[test]
#[cfg(windows)]
fn rooted_paths_without_a_drive_keep_a_single_leading_slash() {
    assert_eq!(path_to_uri(Path::new(r"\tmp\a.ts")), "file:///tmp/a.ts");
    assert_eq!(
        uri_to_path("file:///tmp/a.ts").expect("rooted"),
        Path::new("/tmp/a.ts")
    );
}

#[test]
fn references_exclude_declaration_only_when_asked() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("refs.ts");
    std::fs::write(&file, "const answer = 1;\nconst copy = answer;\n").expect("seed");
    let uri = path_to_uri(&file);
    let reference = |id: u64, include: bool| {
        json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "textDocument/references",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 1, "character": 13 },
                "context": { "includeDeclaration": include }
            }
        })
    };
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "typescript",
                "version": 1,
                "text": "const answer = 1;\nconst copy = answer;\n"
            }
        }
    })));
    input.extend(frame(&reference(11, false)));
    input.extend(frame(&reference(12, true)));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut output = Vec::new();
    run(Cursor::new(input), &mut output, root.path()).expect("run");
    let messages = read_all(&output);
    let response = |id: u64| {
        messages
            .iter()
            .find(|message| message.get("id") == Some(&json!(id)))
            .expect("references response")["result"]
            .as_array()
            .expect("locations")
            .clone()
    };
    let excluded = response(11);
    let included = response(12);
    // Position 13 on line 1 is the `answer` use; the declaration lives
    // on line 0 and must drop out only when excluded.
    assert_eq!(excluded.len(), 1, "{excluded:?}");
    assert_eq!(excluded[0]["range"]["start"]["line"], 1);
    assert_eq!(included.len(), 2, "{included:?}");
}

#[test]
fn initialize_honors_workspace_folders_fallback() {
    let root = tempfile::tempdir().expect("temp");
    let nested = root.path().join("nested");
    std::fs::create_dir(&nested).expect("nested root");
    std::fs::write(nested.join("a.ts"), "const a = 1;\n").expect("seed");
    std::fs::write(root.path().join("outside.ts"), "const b = 2;\n").expect("seed");
    let mut params = initialize(root.path());
    params["params"]["rootUri"] = Value::Null;
    params["params"]["workspaceFolders"] = json!([
        { "uri": path_to_uri(&nested), "name": "nested" }
    ]);
    let mut input = Vec::new();
    input.extend(frame(&params));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&open_document(
        &path_to_uri(&nested.join("a.ts")),
        "const a = 1;\n",
    )));
    input.extend(frame(&open_document(
        &path_to_uri(&root.path().join("outside.ts")),
        "const b = 2;\n",
    )));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut output = Vec::new();
    run(Cursor::new(input), &mut output, root.path()).expect("run");
    let messages = read_all(&output);
    let publishes: Vec<&Value> = messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .collect();
    // The nested folder became the workspace root: its document opens
    // and publishes, while the file beside the process root is refused.
    assert_eq!(publishes.len(), 1, "{messages:?}");
    assert_eq!(
        publishes[0]["params"]["uri"],
        json!(path_to_uri(&nested.join("a.ts")))
    );
    assert!(
        messages.iter().any(|message| {
            message.get("method").and_then(Value::as_str) == Some("window/showMessage")
        }),
        "outside document must be refused: {messages:?}"
    );
}

#[test]
fn queries_route_through_service_state() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("query.ts");
    let source = "const answer = 1;\nconst copy = answer;\n";
    std::fs::write(&file, source).expect("seed");
    let uri = path_to_uri(&file);
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "typescript",
                "version": 1,
                "text": source
            }
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 10,
        "method": "textDocument/definition",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 1, "character": 14 }
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 11,
        "method": "textDocument/completion",
        "params": {
            "textDocument": { "uri": uri },
            "position": { "line": 1, "character": 14 }
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let mut output = Vec::new();
    run(Cursor::new(input), &mut output, root.path()).expect("run");
    let messages = read_all(&output);
    let definition = messages
        .iter()
        .find(|message| message.get("id") == Some(&json!(10)))
        .expect("definition");
    assert_eq!(definition["result"]["uri"], uri);
    let completion = messages
        .iter()
        .find(|message| message.get("id") == Some(&json!(11)))
        .expect("completion");
    assert!(
        completion["result"]
            .as_array()
            .expect("items")
            .iter()
            .any(|item| item["label"] == "answer"),
        "{completion:?}"
    );
}

#[test]
fn hover_reports_quick_info_with_queried_range_and_null_whitespace() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("hover.ts");
    let source = "const answer = 1;\nlet copy = answer;\n";
    std::fs::write(&file, source).expect("seed");
    let uri = path_to_uri(&file);
    // `answer` on line 1 spans characters 11..17; character 5 on line 0
    // is whitespace between tokens.
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, source),
            json!({
                "jsonrpc": "2.0",
                "id": 10,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 1, "character": 12 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 11,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 5 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 12,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 99, "character": 0 }
                }
            }),
        ],
    );
    let hover = results_with_id(&messages, &json!(10));
    assert_eq!(hover.len(), 1);
    let result = &hover[0]["result"];
    assert_eq!(result["contents"]["kind"], "plaintext");
    let display = result["contents"]["value"].as_str().expect("display");
    assert!(
        display.contains("answer"),
        "display names the symbol: {display}"
    );
    assert_eq!(
        result["range"],
        json!({
            "start": { "line": 1, "character": 11 },
            "end": { "line": 1, "character": 17 }
        })
    );
    let whitespace = results_with_id(&messages, &json!(11));
    assert_eq!(whitespace.len(), 1);
    assert_eq!(whitespace[0]["result"], Value::Null);
    let invalid = results_with_id(&messages, &json!(12));
    assert_eq!(invalid.len(), 1);
    assert_eq!(invalid[0]["error"]["code"], json!(-32602));
}

#[test]
fn hover_positions_use_utf16_units_past_non_bmp_text() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("astral.ts");
    // `😀` is one code point but two UTF-16 units, so the reference `s`
    // sits at characters 25..26 in LSP coordinates.
    let source = "let s = \"😀\"; let copy = s;";
    std::fs::write(&file, source).expect("seed");
    let uri = path_to_uri(&file);
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, source),
            json!({
                "jsonrpc": "2.0",
                "id": 20,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 25 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 21,
                "method": "textDocument/hover",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 10 }
                }
            }),
        ],
    );
    let hover = results_with_id(&messages, &json!(20));
    assert_eq!(hover.len(), 1);
    let result = &hover[0]["result"];
    assert_eq!(result["contents"]["kind"], "plaintext");
    let display = result["contents"]["value"].as_str().expect("display");
    assert!(!display.is_empty(), "display is non-empty: {display}");
    assert_eq!(
        result["range"],
        json!({
            "start": { "line": 0, "character": 25 },
            "end": { "line": 0, "character": 26 }
        })
    );
    let invalid = results_with_id(&messages, &json!(21));
    assert_eq!(invalid.len(), 1);
    assert_eq!(invalid[0]["error"]["code"], json!(-32602));
}

#[test]
fn lsp_position_counts_utf16_units() {
    let source = "a😀b";
    assert_eq!(lsp_position(source, 0, 0), Some(Utf16Pos::new(0)));
    assert_eq!(lsp_position(source, 0, 1), Some(Utf16Pos::new(1)));
    assert_eq!(lsp_position(source, 0, 2), None);
    assert_eq!(lsp_position(source, 0, 3), Some(Utf16Pos::new(3)));
}

#[test]
fn lsp_position_respects_lines_and_utf16_units() {
    let source = "a😀\r\n😀b\nok";
    assert_eq!(lsp_position(source, 1, 0), Some(Utf16Pos::new(5)));
    assert_eq!(lsp_position(source, 1, 1), None);
    assert_eq!(lsp_position(source, 1, 2), Some(Utf16Pos::new(7)));
    assert_eq!(lsp_position(source, 2, 0), Some(Utf16Pos::new(9)));
    assert_eq!(lsp_position(source, 2, 100), Some(Utf16Pos::new(11)));
    assert_eq!(lsp_position(source, 9, 0), None);
}

#[test]
fn initialize_advertises_exactly_supported_capabilities() {
    let root = tempfile::tempdir().expect("temp");
    let (_, messages) = lifecycle_traffic(root.path(), &[]);
    let init = results_with_id(&messages, &json!(1))
        .into_iter()
        .next()
        .expect("initialize response");
    let capabilities = init["result"]["capabilities"]
        .as_object()
        .expect("capabilities object");
    let mut advertised: Vec<&String> = capabilities.keys().collect();
    advertised.sort_unstable();
    assert_eq!(
        advertised,
        [
            "codeActionProvider",
            "completionProvider",
            "definitionProvider",
            "diagnosticProvider",
            "documentHighlightProvider",
            "documentSymbolProvider",
            "hoverProvider",
            "positionEncoding",
            "referencesProvider",
            "renameProvider",
            "signatureHelpProvider",
            "textDocumentSync"
        ]
    );
    let sync = &capabilities["textDocumentSync"];
    assert_eq!(sync["openClose"], json!(true));
    assert_eq!(sync["change"], json!(2));
    assert_eq!(init["result"]["serverInfo"]["name"], json!("bamts-lsp"));
}

#[test]
fn requests_before_initialize_fail_with_server_not_initialized() {
    let root = tempfile::tempdir().expect("temp");
    let mut input = Vec::new();
    input.extend(frame(&query_request(
        7,
        "textDocument/definition",
        "file:///nowhere.ts",
    )));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 8,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Unrequested);
    assert_eq!(error_codes(&messages, &json!(7)), [-32002]);
    assert_eq!(error_codes(&messages, &json!(8)), [-32002]);
    // Notifications before initialize are ignored, never answered.
    assert!(
        messages
            .iter()
            .all(|message| message.get("method").is_none()),
        "no server-to-client notifications before initialize: {messages:?}"
    );
}

#[test]
fn initialize_before_initialized_is_completed_and_repeats_fail() {
    let root = tempfile::tempdir().expect("temp");
    // Second initialize while still awaiting `initialized`.
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "initialize",
        "params": { "capabilities": {}, "rootUri": path_to_uri(root.path()) }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    // Third initialize once fully running.
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 3,
        "method": "initialize",
        "params": { "capabilities": {}, "rootUri": path_to_uri(root.path()) }
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Unrequested);
    assert_eq!(error_codes(&messages, &json!(2)), [-32600]);
    assert_eq!(error_codes(&messages, &json!(3)), [-32600]);
    assert!(
        results_with_id(&messages, &json!(1))[0]["result"]["capabilities"]
            .as_object()
            .is_some()
    );
}

#[test]
fn requests_are_rejected_after_shutdown() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("after.ts");
    std::fs::write(&file, "const value = 1;\n").expect("seed");
    let uri = path_to_uri(&file);
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&open_document(&uri, "const value = 1;\n")));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&query_request(100, "textDocument/definition", &uri)));
    input.extend(frame(&open_document(&uri, "const value = 2;\n")));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Shutdown);
    // Every request after shutdown fails.
    assert_eq!(error_codes(&messages, &json!(100)), [-32600]);
    // Notifications after shutdown are dropped: no second publish.
    let publishes = messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .count();
    assert_eq!(publishes, 1);
}

#[test]
fn exit_without_shutdown_reports_unrequested() {
    let root = tempfile::tempdir().expect("temp");
    let input = frame(&json!({ "jsonrpc": "2.0", "method": "exit" }));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Unrequested);
    assert!(messages.is_empty());
}

#[test]
fn stream_end_without_exit_reports_unrequested() {
    let root = tempfile::tempdir().expect("temp");
    let (exit, _) = run_session(root.path(), Vec::new());
    assert_eq!(exit, Exit::Unrequested);
}

#[test]
fn exit_as_request_is_rejected() {
    let root = tempfile::tempdir().expect("temp");
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 5,
        "method": "exit",
        "params": null
    })));
    // The rejected exit must not terminate the session.
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Unrequested);
    assert_eq!(error_codes(&messages, &json!(5)), [-32600]);
}

#[test]
fn parse_errors_answer_with_null_id() {
    let root = tempfile::tempdir().expect("temp");
    let body = b"{not json";
    let mut input = format!("Content-Length: {}\r\n\r\n", body.len()).into_bytes();
    input.extend_from_slice(body);
    let (_, messages) = run_session(root.path(), input);
    assert_eq!(messages.len(), 1);
    assert!(messages[0]["id"].is_null());
    assert_eq!(messages[0]["error"]["code"], json!(-32700));
}

#[test]
fn invalid_request_objects_are_rejected() {
    let root = tempfile::tempdir().expect("temp");
    let cases: Vec<(Value, Option<Value>)> = vec![
        // Missing jsonrpc member.
        (json!({ "id": 1, "method": "shutdown" }), Some(json!(1))),
        // Wrong protocol version.
        (
            json!({ "jsonrpc": "1.0", "id": 2, "method": "shutdown" }),
            Some(json!(2)),
        ),
        // jsonrpc not a string.
        (
            json!({ "jsonrpc": 2.0, "id": 3, "method": "shutdown" }),
            Some(json!(3)),
        ),
        // Missing method.
        (json!({ "jsonrpc": "2.0", "id": 4 }), Some(json!(4))),
        // Method not a string.
        (
            json!({ "jsonrpc": "2.0", "id": 5, "method": 42 }),
            Some(json!(5)),
        ),
        // Non-array, non-object message.
        (json!([1, 2, 3]), None),
        // Malformed id: fractional numbers are not valid ids.
        (
            json!({ "jsonrpc": "2.0", "id": 1.5, "method": "shutdown" }),
            None,
        ),
        // Malformed id: structured values are not valid ids.
        (
            json!({ "jsonrpc": "2.0", "id": { "n": 1 }, "method": "shutdown" }),
            None,
        ),
        // Malformed params: must be structured or omitted.
        (
            json!({ "jsonrpc": "2.0", "id": 6, "method": "shutdown", "params": 17 }),
            Some(json!(6)),
        ),
    ];
    for (invalid, id) in cases {
        let mut input = frame(&invalid);
        input.extend(frame(&initialize(root.path())));
        input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
        let (_, messages) = run_session(root.path(), input);
        let errors: Vec<&Value> = messages
            .iter()
            .filter(|message| message.get("error").is_some())
            .collect();
        assert_eq!(errors.len(), 1, "one rejection for {invalid}");
        assert_eq!(errors[0]["error"]["code"], json!(-32600), "for {invalid}");
        let expected_id = id.unwrap_or(Value::Null);
        assert_eq!(errors[0]["id"], expected_id, "for {invalid}");
        // The session must remain usable: initialize still answered.
        assert!(
            messages
                .iter()
                .any(|message| message.get("result").is_some()),
            "session survives {invalid}"
        );
    }
}

#[test]
fn unknown_request_method_is_method_not_found() {
    let root = tempfile::tempdir().expect("temp");
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[json!({
            "jsonrpc": "2.0",
            "id": 21,
            "method": "textDocument/typeDefinition",
            "params": {}
        })],
    );
    assert_eq!(error_codes(&messages, &json!(21)), [-32601]);
}

#[test]
fn notification_only_methods_rejected_as_requests() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("shape.ts");
    std::fs::write(&file, "const value = 1;\n").expect("seed");
    let uri = path_to_uri(&file);
    let (exit, messages) = lifecycle_traffic(
        root.path(),
        &[
            json!({
                "jsonrpc": "2.0",
                "method": "initialized",
                "params": {}
            }),
            json!({ "jsonrpc": "2.0", "id": 30, "method": "textDocument/didOpen",
                    "params": { "textDocument": { "uri": uri, "languageId": "typescript",
                                                   "version": 1, "text": "const value = 1;\n" } } }),
            json!({ "jsonrpc": "2.0", "id": 31, "method": "initialized", "params": {} }),
        ],
    );
    assert_eq!(exit, Exit::Shutdown);
    assert_eq!(error_codes(&messages, &json!(30)), [-32600]);
    assert_eq!(error_codes(&messages, &json!(31)), [-32600]);
}

#[test]
fn request_only_methods_sent_as_notifications_are_reported() {
    let root = tempfile::tempdir().expect("temp");
    let mut input = Vec::new();
    input.extend(frame(&initialize(root.path())));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "shutdown" })));
    // The malformed shutdown must not end the session.
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 51,
        "method": "textDocument/completion",
        "params": {
            "textDocument": { "uri": "file:///missing.ts" },
            "position": { "line": 0, "character": 0 }
        }
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Unrequested);
    let texts = show_message_texts(&messages);
    assert_eq!(texts.len(), 1, "{texts:?}");
    assert!(texts[0].contains("shutdown"), "{texts:?}");
    // The session kept serving requests after the malformed notification.
    assert_eq!(error_codes(&messages, &json!(51)), [-32602]);
}

#[test]
fn queued_cancelled_request_never_succeeds() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("cancel.ts");
    std::fs::write(&file, "const answer = 1;\n").expect("seed");
    let uri = path_to_uri(&file);
    // The cancel notification arrives before the request it targets.
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, "const answer = 1;\n"),
            json!({
                "jsonrpc": "2.0",
                "method": "$/cancelRequest",
                "params": { "id": 40 }
            }),
            query_request(40, "textDocument/definition", &uri),
        ],
    );
    assert_eq!(error_codes(&messages, &json!(40)), [-32800]);
    assert!(results_with_id(&messages, &json!(40))[0]["error"].is_object());
}

#[test]
fn string_ids_cancel_and_respond_symmetrically() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("cancel-str.ts");
    std::fs::write(&file, "const answer = 1;\n").expect("seed");
    let uri = path_to_uri(&file);
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, "const answer = 1;\n"),
            json!({
                "jsonrpc": "2.0",
                "method": "$/cancelRequest",
                "params": { "id": "req-1" }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": "req-1",
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 0 }
                }
            }),
        ],
    );
    assert_eq!(error_codes(&messages, &json!("req-1")), [-32800]);
}

#[test]
fn malformed_cancel_requests_are_reported() {
    let root = tempfile::tempdir().expect("temp");
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            json!({
                "jsonrpc": "2.0",
                "id": 50,
                "method": "$/cancelRequest",
                "params": { "id": 51 }
            }),
            json!({
                "jsonrpc": "2.0",
                "method": "$/cancelRequest",
                "params": {}
            }),
            json!({
                "jsonrpc": "2.0",
                "method": "$/cancelRequest",
                "params": { "id": true }
            }),
        ],
    );
    assert_eq!(error_codes(&messages, &json!(50)), [-32600]);
    let texts = show_message_texts(&messages);
    assert_eq!(texts.len(), 2, "{texts:?}");
    assert!(
        texts.iter().all(|text| text.contains("cancelRequest")),
        "{texts:?}"
    );
}

#[test]
fn ranged_and_ambiguous_changes_are_rejected() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("sync.ts");
    std::fs::write(&file, "const value = 1;\n").expect("seed");
    let uri = path_to_uri(&file);
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, "const value = 1;\n"),
            // Ranged incremental change: not supported by the advertised
            // full sync (change: 1).
            change_document(
                &uri,
                2,
                json!([{ "range": {
                    "start": { "line": 0, "character": 0 },
                    "end": { "line": 0, "character": 5 }
                }, "text": "let" }]),
            ),
            // rangeLength without being a full change is still ranged.
            change_document(
                &uri,
                3,
                json!([{ "rangeLength": 5, "text": "let value = 2;\n" }]),
            ),
            // Two changes are ambiguous under full sync.
            change_document(
                &uri,
                4,
                json!([{ "text": "const a = 1;\n" }, { "text": "const b = 2;\n" }]),
            ),
            // Zero changes carry no document state.
            change_document(&uri, 5, json!([])),
            // A change entry without text is invalid.
            change_document(&uri, 6, json!([{ "range": null }])),
            // Non-string text is invalid.
            change_document(&uri, 7, json!([{ "text": 42 }])),
            // A final valid full change must still apply: rejections never
            // leave the document in a half-updated state.
            change_document(&uri, 8, json!([{ "text": "const value = 9;\n" }])),
        ],
    );
    let texts = show_message_texts(&messages);
    assert_eq!(
        texts,
        [
            "rangeLength without range is not a valid LSP change",
            "didChange requires at least one content change",
            "content change requires text",
            "content change requires text",
        ]
    );
}

#[test]
fn malformed_open_close_and_missing_version_are_reported() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("open.ts");
    std::fs::write(&file, "const value = 1;\n").expect("seed");
    let uri = path_to_uri(&file);
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen",
                    "params": { "textDocument": { "uri": uri, "version": 1 } } }),
            json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen",
                    "params": { "textDocument": { "uri": uri, "languageId": "typescript",
                                                   "version": 1 } } }),
            json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen",
                    "params": { "textDocument": { "uri": uri, "languageId": "typescript",
                                                   "text": "const value = 1;\n" } } }),
            json!({ "jsonrpc": "2.0", "method": "textDocument/didChange",
                    "params": { "textDocument": { "uri": uri },
                                "contentChanges": [{ "text": "const value = 2;\n" }] } }),
            json!({ "jsonrpc": "2.0", "method": "textDocument/didClose",
                    "params": {} }),
        ],
    );
    let texts = show_message_texts(&messages);
    assert_eq!(
        texts,
        [
            "didOpen requires uri and text",
            "didOpen requires uri and text",
            "didOpen requires an integer version",
            "didChange requires uri and version",
            "didClose requires a uri",
        ]
    );
}

#[test]
fn initialize_root_outside_process_root_is_rejected() {
    let process_root = tempfile::tempdir().expect("temp");
    let outside = tempfile::tempdir().expect("temp");
    let mut input = Vec::new();
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "capabilities": {}, "rootUri": path_to_uri(outside.path()) }
    })));
    // Still uninitialized after the failed initialize.
    input.extend(frame(&query_request(
        2,
        "textDocument/completion",
        "file:///x.ts",
    )));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(process_root.path(), input);
    assert_eq!(exit, Exit::Unrequested);
    assert_eq!(error_codes(&messages, &json!(1)), [-32602]);
    assert_eq!(error_codes(&messages, &json!(2)), [-32002]);
}

#[test]
fn initialize_accepts_root_path_fallback_and_defaults() {
    let root = tempfile::tempdir().expect("temp");
    // rootUri: null with rootPath set falls back to rootPath.
    let mut input = Vec::new();
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": {
            "capabilities": {},
            "rootUri": Value::Null,
            "rootPath": root.path().to_str().expect("utf8")
        }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Shutdown);
    assert!(results_with_id(&messages, &json!(1))[0]["result"].is_object());
    // No root parameters at all: the process root stands in.
    let mut input = Vec::new();
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "capabilities": {} }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 2,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Shutdown);
    assert!(results_with_id(&messages, &json!(1))[0]["result"].is_object());
}

#[cfg(unix)]
#[test]
fn document_uris_must_stay_inside_the_workspace_root() {
    let root = tempfile::tempdir().expect("temp");
    let inner = root.path().join("inner");
    std::fs::create_dir(&inner).expect("mkdir");
    let outside_file = root.path().join("outside.ts");
    std::fs::write(&outside_file, "const outside = 1;\n").expect("seed");
    let workspace_file = inner.join("inside.ts");
    std::fs::write(&workspace_file, "const inside = 1;\n").expect("seed");
    // Lexical traversal out of the workspace root.
    let escape_uri = path_to_uri(&inner.join("..").join("outside.ts"));
    // A symlink inside the workspace pointing outside it.
    let link = inner.join("link.ts");
    std::os::unix::fs::symlink(&outside_file, &link).expect("symlink");
    let mut input = Vec::new();
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 1,
        "method": "initialize",
        "params": { "capabilities": {}, "rootUri": path_to_uri(&inner) }
    })));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    // Every document outside the workspace root is refused: direct,
    // traversed, and symlinked alike.
    input.extend(frame(&open_document(
        &path_to_uri(&outside_file),
        "const outside = 1;\n",
    )));
    input.extend(frame(&open_document(&escape_uri, "const outside = 1;\n")));
    input.extend(frame(&open_document(
        &path_to_uri(&link),
        "const outside = 1;\n",
    )));
    // Documents inside the workspace root still work.
    input.extend(frame(&open_document(
        &path_to_uri(&workspace_file),
        "const inside = 1;\n",
    )));
    input.extend(frame(&json!({
        "jsonrpc": "2.0",
        "id": 99,
        "method": "shutdown",
        "params": null
    })));
    input.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
    let (exit, messages) = run_session(root.path(), input);
    assert_eq!(exit, Exit::Shutdown);
    let texts = show_message_texts(&messages);
    assert_eq!(texts.len(), 3, "{texts:?}");
    assert!(
        texts.iter().all(|text| text.contains("workspace root")),
        "{texts:?}"
    );
    // Exactly one diagnostics publish succeeded: the in-workspace file.
    let publishes = messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .count();
    assert_eq!(publishes, 1);
}

#[test]
fn non_file_uris_are_rejected() {
    let root = tempfile::tempdir().expect("temp");
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document("untitled:Untitled-1", "const value = 1;\n"),
            json!({
                "jsonrpc": "2.0",
                "id": 70,
                "method": "textDocument/completion",
                "params": {
                    "textDocument": { "uri": "https://example.com/x.ts" },
                    "position": { "line": 0, "character": 0 }
                }
            }),
        ],
    );
    let texts = show_message_texts(&messages);
    assert!(
        texts
            .iter()
            .any(|text| text.contains("unsupported URI scheme")),
        "{texts:?}"
    );
    assert_eq!(error_codes(&messages, &json!(70)), [-32602]);
}

#[test]
fn percent_encoded_uris_resolve_to_the_same_document() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("with space.ts");
    std::fs::write(&file, "const answer = 1;\nconst copy = answer;\n").expect("seed");
    let uri = path_to_uri(&file);
    assert!(uri.contains("%20"), "{uri}");
    let (exit, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, "const answer = 1;\nconst copy = answer;\n"),
            json!({
                "jsonrpc": "2.0",
                "id": 80,
                "method": "textDocument/definition",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 1, "character": 14 }
                }
            }),
        ],
    );
    assert_eq!(exit, Exit::Shutdown);
    assert_eq!(error_codes(&messages, &json!(80)), Vec::<i64>::new());
    let definition = results_with_id(&messages, &json!(80))
        .into_iter()
        .next()
        .expect("definition response");
    assert_eq!(definition["result"]["uri"], json!(uri));
}

#[test]
fn framing_rejects_messages_over_16_mib() {
    let oversized = MAX_MESSAGE_BYTES + 1;
    let header = format!("Content-Length: {oversized}\r\n\r\n");
    let mut cursor = Cursor::new(header.into_bytes());
    let error = read_message(&mut cursor).expect_err("oversized");
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
}

#[test]
fn framing_accepts_a_message_at_the_16_mib_bound() {
    let body = vec![0u8; MAX_MESSAGE_BYTES];
    let mut input = format!("Content-Length: {}\r\n\r\n", MAX_MESSAGE_BYTES).into_bytes();
    input.extend_from_slice(&body);
    let mut cursor = Cursor::new(input);
    let raw = read_message(&mut cursor)
        .expect("boundary message")
        .expect("body");
    assert_eq!(raw.len(), MAX_MESSAGE_BYTES);
}

#[test]
fn framing_requires_content_length() {
    let mut cursor = Cursor::new(b"Content-Type: application/vscode-jsonrpc\r\n\r\n".to_vec());
    let error = read_message(&mut cursor).expect_err("missing length");
    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
}

#[test]
fn framing_bounds_header_reads_before_a_newline() {
    for prefix in ["", "Content-Length: 2\r\n", "X: y\r\n"] {
        let bytes = format!("{prefix}X-Padding: {}", "x".repeat(16 * 1024));
        let mut input = Cursor::new(bytes);
        let error = read_message(&mut input).expect_err("header budget");
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert_eq!(input.position(), 8193, "reject at the first excess byte");
    }
}

#[test]
fn framing_rejects_duplicate_lengths_and_malformed_headers() {
    for bytes in [
        "Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}",
        "Content-Length: 9\r\ncontent-length: 2\r\n\r\n{}",
        "Not a header\r\nContent-Length: 2\r\n\r\n{}",
    ] {
        let error = read_message(&mut Cursor::new(bytes)).expect_err(bytes);
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    }
}

#[test]
fn framing_distinguishes_eof_from_a_truncated_header() {
    assert_eq!(
        read_message(&mut Cursor::new(b"")).expect("clean EOF"),
        None
    );
    for bytes in ["Content-Length: 2", "Content-Length: 2\r\n"] {
        let error = read_message(&mut Cursor::new(bytes)).expect_err("truncated header");
        assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
    }
}

#[test]
fn framing_preserves_exact_budget_and_fragmented_frame_boundaries() {
    let mut bytes = b"Content-Length: 2\r\nX-Padding: ".to_vec();
    bytes.resize(8192 - 4, b'x');
    bytes.extend_from_slice(b"\r\n\r\n{}");
    bytes.extend_from_slice(b"Content-Length: 2\r\n\r\n[]");
    for capacity in [1, 2, 3, 7, 13, 512, 8192] {
        let mut input = io::BufReader::with_capacity(capacity, Cursor::new(&bytes));
        assert_eq!(
            read_message(&mut input).expect("first frame"),
            Some(b"{}".to_vec())
        );
        assert_eq!(
            read_message(&mut input).expect("second frame"),
            Some(b"[]".to_vec())
        );
        assert_eq!(read_message(&mut input).expect("clean EOF"), None);
    }
}

/// A `BufRead` that serves framed messages in segments, running each
/// segment's action just before its bytes become readable. This lets a
/// test mutate the filesystem strictly between two processed messages.
struct Segment {
    bytes: Vec<u8>,
    before: Option<Box<dyn FnOnce()>>,
}

struct SteppingReader {
    segments: std::vec::IntoIter<Segment>,
    current: Vec<u8>,
    offset: usize,
}

impl SteppingReader {
    fn new(segments: Vec<Segment>) -> Self {
        Self {
            segments: segments.into_iter(),
            current: Vec::new(),
            offset: 0,
        }
    }
}

impl BufRead for SteppingReader {
    fn fill_buf(&mut self) -> io::Result<&[u8]> {
        while self.offset >= self.current.len() {
            match self.segments.next() {
                Some(segment) => {
                    if let Some(action) = segment.before {
                        action();
                    }
                    self.current = segment.bytes;
                    self.offset = 0;
                }
                None => return Ok(&[]),
            }
        }
        Ok(&self.current[self.offset..])
    }

    fn consume(&mut self, amount: usize) {
        self.offset += amount;
    }
}

impl io::Read for SteppingReader {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let available = self.fill_buf()?;
        let amount = available.len().min(buffer.len());
        buffer[..amount].copy_from_slice(&available[..amount]);
        self.consume(amount);
        Ok(amount)
    }
}

#[test]
fn unresolvable_import_publishes_ts2307_then_clears_on_fix() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("case.ts");
    let uri = path_to_uri(&file);
    std::fs::write(&file, "import { x } from \"./missing.js\";\n").expect("seed");
    let source = "import { x } from \"./missing.js\";\n";
    let mut handshake = Vec::new();
    handshake.extend(frame(&initialize(root.path())));
    handshake.extend(frame(&json!({
        "jsonrpc": "2.0",
        "method": "initialized",
        "params": {}
    })));
    // didOpen with an unresolvable relative import → publish carries TS2307.
    handshake.extend(frame(&open_document(&uri, source)));
    // The dependency is written only after that publish, then didChange
    // re-resolves and the next publish must drop TS2307.
    let dependency = root.path().join("missing.ts");
    let mut recovery: Vec<Segment> = Vec::new();
    recovery.push(Segment {
        bytes: {
            let mut bytes = Vec::new();
            bytes.extend(frame(&change_document(
                &uri,
                2,
                json!([{ "text": source }]),
            )));
            bytes.extend(frame(&json!({
                "jsonrpc": "2.0",
                "id": 99,
                "method": "shutdown",
                "params": null
            })));
            bytes.extend(frame(&json!({ "jsonrpc": "2.0", "method": "exit" })));
            bytes
        },
        before: Some(Box::new(move || {
            std::fs::write(&dependency, "export const x = 1;\n").expect("write dep");
        })),
    });
    let segments = vec![Segment {
        bytes: handshake,
        before: None,
    }]
    .into_iter()
    .chain(recovery)
    .collect();
    let mut output = Vec::new();
    let exit = run(SteppingReader::new(segments), &mut output, root.path()).expect("run");
    assert_eq!(exit, Exit::Shutdown);
    let messages = read_all(&output);
    let publishes: Vec<&Value> = messages
        .iter()
        .filter(|message| {
            message.get("method").and_then(Value::as_str) == Some("textDocument/publishDiagnostics")
        })
        .collect();
    assert_eq!(publishes.len(), 2, "{messages:?}");
    let first = &publishes[0]["params"]["diagnostics"];
    let entries = first.as_array().expect("diagnostics array");
    let ts2307 = entries
        .iter()
        .find(|diagnostic| diagnostic["code"] == "2307")
        .expect("didOpen publish carries code 2307");
    assert_eq!(ts2307["severity"], 1, "{first:?}");
    // The catalog template's {0} placeholder is rendered with the
    // specifier; the rendered message must carry it and never leak '{'.
    assert_eq!(
        ts2307["message"],
        "Cannot find module './missing.js' or its corresponding type declarations."
    );
    assert!(
        !ts2307["message"]
            .as_str()
            .expect("message text")
            .contains('{'),
        "template placeholder leaked: {ts2307:?}"
    );
    let second = &publishes[1]["params"]["diagnostics"];
    assert!(
        !second
            .as_array()
            .expect("diagnostics array")
            .iter()
            .any(|diagnostic| diagnostic["code"] == "2307"),
        "didChange publish after the fix must drop TS2307: {second:?}"
    );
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
            // Incremental UTF-16 edit replacing `"hi"` with `"world"` on line 3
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

#[test]
fn signature_help_separates_comparisons_from_nested_generic_arguments() {
    let root = tempfile::tempdir().expect("temp");
    let compare_file = root.path().join("compare.ts");
    let compare_source = "declare function f(a: unknown, b: unknown, c: string): void;\nconst a = 1;\nconst b = 2;\nconst c = 3;\nconst d = 4;\nf(a < b, c > d, \"\");\n";
    std::fs::write(&compare_file, compare_source).expect("seed");
    let compare_uri = path_to_uri(&compare_file);
    let generic_file = root.path().join("generic.ts");
    let generic_source = "declare function f(a: unknown, b: unknown, c: string): void;\nfunction inner<T>(value: T): T {\n  return value;\n}\nconst a = true;\nconst value: Map<string, Array<number>> = new Map();\nf(a, inner<Map<string, Array<number>>>(value), \"\");\n";
    std::fs::write(&generic_file, generic_source).expect("seed");
    let generic_uri = path_to_uri(&generic_file);
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&compare_uri, compare_source),
            open_document(&generic_uri, generic_source),
            json!({
                "jsonrpc": "2.0",
                "id": 20,
                "method": "textDocument/signatureHelp",
                "params": {
                    "textDocument": { "uri": compare_uri },
                    "position": { "line": 5, "character": 16 }
                }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 21,
                "method": "textDocument/signatureHelp",
                "params": {
                    "textDocument": { "uri": generic_uri },
                    "position": { "line": 6, "character": 46 }
                }
            }),
        ],
    );
    let compare = results_with_id(&messages, &json!(20));
    assert_eq!(compare[0]["result"]["activeParameter"], json!(2));
    assert!(
        compare[0]["result"]["signatures"]
            .as_array()
            .is_some_and(|signatures| !signatures.is_empty())
    );
    let generic = results_with_id(&messages, &json!(21));
    assert_eq!(generic[0]["result"]["activeParameter"], json!(2));
    assert!(
        generic[0]["result"]["signatures"]
            .as_array()
            .is_some_and(|signatures| !signatures.is_empty())
    );
}

fn symbol_names(messages: &[Value], id: i64) -> Vec<String> {
    let response = results_with_id(messages, &json!(id));
    assert_eq!(response.len(), 1, "{messages:?}");
    response[0]["result"]
        .as_array()
        .expect("documentSymbol array")
        .iter()
        .filter_map(|item| item["name"].as_str().map(str::to_owned))
        .collect()
}

#[test]
fn incremental_edit_clamps_overflow_at_crlf_and_eof() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("app.ts");
    let initial = "function alpha(): number { return 1; }\r\nfunction beta(): number { return 2; }";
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
                        "start": { "line": 0, "character": 0 },
                        "end": { "line": 0, "character": 1000 }
                    },
                    "text": "function gamma(): number { return 1; }"
                }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 30,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 31,
                "method": "textDocument/prepareRename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 1, "character": 10 }
                }
            }),
            change_document(
                &uri,
                3,
                json!([{
                    "range": {
                        "start": { "line": 1, "character": 0 },
                        "end": { "line": 1, "character": 1000 }
                    },
                    "text": "function delta(): number { return 2; }"
                }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 32,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 33,
                "method": "textDocument/prepareRename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 10 }
                }
            }),
        ],
    );
    let names = symbol_names(&messages, 30);
    assert!(names.iter().any(|name| name == "gamma"), "{names:?}");
    assert!(names.iter().any(|name| name == "beta"), "{names:?}");
    assert!(!names.iter().any(|name| name == "alpha"), "{names:?}");
    let prep = results_with_id(&messages, &json!(31));
    assert_eq!(prep.len(), 1, "{messages:?}");
    assert_eq!(prep[0]["result"]["placeholder"], json!("beta"));
    let names = symbol_names(&messages, 32);
    assert!(names.iter().any(|name| name == "gamma"), "{names:?}");
    assert!(names.iter().any(|name| name == "delta"), "{names:?}");
    assert!(!names.iter().any(|name| name == "beta"), "{names:?}");
    let prep = results_with_id(&messages, &json!(33));
    assert_eq!(prep.len(), 1, "{messages:?}");
    assert_eq!(prep[0]["result"]["placeholder"], json!("gamma"));
}

#[test]
fn incremental_surrogate_split_is_rejected_atomically_and_astral_overflow_clamps() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("app.ts");
    let initial = "/* \u{1f600} */ function alpha(): number { return 1; }\nfunction beta(): number { return 2; }\n";
    std::fs::write(&file, initial).expect("seed");
    let uri = path_to_uri(&file);
    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, initial),
            change_document(
                &uri,
                2,
                json!([
                    {
                        "range": {
                            "start": { "line": 0, "character": 18 },
                            "end": { "line": 0, "character": 23 }
                        },
                        "text": "gamma"
                    },
                    {
                        "range": {
                            "start": { "line": 0, "character": 4 },
                            "end": { "line": 0, "character": 5 }
                        },
                        "text": "X"
                    }
                ]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 30,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 31,
                "method": "textDocument/prepareRename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 19 }
                }
            }),
            change_document(
                &uri,
                3,
                json!([{
                    "range": {
                        "start": { "line": 0, "character": 18 },
                        "end": { "line": 0, "character": 23 }
                    },
                    "text": "gamma"
                }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 32,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
            change_document(
                &uri,
                4,
                json!([{
                    "range": {
                        "start": { "line": 0, "character": 0 },
                        "end": { "line": 0, "character": 1000 }
                    },
                    "text": "function delta(): number { return 1; }"
                }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 33,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
            json!({
                "jsonrpc": "2.0",
                "id": 34,
                "method": "textDocument/prepareRename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 1, "character": 10 }
                }
            }),
        ],
    );
    let texts = show_message_texts(&messages);
    assert!(
        texts
            .iter()
            .any(|text| text.contains("splits a UTF-16 pair")),
        "{texts:?}"
    );
    let names = symbol_names(&messages, 30);
    assert!(names.iter().any(|name| name == "alpha"), "{names:?}");
    assert!(!names.iter().any(|name| name == "gamma"), "{names:?}");
    let prep = results_with_id(&messages, &json!(31));
    assert_eq!(prep.len(), 1, "{messages:?}");
    assert_eq!(prep[0]["result"]["placeholder"], json!("alpha"));
    let names = symbol_names(&messages, 32);
    assert!(names.iter().any(|name| name == "gamma"), "{names:?}");
    assert!(!names.iter().any(|name| name == "alpha"), "{names:?}");
    let names = symbol_names(&messages, 33);
    assert!(names.iter().any(|name| name == "delta"), "{names:?}");
    assert!(names.iter().any(|name| name == "beta"), "{names:?}");
    assert!(!names.iter().any(|name| name == "gamma"), "{names:?}");
    let prep = results_with_id(&messages, &json!(34));
    assert_eq!(prep.len(), 1, "{messages:?}");
    assert_eq!(prep[0]["result"]["placeholder"], json!("beta"));
}

#[test]
fn incremental_edit_rejects_nonexistent_line_and_reversed_range_without_rewriting() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("app.ts");
    let initial = "function alpha(): number { return 1; }\nfunction beta(): number { return 2; }\n";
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
                        "start": { "line": 99, "character": 0 },
                        "end": { "line": 99, "character": 0 }
                    },
                    "text": "function hacked(): number { return 9; }\n"
                }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 30,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
            change_document(
                &uri,
                3,
                json!([{
                    "range": {
                        "start": { "line": 0, "character": 20 },
                        "end": { "line": 0, "character": 10 }
                    },
                    "text": "hacked"
                }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 31,
                "method": "textDocument/prepareRename",
                "params": {
                    "textDocument": { "uri": uri },
                    "position": { "line": 0, "character": 10 }
                }
            }),
            change_document(
                &uri,
                4,
                json!([{
                    "range": {
                        "start": { "line": 0, "character": 9 },
                        "end": { "line": 0, "character": 14 }
                    },
                    "text": "gamma"
                }]),
            ),
            change_document(
                &uri,
                2,
                json!([{ "text": "function hacked(): number { return 9; }\n" }]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 32,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
        ],
    );
    let texts = show_message_texts(&messages);
    assert!(
        texts.iter().any(|text| text.contains("end precedes start")),
        "{texts:?}"
    );
    let names = symbol_names(&messages, 30);
    assert!(names.iter().any(|name| name == "alpha"), "{names:?}");
    assert!(names.iter().any(|name| name == "beta"), "{names:?}");
    assert!(!names.iter().any(|name| name == "hacked"), "{names:?}");
    let prep = results_with_id(&messages, &json!(31));
    assert_eq!(prep.len(), 1, "{messages:?}");
    assert_eq!(prep[0]["result"]["placeholder"], json!("alpha"));
    let names = symbol_names(&messages, 32);
    assert!(names.iter().any(|name| name == "gamma"), "{names:?}");
    assert!(names.iter().any(|name| name == "beta"), "{names:?}");
    assert!(!names.iter().any(|name| name == "hacked"), "{names:?}");
    assert!(!names.iter().any(|name| name == "alpha"), "{names:?}");
}

#[test]
fn signature_help_counts_only_separators_between_arguments() {
    for (call, expected) in [
        ("f(`${a, b}`, 0);", 1),
        ("f(`${a, b} / ${b, a}`, 0);", 1),
        ("f(`outer ${`inner ${a, b}`}`, 0);", 1),
        ("f(a < b, c > -d, 0);", 2),
        ("f(a < b, c > +d, 0);", 2),
        ("f(a < b, c > [d], 0);", 2),
        ("f(a < b, c > (d), 0);", 1),
        ("f(g<string, number>, 0);", 1),
    ] {
        let root = tempfile::tempdir().expect("temp");
        let file = root.path().join("template.ts");
        let source = format!(
            "declare function f(x: unknown, y: unknown, z?: number): void; declare function g<A, B>(): A;\nconst a = 1, b = 2, c = 3, d = 4;\n{call}\n"
        );
        std::fs::write(&file, &source).expect("seed");
        let uri = path_to_uri(&file);
        let character = call.find("0);").expect("argument");
        let (_, messages) = lifecycle_traffic(
            root.path(),
            &[
                open_document(&uri, &source),
                json!({
                    "jsonrpc": "2.0",
                    "id": 22,
                    "method": "textDocument/signatureHelp",
                    "params": {
                        "textDocument": { "uri": uri },
                        "position": { "line": 2, "character": character }
                    }
                }),
            ],
        );
        let response = results_with_id(&messages, &json!(22));
        assert_eq!(response.len(), 1, "source line: {call}\n{messages:?}");
        assert_eq!(
            response[0]["result"]["activeParameter"],
            json!(expected),
            "source line: {call}\nresponse: {:?}",
            response[0]
        );
    }
}

#[test]
fn incremental_edit_treats_unicode_line_and_paragraph_separators_as_inline_columns() {
    let root = tempfile::tempdir().expect("temp");
    let file = root.path().join("separators.ts");
    let initial = "const tag = `a\u{2028}b\u{2029}c`;\nfunction beforeEdit(): number { return 1; }\r\nfunction afterCrlf(): number { return 2; }\n";
    std::fs::write(&file, initial).expect("seed");
    let uri = path_to_uri(&file);
    // Line 0 in LSP is `const tag = \`a\u{2028}b\u{2029}c\`;`:
    //   `const tag = ` -> 12 UTF-16 units
    //   `\`` -> col 12, `a` -> col 13, `\u{2028}` -> col 14, `b` -> col 15,
    //   `\u{2029}` -> col 16, `c` -> col 17, `\`` -> col 18
    // Line 1 in LSP is `function beforeEdit(): number { return 1; }`.
    let updated = apply_incremental_changes(
        Some(initial.to_owned()),
        &[
            json!({
                "range": {
                    "start": { "line": 0, "character": 15 },
                    "end": { "line": 0, "character": 16 }
                },
                "text": "B"
            }),
            json!({
                "range": {
                    "start": { "line": 0, "character": 17 },
                    "end": { "line": 0, "character": 18 }
                },
                "text": "C"
            }),
        ],
    )
    .expect("edits after U+2028 and U+2029 succeed");
    assert_eq!(
        updated,
        "const tag = `a\u{2028}B\u{2029}C`;\nfunction beforeEdit(): number { return 1; }\r\nfunction afterCrlf(): number { return 2; }\n"
    );

    let (_, messages) = lifecycle_traffic(
        root.path(),
        &[
            open_document(&uri, initial),
            change_document(
                &uri,
                2,
                json!([
                    {
                        "range": {
                            "start": { "line": 0, "character": 15 },
                            "end": { "line": 0, "character": 16 }
                        },
                        "text": "B"
                    },
                    {
                        "range": {
                            "start": { "line": 1, "character": 9 },
                            "end": { "line": 1, "character": 19 }
                        },
                        "text": "afterLsPs"
                    }
                ]),
            ),
            json!({
                "jsonrpc": "2.0",
                "id": 41,
                "method": "textDocument/documentSymbol",
                "params": { "textDocument": { "uri": uri } }
            }),
        ],
    );
    let names = symbol_names(&messages, 41);
    assert!(names.iter().any(|name| name == "afterLsPs"), "{names:?}");
    assert!(names.iter().any(|name| name == "afterCrlf"), "{names:?}");
    assert!(!names.iter().any(|name| name == "beforeEdit"), "{names:?}");
}
