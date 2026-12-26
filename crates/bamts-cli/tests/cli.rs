use std::fs;
use std::io::{Read, Write};
#[cfg(unix)]
use std::os::unix::io::OwnedFd;
#[cfg(unix)]
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::time::{Duration, Instant};

const EXPECTED_STDOUT: &[u8] = b"hello from bamts\n";
const UTF16_PROGRAM: &str = r#"const s = "\uD800";
process.stdout.write(String(s.length) + "\n");
process.stdout.write(s.charCodeAt(0).toString(16) + "\n");
process.stdout.write(s.codePointAt(0).toString(16) + "\n");
process.stdout.write(String(/./gu.exec("\u{1F600}")[0].length) + "\n");
process.stdout.write(String("\u{10003}" < "\u{E000}") + "\n");
const key = Object.keys({["\u{1F600}"]: 3})[0];
process.stdout.write(String(key.length) + "\n");
process.stdout.write(key.codePointAt(0).toString(16) + "\n");
"#;
const UTF16_STDOUT: &[u8] = b"1\nd800\nd800\n2\ntrue\n2\n1f600\n";
const CALLABLE_PROGRAM: &str = r#"function probe(a: unknown, b: unknown) {
    const values = [this, a, b];
    return values;
}

const receiver = { tag: "right" };
const ignored = { tag: "wrong" };
const applied = probe.apply(receiver, { 0: 7, 1: 8, length: 2 });
if (applied[0] !== receiver || applied[1] !== 7 || applied[2] !== 8) {
    throw "apply mismatch";
}

const bound = probe.bind(receiver, 1);
const called = bound.call(ignored, 2);
if (called[0] !== receiver || called[1] !== 1 || called[2] !== 2) {
    throw "bind mismatch";
}
if (bound.length !== 1 || bound.name !== "bound probe") {
    throw "bound metadata mismatch";
}
if (Object.hasOwn(bound, "prototype")) {
    throw "bound shape mismatch";
}

function Box(a: number, b: number) {
    this.sum = a + b;
}
Object.defineProperty(Box, "prototype", {
    value: { kind: "box" },
    writable: true,
});
const BoundBox = Box.bind({ sum: 99 }, 4);
const box = new BoundBox(5);
if (
    box.sum !== 9 ||
    box.kind !== "box" ||
    !(box instanceof Box) ||
    !(box instanceof BoundBox)
) {
    throw "bound construction mismatch";
}
"#;
const VM_PROGRAM: &str = r#"import { runInNewContext } from 'node:vm';
console.log(runInNewContext('1 + 1'));
console.log(typeof runInNewContext('({})'));
"#;
const CLASSIC_DYNAMIC_IMPORT_PROGRAM: &str = r#"import vm from 'node:vm';
vm.runInThisContext("import('node:util').then(function(ns) { process.stdout.write(String(typeof ns.parseArgs) + '\\n'); })");
"#;
static NEXT_DIRECTORY: AtomicU32 = AtomicU32::new(0);

#[path = "cli/chaos.rs"]
mod chaos;

#[test]
fn process_capture_drains_stdout_and_stderr_before_waiting() {
    let child = Command::new("node")
        .args([
            "-e",
            "process.stdout.write('x'.repeat(262144)); process.stderr.write('y'.repeat(262144));",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Node is required for CLI E2E oracle tests");
    let output =
        wait_for_output_with_timeout(child, "large two-pipe output", Duration::from_secs(5));
    assert_success(&output, "large two-pipe output");
    assert_eq!(output.stdout, vec![b'x'; 262144]);
    assert_eq!(output.stderr, vec![b'y'; 262144]);
}

#[test]
#[should_panic(expected = "watchdog probe exceeded")]
fn process_capture_still_terminates_and_reaps_a_hung_child() {
    let child = Command::new("node")
        .args(["-e", "setInterval(() => {}, 1000);"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("Node watchdog probe starts");
    wait_for_output_with_timeout(child, "watchdog probe", Duration::from_millis(200));
}

#[test]
fn optional_chain_continuations_skip_side_effects_and_preserve_receivers() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        include_str!("fixtures/optional-chain-continuations.ts"),
    );
    for mode in ["jit", "aot"] {
        let output = project.execute(mode, "main.ts", &[]);
        assert_execution_success(&output, mode);
        assert_eq!(
            output.stdout, b"[-1,-1,-1,-1,-1,true,0]\n[7,40,7,7,40,true,6]\n",
            "{mode}"
        );
    }
}

#[test]
fn api_execution_preserves_stdout_and_exit_code() {
    let directory = ScratchDirectory::new();
    directory.write("hello.ts", include_str!("fixtures/hello.ts"));
    let output = directory.execute("jit", "hello.ts", &[]);
    assert_execution_success(&output, "compiler/execute fixture");
    assert_eq!(output.stdout, EXPECTED_STDOUT);
}

#[test]
fn tsc_argument_diagnostics_use_stdout() {
    let project = ScratchDirectory::new();
    let output = project
        .command()
        .args(["--target", "es3", "--ignoreConfig"])
        .current_dir(&project.path)
        .output()
        .expect("tsc argument validation starts");

    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stdout).contains("error TS5108:"));
    assert!(output.stderr.is_empty());
}

#[test]
fn api_execution_reports_bounded_resource_exhaustion() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "for (;;) {}\n");

    let response = project.execute_response("jit", "main.ts", &[]);

    let message = response["error"]["message"]
        .as_str()
        .expect("resource exhaustion is an API error");
    assert!(message.contains("fuel exhausted"), "{message}");
}

#[test]
fn api_aot_tools_do_not_read_the_protocol_stream() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "export const value = 1;\n");
    project.write("tool-stdin.rs", include_str!("fixtures/tool-stdin.rs"));
    let tool = project
        .path
        .join(format!("tool-stdin{}", std::env::consts::EXE_SUFFIX));
    let compiled = Command::new("rustc")
        .arg("--edition=2024")
        .arg(project.path.join("tool-stdin.rs"))
        .arg("-o")
        .arg(&tool)
        .output()
        .expect("stand-in tool compiler starts");
    assert_success(&compiled, "stand-in tool compiler");

    let marker = project.path.join("tool-stdin-eof");
    let mut child = project
        .command()
        .arg("--api")
        .env(
            if cfg!(target_env = "msvc") {
                "BAMTS_LINKER"
            } else {
                "CC"
            },
            &tool,
        )
        .env("BAMTS_STDIN_MARKER", &marker)
        .current_dir(&project.path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("bamts API child starts");
    let mut stdin = child.stdin.take().expect("API child stdin is piped");
    for request in [
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "root": project.path },
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "compiler/execute",
            "params": { "args": ["run", "--target", "aot", "main.ts"] },
        }),
    ] {
        let payload = serde_json::to_vec(&request).expect("API request serializes");
        stdin
            .write_all(&framed(&payload))
            .expect("API request is written");
    }
    stdin.flush().expect("API requests are flushed");

    let (reached_eof, output) = thread::scope(|scope| {
        let output = scope.spawn(move || wait_for_output(child, "bamts --api"));
        let deadline = Instant::now() + Duration::from_secs(30);
        while !marker.is_file() && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(20));
        }
        let reached_eof = marker.is_file();
        drop(stdin);
        (reached_eof, output.join().expect("API child is reaped"))
    });

    assert_success(&output, "bamts --api");
    assert!(
        reached_eof,
        "tool waited for protocol EOF\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let responses = decode_frames(&output.stdout);
    assert_eq!(responses.len(), 2, "initialize and execute both respond");
    let message = responses[1]["error"]["message"]
        .as_str()
        .expect("the stand-in linker deliberately fails");
    assert!(
        message.contains("tool stdin reached EOF before linking"),
        "{message}"
    );
}

/// Reports whether a live process runs the published AOT image. Publication
/// only proves the link finished: the server spawns the child afterwards, so
/// polling the process table is the deterministic startup signal the
/// cancellation test waits for before cancelling.
fn published_image_is_running(image_prefix: &str) -> bool {
    #[cfg(unix)]
    {
        let output = Command::new("ps").args(["-eo", "args"]).output();
        let Ok(output) = output else { return false };
        if !output.status.success() {
            return false;
        }
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .any(|line| line.contains(image_prefix))
    }
    #[cfg(windows)]
    {
        let output = Command::new("tasklist.exe")
            .args(["/FO", "CSV", "/NH"])
            .output();
        let Ok(output) = output else { return false };
        if !output.status.success() {
            return false;
        }
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .any(|line| line.contains(image_prefix))
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = image_prefix;
        false
    }
}

#[test]
fn api_aot_execution_is_bounded_by_request_cancellation() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "for (;;) {}\n");
    let requests = [
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "root": project.path },
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "compiler/execute",
            "params": { "args": ["run", "--target", "aot", "main.ts"] },
        }),
    ];
    let mut child = project
        .command()
        .arg("--api")
        .current_dir(&project.path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("bamts API child starts");
    let mut stdin = child.stdin.take().expect("API child stdin is piped");
    for request in requests {
        let payload = serde_json::to_vec(&request).expect("API request serializes");
        stdin
            .write_all(&framed(&payload))
            .expect("API request is written");
    }
    stdin.flush().expect("API requests are flushed");
    let published = project.path.join("cache").join("run");
    let image_prefix = format!("bamts-run-{}-", child.id());
    let image_published = || -> std::io::Result<bool> {
        let mut entries = match fs::read_dir(&published) {
            Ok(entries) => entries,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(false),
            Err(error) => return Err(error),
        };
        entries.try_fold(false, |found, entry| {
            let entry = entry?;
            let is_image = entry.file_name().to_str().is_some_and(|name| {
                name.starts_with(image_prefix.as_str())
                    && name.ends_with(std::env::consts::EXE_SUFFIX)
            });
            let is_file = is_image && entry.file_type()?.is_file();
            Ok(found || is_file)
        })
    };
    let (publication, output) = thread::scope(|scope| {
        let stdout = child.stdout.take().expect("API child stdout is piped");
        let stderr = child.stderr.take().expect("API child stderr is piped");
        let stdout = scope.spawn(move || read_output(stdout));
        let stderr = scope.spawn(move || read_output(stderr));
        let deadline = Instant::now() + Duration::from_secs(120);
        let publication = loop {
            match image_published() {
                Ok(false) if Instant::now() < deadline => {
                    thread::sleep(Duration::from_millis(20));
                }
                result => break result,
            }
        };
        // Wait for the linked child to start before cancelling. Publication only
        // proves the link finished, while `claim_published_executable` can still
        // report cancellation before any child launches, which would exercise
        // only the pre-spawn path (already covered by the
        // `post_link_cancellation_removes_published_executable` unit test).
        // The process-table poll is the deterministic startup signal: the child
        // loops forever, so once it appears it stays until cancellation kills it.
        // Record a missed startup instead of asserting here: panicking inside
        // `thread::scope` would join the stdout/stderr readers while the API
        // child is still alive, blocking them in `read_to_end` forever when
        // process detection never succeeds (for example, when `ps` is
        // unavailable). The assertion runs after the child is reaped below.
        let mut startup_timed_out = false;
        if matches!(publication, Ok(true)) && cfg!(any(unix, windows)) {
            let startup_deadline = Instant::now() + Duration::from_secs(120);
            while !published_image_is_running(&image_prefix) {
                if Instant::now() >= startup_deadline {
                    startup_timed_out = true;
                    break;
                }
                thread::sleep(Duration::from_millis(20));
            }
        }
        let cancel = serde_json::json!({
            "jsonrpc": "2.0",
            "method": "$/cancelRequest",
            "params": { "id": 2 },
        });
        let payload = serde_json::to_vec(&cancel).expect("cancel request serializes");
        stdin
            .write_all(&framed(&payload))
            .expect("cancel request is written");
        stdin.flush().expect("cancel request is flushed");
        let shutdown = serde_json::json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "shutdown",
        });
        let payload = serde_json::to_vec(&shutdown).expect("shutdown request serializes");
        stdin
            .write_all(&framed(&payload))
            .expect("shutdown request is written");
        stdin.flush().expect("shutdown request is flushed");
        // Keep stdin open across the wait: cancellation runs `taskkill`
        // while the transport still has a read pending on the protocol
        // stream, so closing stdin first would let a `taskkill` that
        // inherits stdin pass on Unix and start on Windows.
        let mut output =
            wait_for_output_with_timeout(child, "bamts --api", Duration::from_secs(30));
        drop(stdin);
        output.stdout = stdout.join().expect("stdout reader");
        output.stderr = stderr.join().expect("stderr reader");
        assert!(!startup_timed_out, "the published AOT child never started");
        (publication, output)
    });
    assert!(
        matches!(publication, Ok(true)),
        "the AOT image was never published: {publication:?}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_success(&output, "bamts --api");
    let responses = decode_frames(&output.stdout);
    assert_eq!(
        responses.len(),
        3,
        "initialize, cancelled execute, and shutdown all respond"
    );
    let message = responses[1]["error"]["message"]
        .as_str()
        .expect("a cancelled AOT request is an API error");
    assert_eq!(message, "request was cancelled");
    assert_eq!(
        responses[2],
        serde_json::json!({"jsonrpc": "2.0", "id": 3, "result": null}),
        "shutdown responds after cancellation with stdin open"
    );
    let mut remaining =
        fs::read_dir(&published).expect("AOT publication directory remains readable");
    assert!(
        remaining
            .next()
            .transpose()
            .expect("AOT publication directory entry is readable")
            .is_none(),
        "the cancelled AOT image is removed"
    );
}

/// The protocol stream stays with the transport while a request runs: a child
/// of `--api` that inherits it can take frames, and on Windows it cannot even
/// start while the transport waits for the next frame.
#[cfg(unix)]
#[test]
fn api_managed_children_do_not_read_the_protocol_stream() {
    use std::os::unix::fs::PermissionsExt;

    let project = ScratchDirectory::new();
    project.write("main.ts", "process.stdout.write(\"x\\n\");\n");
    project.write(
        "fake-cc",
        "#!/bin/sh\nIFS= read -r line\nprintf '%s' \"$line\" > \"$0.stdin\"\nexit 9\n",
    );
    let compiler = project.path.join("fake-cc");
    fs::set_permissions(&compiler, fs::Permissions::from_mode(0o700))
        .expect("fake compiler is executable");
    let requests = [
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "root": project.path },
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "compiler/execute",
            "params": { "args": ["run", "--target", "aot", "main.ts"] },
        }),
    ];
    let mut child = project
        .command()
        .arg("--api")
        .env("CC", &compiler)
        .current_dir(&project.path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("bamts API child starts");
    let mut stdin = child.stdin.take().expect("API child stdin is piped");
    for request in requests {
        let payload = serde_json::to_vec(&request).expect("API request serializes");
        stdin
            .write_all(&framed(&payload))
            .expect("API request is written");
    }
    stdin.flush().expect("API requests are flushed");
    let observed = project.path.join("fake-cc.stdin");
    let deadline = Instant::now() + Duration::from_secs(120);
    while !observed.is_file() {
        assert!(
            Instant::now() < deadline,
            "the compiler probe waited on the protocol stream"
        );
        thread::sleep(Duration::from_millis(20));
    }
    drop(stdin);
    let output = wait_for_output_with_timeout(child, "bamts --api", Duration::from_secs(30));
    assert_success(&output, "bamts --api");
    assert_eq!(
        fs::read(&observed).expect("the probe input is recorded"),
        b"",
        "the compiler probe read no protocol bytes"
    );
    let responses = decode_frames(&output.stdout);
    assert_eq!(responses.len(), 2, "initialize and execute both respond");
    let message = responses[1]["error"]["message"]
        .as_str()
        .expect("a rejected compiler is an API error");
    assert!(message.contains("is unavailable"), "{message}");
}

/// Node spawns `--api` with `stdio: "pipe"`, which is a socket pair on Unix;
/// the transport must serve the inherited descriptor because no pathname can
/// reopen a socket.
#[cfg(unix)]
#[test]
fn api_transport_serves_socket_backed_stdin() {
    let directory = ScratchDirectory::new();
    let (mut peer, child_stdin) = UnixStream::pair().expect("socket pair for child stdin");
    let child = directory
        .command()
        .arg("--api")
        .current_dir(&directory.path)
        .stdin(Stdio::from(OwnedFd::from(child_stdin)))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("bamts API child starts");

    let requests = [
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "root": directory.path },
        }),
        serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "shutdown",
        }),
    ];
    let mut input = Vec::new();
    for request in requests {
        let payload = serde_json::to_vec(&request).expect("API request serializes");
        input.extend(framed(&payload));
    }
    peer.write_all(&input).expect("API requests are written");

    // `peer` stays open across the wait: the child must exit because shutdown
    // was requested and its reader reaped, not because stdin reached EOF.
    let output = wait_for_output(child, "bamts --api");
    drop(peer);

    assert_success(&output, "bamts --api");
    let canonical_root = bamts_compiler::project::canonical::canonicalize(&directory.path)
        .expect("session root canonicalizes");
    let responses = decode_frames(&output.stdout);
    assert_eq!(
        responses,
        vec![
            serde_json::json!({
                "jsonrpc": "2.0",
                "id": 1,
                "result": {
                    "root": canonical_root.to_string_lossy(),
                    "methods": [
                        "service/open",
                        "service/update",
                        "service/close",
                        "service/snapshot",
                        "service/completions",
                        "service/definition",
                        "service/quickInfo",
                        "service/references",
                        "service/rename",
                        "service/diagnostics",
                    ],
                },
            }),
            serde_json::json!({
                "jsonrpc": "2.0",
                "id": 2,
                "result": null,
            }),
        ],
        "initialize and shutdown return exact protocol responses"
    );
}

#[cfg(unix)]
#[test]
fn api_rejects_unterminated_oversized_header_without_waiting_for_eof() {
    let directory = ScratchDirectory::new();
    let (mut peer, child_stdin) = UnixStream::pair().expect("socket pair for child stdin");
    let child = directory
        .command()
        .arg("--api")
        .current_dir(&directory.path)
        .stdin(Stdio::from(OwnedFd::from(child_stdin)))
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("bamts API child starts");
    peer.write_all(&[b'x'; 8 * 1024 + 1])
        .expect("oversized unterminated header is written");

    // Keep the socket open: rejection must depend on the byte budget, not EOF
    // or a delimiter supplied by the peer.
    let output = wait_for_output(child, "bamts --api oversized header");
    drop(peer);
    assert_success(&output, "bamts --api oversized header");
    let responses = decode_frames(&output.stdout);
    assert_eq!(responses.len(), 1);
    assert_eq!(responses[0]["id"], serde_json::Value::Null);
    assert_eq!(responses[0]["error"]["code"], -32700);
    assert!(
        responses[0]["error"]["message"]
            .as_str()
            .expect("parse error message")
            .contains("header block exceeds 8192 bytes")
    );
}

#[test]
fn aot_and_jit_share_process_argv_entrypoint_parity() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        r#"process.stdout.write(process.argv[0] + "\n");
process.stdout.write(process.argv[1] + "\n");
process.stdout.write(process.argv[2] + "\n");
process.stdout.write(process.argv[3] + "\n");
process.stdout.write(process.env.BAMTS_AOT_ENTRYPOINT === undefined ? "hidden\n" : "leaked\n");
"#,
    );

    let jit = project.execute("jit", "main.ts", &["first", "second"]);
    assert_execution_success(&jit, "compiler/execute JIT argv program");
    let aot = project.execute("aot", "main.ts", &["first", "second"]);
    assert_execution_success(&aot, "compiler/execute AOT argv program");

    let expected = format!(
        "bamts\n{}\nfirst\nsecond\nhidden\n",
        bamts_compiler::project::canonical::canonicalize(project.path.join("main.ts"))
            .expect("entrypoint canonicalizes")
            .display()
    );
    assert_eq!(jit.stdout, expected.as_bytes());
    assert_eq!(aot.stdout, jit.stdout);
}

#[cfg(unix)]
#[test]
fn lsp_rejects_malformed_headers_without_dispatching_the_next_frame() {
    for mut input in [
        vec![b'x'; 8 * 1024 + 1],
        b"Content-Length: 2\r\ncontent-length: 2\r\n\r\n{}".to_vec(),
        b"Not a header\r\nContent-Length: 2\r\n\r\n{}".to_vec(),
    ] {
        let directory = ScratchDirectory::new();
        input.extend(framed(
            br#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#,
        ));
        let (mut peer, child_stdin) = UnixStream::pair().expect("socket pair for child stdin");
        let child = directory
            .command()
            .arg("--lsp")
            .current_dir(&directory.path)
            .stdin(Stdio::from(OwnedFd::from(child_stdin)))
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("LSP child starts");
        peer.write_all(&input).expect("malformed input is written");
        let output = wait_for_output(child, "bamts --lsp malformed header");
        drop(peer);
        assert_eq!(output.status.code(), Some(1));
        assert!(
            output.stdout.is_empty(),
            "ambiguous framing must not dispatch JSON"
        );
        assert!(!stderr(&output).contains("panicked"));
    }
}

#[cfg(unix)]
#[test]
fn lsp_fragmented_typescript_edits_publish_errors_then_recover() {
    for chunk_size in [1, 3, 17, 4096] {
        let directory = ScratchDirectory::new();
        directory.write("main.ts", "const value: number = 7;\n");
        let uri = format!("file://{}", directory.path.join("main.ts").display());
        let requests = [
            serde_json::json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}),
            serde_json::json!({"jsonrpc":"2.0","method":"initialized","params":{}}),
            serde_json::json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{
                "uri":uri,"languageId":"typescript","version":1,"text":"const value: number = \"bad\";\n"
            }}}),
            serde_json::json!({"jsonrpc":"2.0","method":"textDocument/didChange","params":{
                "textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":"const value: number = 7;\n"}]
            }}),
            serde_json::json!({"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}),
            serde_json::json!({"jsonrpc":"2.0","method":"exit"}),
        ];
        let input: Vec<u8> = requests
            .iter()
            .flat_map(|request| framed(&serde_json::to_vec(request).expect("request serializes")))
            .collect();
        let mut child = directory
            .command()
            .arg("--lsp")
            .current_dir(&directory.path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("LSP child starts");
        let mut stdin = child.stdin.take().expect("piped stdin");
        for chunk in input.chunks(chunk_size) {
            stdin.write_all(chunk).expect("fragment is written");
        }
        drop(stdin);
        let output = wait_for_output(child, "bamts --lsp fragmented edits");
        assert_success(&output, "bamts --lsp fragmented edits");
        let responses = decode_frames(&output.stdout);
        let diagnostics: Vec<_> = responses
            .iter()
            .filter(|response| response["method"] == "textDocument/publishDiagnostics")
            .map(|response| {
                response["params"]["diagnostics"]
                    .as_array()
                    .expect("diagnostics")
            })
            .collect();
        assert_eq!(diagnostics.len(), 2, "{responses:?}");
        assert!(
            diagnostics[0]
                .iter()
                .any(|diagnostic| diagnostic["code"] == "BAMTS-C004"),
            "the invalid TypeScript must be checked: {responses:?}"
        );
        assert!(
            diagnostics[1]
                .iter()
                .all(|diagnostic| diagnostic["severity"] != 1),
            "the valid edit must clear stale errors: {responses:?}"
        );
        assert!(
            responses
                .iter()
                .any(|response| response["id"] == 2 && response.get("result").is_some())
        );
    }
}

#[test]
fn aot_and_jit_execute_non_decimal_bigint_literals() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        r#"const hex = 0x100000000000000000000000000000001n;
const octal = 0o20n;
const binary = 0b1_0000n;
if (
    hex !== 340282366920938463463374607431768211457n ||
    octal !== 16n ||
    binary !== 16n
) {
    throw "non-decimal BigInt mismatch";
}
process.stdout.write("ok\n");
"#,
    );

    let jit = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&jit, "compiler/execute JIT BigInt program");
    let aot = project.execute("aot", "main.ts", &[]);
    assert_execution_success(&aot, "compiler/execute AOT BigInt program");

    assert_eq!(jit.stdout, b"ok\n");
    assert_eq!(aot.stdout, jit.stdout);
}

#[test]
fn aot_and_jit_execute_classic_script_dynamic_imports() {
    let project = ScratchDirectory::new();
    project.write("main.ts", CLASSIC_DYNAMIC_IMPORT_PROGRAM);

    let jit = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&jit, "compiler/execute JIT classic dynamic import program");
    let aot = project.execute("aot", "main.ts", &[]);
    assert_execution_success(&aot, "compiler/execute AOT classic dynamic import program");

    assert_eq!(jit.stdout, b"function\n");
    assert_eq!(aot.stdout, jit.stdout);
}

#[test]
fn aot_and_jit_run_all_nested_finally_completions() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        r#"const trace: string[] = [];
function returnProbe(): number {
    try {
        try { return 7; } finally { trace.push("return-inner"); }
    } finally {
        trace.push("return-outer");
    }
}
trace.push("return:" + returnProbe());
try {
    try {
        try { throw "boom"; } finally { trace.push("throw-inner"); }
    } finally {
        trace.push("throw-outer");
    }
} catch (error) {
    trace.push("catch:" + error);
}
for (;;) {
    try {
        try { trace.push("break-body"); break; } finally { trace.push("break-inner"); }
    } finally {
        trace.push("break-outer");
    }
}
for (let i = 0; i < 2; i++) {
    try {
        try { trace.push("continue-body:" + i); continue; }
        finally { trace.push("continue-inner:" + i); }
    } finally {
        trace.push("continue-outer:" + i);
    }
}
process.stdout.write(trace.join(",") + "\n");
"#,
    );

    let expected = b"return-inner,return-outer,return:7,throw-inner,throw-outer,catch:boom,\
break-body,break-inner,break-outer,continue-body:0,continue-inner:0,continue-outer:0,\
continue-body:1,continue-inner:1,continue-outer:1\n";
    for target in ["jit", "aot"] {
        let output = project.execute(target, "main.ts", &[]);
        assert_execution_success(
            &output,
            &format!("compiler/execute {target} nested-finally program"),
        );
        assert_eq!(output.stdout, expected, "{target}");
    }
}

#[test]
fn aot_and_jit_run_labeled_control_flow() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        r#"const trace: string[] = [];
block: {
    trace.push("block");
    break block;
    trace.push("bad-block");
}
trace.push("after-block");
let visits = 0;
first: second: for (let i = 0; i < 3; i++) {
    visits++;
    if (i < 2) continue first;
    trace.push("loop:" + i);
}
trace.push("visits:" + visits);
exit: {
    try {
        try { trace.push("break-body"); break exit; }
        finally { trace.push("break-inner"); }
    } finally {
        trace.push("break-outer");
    }
    trace.push("bad-exit");
}
outer: for (let i = 0; i < 2; i++) {
    try {
        try { trace.push("continue-body:" + i); continue outer; }
        finally { trace.push("continue-inner:" + i); }
    } finally {
        trace.push("continue-outer:" + i);
    }
}
crossed: for (let i = 0; i < 2; i++) {
    try {
        for (let j = 0; j < 2; j++) {
            try { break crossed; } finally { trace.push("crossed-inner:" + i); }
        }
        trace.push("bad-crossed:" + i);
    } finally {
        trace.push("crossed-outer:" + i);
    }
}
choice: switch (1) {
    case 1: trace.push("switch"); break choice;
    default: trace.push("bad-switch");
}
process.stdout.write(trace.join(",") + "\n");
"#,
    );

    let expected = b"block,after-block,loop:2,visits:3,break-body,break-inner,break-outer,\
continue-body:0,continue-inner:0,continue-outer:0,continue-body:1,continue-inner:1,\
continue-outer:1,crossed-inner:0,crossed-outer:0,switch\n";
    for target in ["jit", "aot"] {
        let output = project.execute(target, "main.ts", &[]);
        assert_execution_success(
            &output,
            &format!("compiler/execute {target} labeled program"),
        );
        assert_eq!(output.stdout, expected, "{target}");
    }
}

#[test]
fn aot_and_jit_close_iterators_after_finally_and_preserve_body_throw() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        r#"const trace: string[] = [];
const iterable = {
    [Symbol.iterator]() {
        return {
            next() { return { value: 1, done: false }; },
            return() {
                trace.push("return()");
                throw "close-error";
            },
        };
    },
};
try {
    for (const value of iterable) {
        try {
            trace.push("body:" + value);
            throw "body-error";
        } finally {
            trace.push("finally");
        }
    }
} catch (error) {
    trace.push("catch:" + error);
}
process.stdout.write(trace.join(",") + "\n");
"#,
    );

    let expected = b"body:1,finally,return(),catch:body-error\n";
    for target in ["jit", "aot"] {
        let output = project.execute(target, "main.ts", &[]);
        assert_execution_success(
            &output,
            &format!("compiler/execute {target} iterator-close ordering program"),
        );
        assert_eq!(output.stdout, expected, "{target}");
    }
}

#[test]
fn aot_and_jit_share_escaped_identifier_identity() {
    let project = ScratchDirectory::new();
    project.write("dependency.ts", "export const \\u0076alue = 41;\n");
    project.write(
        "main.ts",
        r#"import { value as \u0061lias } from "./dependency.ts";
const increment = (\u{0000006e}: number) => n + 1;
process.stdout.write(String(increment(alias)) + "\n");
"#,
    );

    for target in ["jit", "aot"] {
        let output = project.execute(target, "main.ts", &[]);
        assert_execution_success(
            &output,
            &format!("compiler/execute {target} escaped-name program"),
        );
        assert_eq!(output.stdout, b"42\n", "{target}");
    }
}

#[test]
fn aot_fixture_matches_jit_stdout_and_exit_code() {
    let directory = ScratchDirectory::new();
    let (compile, executable) = directory.emit(&fixture().to_string_lossy(), "hello");
    assert_success(&compile, "bamts tsc-compatible emit");

    let output = Command::new(&executable)
        .output()
        .expect("compiled executable starts");
    assert_success(&output, "compiled fixture");
    assert_eq!(output.stdout, EXPECTED_STDOUT);
    let basename = executable
        .file_name()
        .and_then(|name| name.to_str())
        .expect("compiled fixture has a UTF-8 executable name");
    println!(
        "executable {}",
        serde_json::json!({
            "host": bamts_platform::host_triple(),
            "argv": [basename],
            "exit_code": output.status.code().expect("compiled fixture exited normally"),
            "stdout": output.stdout,
        })
    );
}

/// `/BREPRO` leaves the link time out of the file, so the Microsoft linker gives the
/// same bytes for the same inputs. The test pins the flag, which only it can set.
#[cfg(target_env = "msvc")]
#[test]
fn aot_executables_for_the_same_source_have_the_same_bytes() {
    let directory = ScratchDirectory::new();
    let mut images = Vec::new();
    for name in ["first", "second"] {
        let (compile, executable) = directory.emit(&fixture().to_string_lossy(), name);
        assert_success(&compile, "bamts tsc-compatible emit");
        images.push(fs::read(&executable).expect("the linked executable"));
        // The link time has a resolution of one second.
        std::thread::sleep(Duration::from_millis(1100));
    }
    assert!(images[0] == images[1], "the two executables differ");
}

/// `link.exe` looks for a library named without a path in its working directory
/// before `LIB`. A file in the project named like a system library must not be what
/// the executable is linked against.
#[cfg(target_env = "msvc")]
#[test]
fn a_file_in_the_project_named_like_a_system_library_is_not_linked() {
    let directory = ScratchDirectory::new();
    fs::write(directory.path.join("kernel32.lib"), b"not a library").expect("the stray file");
    let (compile, executable) = directory.emit(&fixture().to_string_lossy(), "hello");
    assert_success(&compile, "bamts emit beside a stray kernel32.lib");

    let output = Command::new(&executable)
        .output()
        .expect("compiled executable starts");
    assert_success(&output, "compiled fixture");
    assert_eq!(output.stdout, EXPECTED_STDOUT);
}

/// A recursion past the guest stack throws `RangeError`, which ends the program with
/// exit code 1, as in Node. A native stack overflow would end the process with no
/// message, with 0xC00000FD on Windows.
#[test]
fn aot_deep_recursion_throws_range_error_before_the_end_of_the_stack() {
    let output = run_compiled_module(
        "function down(n: number): number {\n  return n === 0 ? 0 : 1 + down(n - 1);\n}\n\
         console.log(down(100000));\n\
         export {};\n",
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "stderr:\n{stderr}");
    assert!(
        stderr.contains("Maximum call stack size exceeded"),
        "stderr:\n{stderr}"
    );
}

/// The guest stack of a compiled program is about as deep as that of Node, and each
/// call that passes it throws `RangeError`: a recursion, a recursion through a
/// builtin callback, a construction, a construction through a builtin, a generator
/// delegation, a proxy chain, and chains of generators and of async generators that
/// resume the next one. The output is that of Node 24.
#[test]
fn a_compiled_program_has_a_stack_as_deep_as_node() {
    let output = run_compiled_module(
        "// @ts-nocheck\n\
         function down(n) { return down(n + 1) + 1; }\n\
         try { down(0); } catch (error) { console.log(error instanceof RangeError, error.message); }\n\
         const callback = () => [0].map(callback);\n\
         try { callback(); } catch (error) { console.log(error.name); }\n\
         class Deep { constructor(n) { new Deep(n + 1); } }\n\
         try { new Deep(0); } catch (error) { console.log(error.name); }\n\
         class Reflected { constructor(n) { Reflect.construct(Reflected, [n + 1]); } }\n\
         try { new Reflected(0); } catch (error) { console.log(error.name); }\n\
         function* nest() { yield* nest(); }\n\
         try { [...nest()]; } catch (error) { console.log(error.name); }\n\
         let proxy = {};\n\
         for (let i = 0; i < 20000; i++) proxy = new Proxy(proxy, {});\n\
         try { proxy.x; } catch (error) { console.log(error.name); }\n\
         const chain = [];\n\
         function* link(i) { chain[i + 1].next(); }\n\
         for (let i = 0; i < 20000; i++) chain.push(link(i));\n\
         try { chain[0].next(); } catch (error) { console.log(error.name); }\n\
         const tasks = [];\n\
         async function* task(i) { await tasks[i + 1].next(); }\n\
         for (let i = 0; i < 20000; i++) tasks.push(task(i));\n\
         tasks[0].next().then(() => console.log('done'), (error) => console.log(error.name));\n\
         function count(n) { return n === 0 ? 0 : 1 + count(n - 1); }\n\
         console.log(count(5000));\n\
         export {};\n",
    );
    assert_success(&output, "the calls past the guest stack");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "true Maximum call stack size exceeded\nRangeError\nRangeError\nRangeError\nRangeError\n\
         RangeError\nRangeError\n5000\nRangeError\n"
    );
}

/// The compiler recurses on the main thread, whose stack `link.exe` sets to 1 MiB
/// unless the build asks for more. This depth overflowed that stack.
#[cfg(target_env = "msvc")]
#[test]
fn deep_nesting_does_not_overflow_the_stack_of_the_main_thread() {
    let directory = ScratchDirectory::new();
    let source = format!("const nested = {}0{};\n", "[".repeat(50), "]".repeat(50));
    directory.write("nested.ts", &source);

    assert_success(&directory.check("nested.ts"), "bamts check of deep nesting");
}

#[test]
fn jit_runs_two_module_program_with_live_imported_mutation() {
    let project = ScratchDirectory::new();
    project.write("dependency.ts", "export let value = 1; value = 2;\n");
    project.write(
        "main.ts",
        "import { value } from './dependency.js'; console.log(value);\n",
    );

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute two-module JIT");
    assert_eq!(output.stdout, b"2\n");
}

/// Runs one compiled module and returns its output.
fn run_compiled_module(source: &str) -> std::process::Output {
    let project = ScratchDirectory::new();
    project.write("main.ts", source);
    let (compile, executable) = project.emit("main.ts", "module");
    assert_success(&compile, "bamts emit of a module");
    Command::new(&executable)
        .output()
        .expect("the compiled module starts")
}

/// An import of a module's own export shares a cell with the export. The module
/// writes the cell through the export, and only the import is read-only.
#[test]
fn a_module_writes_the_export_that_it_imports() {
    let output = run_compiled_module(
        "// @ts-nocheck\n\
         import self from \"./main.js\";\n\
         import { count as other } from \"./main.js\";\n\
         export let count = 1;\n\
         count = 2;\n\
         export default 42;\n\
         console.log(self, other);\n\
         try {\n  other = 3;\n} catch (error) {\n  console.log(error.name);\n}\n",
    );
    assert_success(&output, "the module that imports itself");
    assert_eq!(output.stdout, b"42 2\nTypeError\n");
}

#[test]
fn a_read_before_a_module_binding_is_initialized_can_be_caught() {
    let output = run_compiled_module(
        "// @ts-nocheck\n\
         import * as self from \"./main.js\";\n\
         import { later as other } from \"./main.js\";\n\
         for (const read of [() => later, () => other, () => self.later]) {\n\
           try {\n    read();\n  } catch (error) {\n    console.log(error.name);\n  }\n\
         }\n\
         export let later = 1;\n\
         console.log(later, other, self.later);\n",
    );
    assert_success(&output, "the reads before initialization");
    assert_eq!(
        output.stdout,
        b"ReferenceError\nReferenceError\nReferenceError\n1 1 1\n"
    );
}

/// A fatal error before the first `await` aborts the module in the turn that runs
/// it, and then settles it again on the way out. A call with more arguments than
/// the runtime takes is such an error.
#[test]
fn a_fatal_error_before_the_first_await_is_reported() {
    let output = run_compiled_module(
        "Math.max(...new Array(70000).fill(0));\n\
         await 1;\n",
    );
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("exceeds runtime limit"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}

/// The API keeps a budget of 1,000,000 instructions and 64 MiB, so that a request
/// ends. A compiled program runs for its user and has neither.
#[test]
fn an_executable_runs_past_the_budget_of_the_api() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "let total = 0;\n\
         for (let index = 0; index < 1100000; index++) {\n  total += 1;\n}\n\
         const parts: string[] = [];\n\
         for (let index = 0; index < 40; index++) {\n  parts.push(\"x\".repeat(1 << 20));\n}\n\
         console.log(total, parts.join(\"\").length);\n",
    );

    let (compile, executable) = project.emit("main.ts", "long");
    assert_success(&compile, "bamts emit of a long program");
    let output = Command::new(&executable)
        .output()
        .expect("the long program starts");
    assert_success(&output, "the compiled long program");
    assert_eq!(output.stdout, b"1100000 41943040\n");
}

#[test]
fn aot_runs_two_module_program_with_live_imported_mutation() {
    let project = ScratchDirectory::new();
    project.write("dependency.ts", "export let value = 1; value = 2;\n");
    project.write(
        "main.ts",
        "import { value } from './dependency.js'; console.log(value);\n",
    );
    let (compile, executable) = project.emit("main.ts", "two-module");
    assert_success(&compile, "bamts tsc-compatible two-module emit");

    let output = Command::new(&executable)
        .output()
        .expect("two-module AOT executable starts");
    assert_success(&output, "compiled two-module program");
    assert_eq!(output.stdout, b"2\n");
}

#[test]
fn jit_preserves_lone_surrogates_end_to_end() {
    let project = ScratchDirectory::new();
    project.write("main.ts", UTF16_PROGRAM);

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute UTF-16 JIT");
    assert_eq!(output.stdout, UTF16_STDOUT);
}

#[test]
fn aot_preserves_lone_surrogates_end_to_end() {
    let project = ScratchDirectory::new();
    project.write("main.ts", UTF16_PROGRAM);
    let (compile, executable) = project.emit("main.ts", "utf16");
    assert_success(&compile, "bamts tsc-compatible UTF-16 emit");

    let output = Command::new(&executable)
        .output()
        .expect("UTF-16 AOT executable starts");
    assert_success(&output, "compiled UTF-16 program");
    assert_eq!(output.stdout, UTF16_STDOUT);
}

#[test]
fn jit_supports_apply_and_bound_callables() {
    let project = ScratchDirectory::new();
    project.write("main.ts", CALLABLE_PROGRAM);

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute callable JIT");
    assert!(output.stdout.is_empty());
}

/// Builtins that call builtins with no guest call between them: `String` of an
/// array nested past the native stack. Node throws `RangeError` and goes on.
const NESTED_STRING_PROGRAM: &str = "let nested: unknown[] = [];\n\
     for (let i = 0; i < DEPTH; i++) nested = [nested];\n\
     try { String(nested); } catch (error) { console.log((error as Error).name); }\n\
     console.log(\"ok\");\n";

/// An array whose `join` is `toString` calls itself through builtins alone, so it
/// passes any stack bound, however deep that is.
const BUILTIN_CYCLE_PROGRAM: &str = "const cycle: any = [];\n\
     cycle.join = Array.prototype.toString;\n\
     try { String(cycle); } catch (error) { console.log((error as Error).name); }\n\
     console.log(\"ok\");\n";

#[test]
fn jit_throws_range_error_for_builtins_that_call_builtins_without_end() {
    let project = ScratchDirectory::new();
    project.write("main.ts", BUILTIN_CYCLE_PROGRAM);

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute builtin cycle JIT");
    assert_eq!(output.stdout, b"RangeError\nok\n");
}

/// Node does not load a JavaScript module that breaks an early error, in the
/// entrypoint or in a module that it imports. The CLI does not run one either.
#[test]
fn a_javascript_module_with_an_early_error_does_not_run() {
    let project = ScratchDirectory::new();
    project.write(
        "main.js",
        "import { a } from \"./m.js\";\nconsole.log(a);\n",
    );
    project.write("m.js", "export const a;\n");
    project.write(
        "class.js",
        "class C { constructor() {} \"constructor\"() {} }\nconsole.log(1);\n",
    );
    for (entrypoint, message) in [
        ("main.js", "this declaration needs a value"),
        ("class.js", "a class has one constructor"),
    ] {
        for target in ["--jit", "--aot"] {
            let output = project
                .command()
                .args(["--run", target, "--js-compat", entrypoint])
                .current_dir(&project.path)
                .output()
                .expect("bamts run starts");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert_eq!(
                output.status.code(),
                Some(1),
                "{entrypoint} {target}: {stderr}"
            );
            assert!(output.stdout.is_empty(), "{entrypoint} {target}");
            assert!(stderr.contains(message), "{entrypoint} {target}: {stderr}");
        }
    }
}

/// Node and the AOT tier both read an array nested 2,000 deep, so the JIT reads
/// it too.
#[test]
fn jit_reads_a_nested_array_as_deep_as_node_does() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "let nested: unknown[] = [];\n\
         for (let i = 0; i < 2000; i++) nested = [nested];\n\
         console.log(JSON.stringify(String(nested)));\n",
    );

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute deep String JIT");
    assert_eq!(output.stdout, b"\"\"\n");
}

/// Node parses JSON of any depth and writes it several thousand levels deep. Both
/// tiers do too, past the 256 levels where they stopped before.
#[test]
fn json_reads_and_writes_text_far_deeper_than_256_levels() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "const deep = (depth: number): string => \"[\".repeat(depth) + \"]\".repeat(depth);\n\
         JSON.parse(deep(100000));\n\
         console.log(\"parsed\");\n\
         console.log(JSON.stringify(JSON.parse(deep(3000))) === deep(3000));\n",
    );
    for target in ["--jit", "--aot"] {
        let output = project
            .command()
            .args(["--run", target, "main.ts"])
            .current_dir(&project.path)
            .output()
            .expect("bamts run starts");
        assert!(
            output.status.success(),
            "{target}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, b"parsed\ntrue\n", "{target}");
    }
}

#[test]
fn aot_throws_range_error_for_builtins_that_call_builtins_without_end() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        &NESTED_STRING_PROGRAM.replace("DEPTH", "1000000"),
    );
    let (compile, executable) = project.emit("main.ts", "nested");
    assert_success(&compile, "bamts tsc-compatible nested String AOT emit");

    let output = Command::new(&executable)
        .output()
        .expect("nested String AOT executable starts");
    assert_success(&output, "compiled nested String program");
    assert_eq!(output.stdout, b"RangeError\nok\n");
}

#[test]
fn aot_supports_apply_and_bound_callables() {
    let project = ScratchDirectory::new();
    project.write("main.ts", CALLABLE_PROGRAM);
    let (compile, executable) = project.emit("main.ts", "callable");
    assert_success(&compile, "bamts tsc-compatible callable AOT emit");

    let output = Command::new(&executable)
        .output()
        .expect("callable AOT executable starts");
    assert_success(&output, "compiled callable program");
    assert!(output.stdout.is_empty());
}

#[test]
fn aot_runs_node_vm_in_new_context() {
    let project = ScratchDirectory::new();
    project.write("main.ts", VM_PROGRAM);
    let (compile, executable) = project.emit("main.ts", "node-vm");
    assert_success(&compile, "bamts tsc-compatible node:vm AOT emit");

    let output = Command::new(&executable)
        .output()
        .expect("node:vm AOT executable starts");
    assert_success(&output, "compiled node:vm program");
    assert!(
        !stderr(&output).contains("bamts: aot runtime"),
        "{}",
        stderr(&output)
    );
    assert_eq!(output.stdout, b"2\nobject\n");
}

#[test]
fn jit_runs_external_import_equals_with_one_binding() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        r#"import util = require('node:util');
process.stdout.write(String(typeof util.parseArgs) + "\n");
"#,
    );

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute import-equals JIT");
    assert_eq!(output.stdout, b"function\n");
}

#[test]
fn jit_runs_local_commonjs_style_import_equals_with_one_binding() {
    let project = ScratchDirectory::new();
    project.write("dependency.ts", "export const value = 41;\n");
    project.write(
        "main.ts",
        r#"import dependency = require('./dependency.js');
process.stdout.write(String(dependency.value + 1) + "\n");
"#,
    );

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute local import-equals JIT");
    assert_eq!(output.stdout, b"42\n");
}

#[test]
fn run_hides_unrequested_default_lint_warnings() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "export const value: any = 1;\nconsole.log(value);\n",
    );

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute default lint warnings");
    assert_eq!(output.stdout, b"1\n");
    assert!(
        !String::from_utf8_lossy(&output.stderr).contains("BAMTS-W017"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn run_preserves_project_configured_lint_warnings() {
    let project = ScratchDirectory::new();
    project.write("bamts.toml", "[lints.rules]\nexplicit-any = \"warn\"\n");
    project.write(
        "main.ts",
        "export const value: any = 1;\nconsole.log(value);\n",
    );

    let output = project.execute("jit", "main.ts", &[]);
    assert_execution_success(&output, "compiler/execute configured lint warnings");
    assert_eq!(output.stdout, b"1\n");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("BAMTS-W017"), "{stderr}");
    assert!(stderr.contains("explicit-any"), "{stderr}");
}

#[test]
fn check_reports_dependency_errors() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "import './dependency.ts';\n");
    project.write("dependency.ts", "const = 1;\n");

    let output = project.check("main.ts");

    assert!(!output.status.success());
    assert_eq!(output.status.code(), Some(1));
    let stdout = stdout(&output);
    assert!(stdout.contains("dependency.ts"), "{}", stdout);
}

#[test]
fn check_loads_type_only_dependencies() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "import type { Shape } from './types.ts';\nexport const loaded = true;\n",
    );
    project.write("types.ts", "export interface Shape { value: string }\n");

    assert_success(&project.check("main.ts"), "bamts check type-only graph");
}

#[test]
fn check_loads_diamond_graph_once() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "import './left.ts';\nimport './right.ts';\n");
    project.write("left.ts", "import './leaf.ts';\nexport const left = 1;\n");
    project.write("right.ts", "import './leaf.ts';\nexport const right = 2;\n");
    project.write("leaf.ts", "export const leaf = 3;\n");

    assert_success(&project.check("main.ts"), "bamts check diamond graph");
}

#[test]
fn check_accepts_module_cycles() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "import './a.ts';\n");
    project.write("a.ts", "import './b.ts';\nexport const a = 1;\n");
    project.write("b.ts", "import './a.ts';\nexport const b = 2;\n");

    assert_success(&project.check("main.ts"), "bamts check cyclic graph");
}

#[test]
fn check_applies_project_lint_config_to_dependencies() {
    let project = ScratchDirectory::new();
    project.write("bamts.toml", "[lints.rules]\nexplicit-any = \"deny\"\n");
    project.write("src/main.ts", "import '../dependency.ts';\n");
    project.write("dependency.ts", "export const value: any = 1;\n");

    let output = project.check_from("src", "main.ts");

    assert!(!output.status.success());
    let stdout = stdout(&output);
    assert!(stdout.contains("dependency.ts"), "{stdout}");
    assert!(stdout.contains("BAMTS-W017"), "{stdout}");
}

#[test]
fn check_renders_multi_file_diagnostics_in_stable_source_order() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "import './first.ts';\nimport './second.ts';\n");
    project.write("first.ts", "const = 1;\n");
    project.write("second.ts", "const = 2;\n");

    let first = project.check("main.ts");
    let second = project.check("main.ts");

    assert!(!first.status.success());
    assert_eq!(first.stdout, second.stdout);
    let stdout = stdout(&first);
    let first_position = stdout.find("first.ts").expect("first diagnostic");
    let second_position = stdout.find("second.ts").expect("second diagnostic");
    assert!(first_position < second_position, "{stdout}");
}

fn assert_not_implemented(output: &Output, option: &str) {
    assert_eq!(
        output.status.code(),
        Some(5),
        "exit: {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        stdout(output),
        stderr(output)
    );
    assert_eq!(
        stderr(output),
        format!(
            "error TS5047: Compiler option '--{option}' has no canonical native driver mapping.\n"
        )
    );
    assert!(stdout(output).is_empty(), "{}", stdout(output));
}

fn assert_parse_failure(output: &Output, code: u32, message: &str) {
    assert_eq!(
        output.status.code(),
        Some(1),
        "exit: {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        stdout(output),
        stderr(output)
    );
    assert!(stderr(output).is_empty());
    let out = stdout(output);
    assert!(out.contains(&format!("error TS{code}: {message}")), "{out}");
}

#[test]
fn project_mode_forwards_native_option_overrides() {
    let project = ScratchDirectory::new();
    project.write("src/main.ts", "export const answer = 42;\n");
    project.write(
        "tsconfig.json",
        r#"{"files":["src/main.ts"],"compilerOptions":{"rootDir":"src","outDir":"config-out","declaration":true}}"#,
    );

    let forwarded = project
        .command()
        .args([
            "-p",
            "tsconfig.json",
            "--outDir",
            "cli-out",
            "--declaration",
            "false",
            "--pretty",
            "false",
        ])
        .current_dir(&project.path)
        .output()
        .expect("project compile starts");

    assert_success(&forwarded, "project compile with CLI overrides");
    assert!(project.path.join("cli-out/main.js").is_file());
    assert!(
        !project.path.join("cli-out/main.d.ts").exists(),
        "the declaration override must disable the config declaration"
    );
    assert!(
        !project.path.join("config-out").exists(),
        "config outDir must not be used while the CLI override applies"
    );
}

#[test]
fn project_mode_rejects_unimplemented_options() {
    let project = ScratchDirectory::new();
    project.write("src/main.ts", "export const answer = 42;\n");
    project.write(
        "tsconfig.json",
        r#"{"files":["src/main.ts"],"compilerOptions":{"outDir":"dist"}}"#,
    );

    for (option, name) in [
        (vec!["--watch"], "watch"),
        (vec!["--ignoreConfig"], "ignoreConfig"),
    ] {
        let output = project
            .command()
            .args(["-p", "tsconfig.json", "--pretty", "false"])
            .args(&option)
            .current_dir(&project.path)
            .output()
            .expect("project option gate starts");
        assert_not_implemented(&output, name);
    }

    assert!(
        !project.path.join("dist").exists(),
        "option classification must precede project loading"
    );
}

#[test]
fn project_mode_lists_files_and_list_only_skips_emit() {
    let project = ScratchDirectory::new();
    project.write("src/main.ts", "import './dependency.ts';\n");
    project.write("src/dependency.ts", "export const answer = 42;\n");
    project.write(
        "tsconfig.json",
        r#"{"files":["src/main.ts"],"compilerOptions":{"outDir":"dist"}}"#,
    );

    let only = project
        .command()
        .args(["-p", "tsconfig.json", "--listFilesOnly"])
        .current_dir(&project.path)
        .output()
        .expect("listFilesOnly starts");
    assert!(only.status.success(), "{}", stderr(&only));
    let only_stdout = stdout(&only);
    assert!(only_stdout.contains("dependency.ts"), "{only_stdout}");
    assert!(only_stdout.contains("main.ts"), "{only_stdout}");
    assert!(!project.path.join("dist").exists());

    let listed = project
        .command()
        .args(["-p", "tsconfig.json", "--listFiles"])
        .current_dir(&project.path)
        .output()
        .expect("listFiles starts");
    assert!(listed.status.success(), "{}", stderr(&listed));
    let listed_stdout = stdout(&listed);
    assert!(listed_stdout.contains("dependency.ts"), "{listed_stdout}");
    assert!(listed_stdout.contains("main.ts"), "{listed_stdout}");
    assert!(project.path.join("dist/main.js").is_file());
    assert!(project.path.join("dist/dependency.js").is_file());
}

#[test]
fn build_mode_rejects_unimplemented_options() {
    let project = ScratchDirectory::new();
    project.write("src/main.ts", "export const answer = 42;\n");
    project.write(
        "tsconfig.json",
        r#"{"files":["src/main.ts"],"compilerOptions":{"rootDir":"src","outDir":"dist"}}"#,
    );

    for (option, name) in [
        (vec!["--watch"], "watch"),
        (vec!["--builders", "4"], "builders"),
        (vec!["--noEmit"], "noEmit"),
        (vec!["--incremental"], "incremental"),
    ] {
        let output = project
            .command()
            .args(["--build", "tsconfig.json"])
            .args(&option)
            .current_dir(&project.path)
            .output()
            .expect("build option gate starts");
        assert_not_implemented(&output, name);
    }

    assert!(
        !project.path.join("dist").exists(),
        "option classification must precede any build work"
    );
}

#[test]
fn build_and_clean_reject_malformed_reference_compiler_options() {
    for inherited in [false, true] {
        let project = ScratchDirectory::new();
        project.write(
            "tsconfig.json",
            r#"{"files":[],"references":[{"path":"./good"},{"path":"./lib"}]}"#,
        );
        project.write(
            "good/tsconfig.json",
            r#"{"files":["main.ts"],"compilerOptions":{"composite":true}}"#,
        );
        project.write("good/main.ts", "export const value = 1;\n");
        let built = project
            .command()
            .args(["--build", "good/tsconfig.json"])
            .current_dir(&project.path)
            .output()
            .expect("valid reference output is recorded");
        assert_success(&built, "valid reference build");
        let output_path = project.path.join("good/main.js");
        let build_info_path = project.path.join("good/tsconfig.tsbuildinfo");
        let recorded_output = fs::read(&output_path).expect("JavaScript output was emitted");
        let recorded_build_info = fs::read(&build_info_path).expect("build outputs were recorded");

        project.write("lib/main.ts", "export const value = 2;\n");
        let offending_config = if inherited {
            project.write("lib/base.json", r#"{"compilerOptions":[]}"#);
            project.write(
                "lib/tsconfig.json",
                r#"{"extends":"./base.json","files":["main.ts"],"compilerOptions":{}}"#,
            );
            "lib/base.json"
        } else {
            project.write(
                "lib/tsconfig.json",
                r#"{"files":["main.ts"],"compilerOptions":[]}"#,
            );
            "lib/tsconfig.json"
        };
        for flags in [&[][..], &["--clean"][..]] {
            let output = project
                .command()
                .args(["--build", "tsconfig.json"])
                .args(flags)
                .current_dir(&project.path)
                .output()
                .expect("malformed reference validation starts");
            let diagnostic = format!("{}{}", stdout(&output), stderr(&output));
            assert!(!output.status.success(), "{diagnostic}");
            assert!(diagnostic.contains("compilerOptions"), "{diagnostic}");
            assert!(
                diagnostic.contains(&project.path.join(offending_config).display().to_string()),
                "{diagnostic}"
            );
            assert_eq!(fs::read(&output_path).unwrap(), recorded_output);
            assert_eq!(fs::read(&build_info_path).unwrap(), recorded_build_info);
            assert!(!project.path.join("lib/main.js").exists());
        }

        let cleaned = project
            .command()
            .args(["--build", "--clean", "good/tsconfig.json"])
            .current_dir(&project.path)
            .output()
            .expect("valid reference cleanup starts");
        assert_success(&cleaned, "valid reference cleanup");
        assert!(!output_path.exists());
        assert!(!build_info_path.exists());
    }
}

#[test]
fn build_mode_consumes_build_controls_and_reports_verbose_status() {
    let project = ScratchDirectory::new();
    project.write("src/main.ts", "export const answer = 42;\n");
    project.write(
        "tsconfig.json",
        r#"{"files":["src/main.ts"],"compilerOptions":{"composite":true,"rootDir":"src","outDir":"dist"}}"#,
    );

    let building = project
        .command()
        .args(["--build", "--verbose", "--pretty", "false"])
        .current_dir(&project.path)
        .output()
        .expect("verbose first build starts");
    assert_success(&building, "verbose first build");
    let building_out = stdout(&building);
    assert!(
        building_out.contains("Building project '"),
        "{building_out}"
    );
    assert!(project.path.join("dist/main.js").is_file());

    let forced = project
        .command()
        .args([
            "--build",
            "--force",
            "--stopBuildOnErrors",
            "false",
            "--pretty",
            "false",
        ])
        .current_dir(&project.path)
        .output()
        .expect("forced rebuild starts");
    assert_success(&forced, "forced rebuild consumes build controls");

    let up_to_date = project
        .command()
        .args(["--build", "--verbose", "--pretty", "false"])
        .current_dir(&project.path)
        .output()
        .expect("verbose up-to-date build starts");
    assert_success(&up_to_date, "verbose up-to-date build");
    let up_to_date_out = stdout(&up_to_date);
    assert!(up_to_date_out.contains("is up to date"), "{up_to_date_out}");
    assert!(up_to_date_out.contains("tsconfig.json"), "{up_to_date_out}");
}

#[test]
fn show_config_direct_matches_typescript_bytes() {
    let project = ScratchDirectory::new();
    project.write("file.ts", "export const value = 1;\n");

    let output = project
        .command()
        .args([
            "--showConfig",
            "--ignoreConfig",
            "file.ts",
            "--target",
            "ES2024",
            "--strict",
            "false",
        ])
        .current_dir(&project.path)
        .output()
        .expect("showConfig direct probe starts");

    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert!(stderr(&output).is_empty(), "{}", stderr(&output));
    let expected = "{\n    \"compilerOptions\": {\n        \"strict\": false,\n        \"target\": \"es2024\"\n    },\n    \"files\": [\n        \"./file.ts\"\n    ]\n}\n";
    assert_eq!(stdout(&output), expected);
}

#[test]
fn show_config_project_merges_effective_view_without_emit() {
    let project = ScratchDirectory::new();
    project.write("app/src/main.ts", "export const main = 1;\n");
    project.write(
        "app/src/helper.ts",
        "import { lib } from '../../shared/lib';\nexport const main = lib;\n",
    );
    project.write("shared/lib/src/lib.ts", "export const lib = 1;\n");
    project.write(
        "shared/tsconfig.json",
        r#"{"compilerOptions":{"composite":true,"outDir":"out"},"include":["lib/src/**/*"]}"#,
    );
    project.write(
        "app/tsconfig.base.json",
        r#"{"compilerOptions":{"target":"ES2020","noUnusedLocals":true}}"#,
    );
    project.write(
        "app/tsconfig.json",
        r#"{"extends":"./tsconfig.base.json","compilerOptions":{"target":"ES2022","outDir":"dist","module":"nodenext"},"include":["src/**/*"],"exclude":["node_modules"],"references":[{"path":"../shared"}]}"#,
    );

    let output = project
        .command()
        .args(["--showConfig", "-p", "app"])
        .current_dir(&project.path)
        .output()
        .expect("showConfig project probe starts");

    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert!(stderr(&output).is_empty(), "{}", stderr(&output));
    let text = stdout(&output);
    // Exact structural assertion: parse the document and verify the JSON
    // shape. serde_json sorts object keys (BTreeMap), so key ordering is
    // verified separately by text position below.
    let json: serde_json::Value =
        serde_json::from_str(text.trim_end()).expect("showConfig output is valid JSON");
    let root = json.as_object().expect("root is a JSON object");

    // Top-level keys are exactly the TypeScript project document keys.
    // This fails if any implied option leaks to the document root.
    let expected_top_keys = [
        "compilerOptions",
        "references",
        "files",
        "include",
        "exclude",
    ];
    assert_eq!(
        root.len(),
        expected_top_keys.len(),
        "top-level key count: {text}"
    );
    for key in expected_top_keys {
        assert!(
            root.contains_key(key),
            "missing top-level key \"{key}\": {text}"
        );
    }
    assert!(
        !root.contains_key("moduleResolution") && !root.contains_key("moduleDetection"),
        "implied option leaked to top level: {text}",
    );

    // `extends` is never emitted; the child overrides the base.
    let compiler_options = root
        .get("compilerOptions")
        .and_then(|v| v.as_object())
        .expect("compilerOptions is an object");
    assert!(!compiler_options.contains_key("extends"), "{text}");
    assert_eq!(
        compiler_options.get("target").and_then(|v| v.as_str()),
        Some("es2022")
    );
    assert_eq!(
        compiler_options.get("module").and_then(|v| v.as_str()),
        Some("nodenext")
    );
    assert_eq!(
        compiler_options.get("outDir").and_then(|v| v.as_str()),
        Some("./dist")
    );
    assert_eq!(
        compiler_options
            .get("noUnusedLocals")
            .and_then(|v| v.as_bool()),
        Some(true)
    );

    // Implied options are nested inside `compilerOptions`, not at the root.
    assert_eq!(
        compiler_options
            .get("moduleResolution")
            .and_then(|v| v.as_str()),
        Some("nodenext"),
        "moduleResolution must be inside compilerOptions: {text}",
    );
    assert_eq!(
        compiler_options
            .get("moduleDetection")
            .and_then(|v| v.as_str()),
        Some("force"),
        "moduleDetection must be inside compilerOptions: {text}",
    );

    // References, files, include, exclude.
    let references = root
        .get("references")
        .and_then(|v| v.as_array())
        .expect("references array");
    assert_eq!(references.len(), 1, "{text}");
    assert_eq!(
        references[0].get("path").and_then(|v| v.as_str()),
        Some("../shared"),
        "{text}",
    );
    let files = root
        .get("files")
        .and_then(|v| v.as_array())
        .expect("files array");
    let file_paths: Vec<&str> = files
        .iter()
        .map(|v| v.as_str().expect("file string"))
        .collect();
    assert!(file_paths.contains(&"./src/main.ts"), "{text}");
    assert!(file_paths.contains(&"./src/helper.ts"), "{text}");
    let include = root
        .get("include")
        .and_then(|v| v.as_array())
        .expect("include array");
    assert_eq!(
        include
            .iter()
            .map(|v| v.as_str().expect("include string"))
            .collect::<Vec<_>>(),
        vec!["./src/**/*"],
        "{text}",
    );
    let exclude = root
        .get("exclude")
        .and_then(|v| v.as_array())
        .expect("exclude array");
    assert_eq!(
        exclude
            .iter()
            .map(|v| v.as_str().expect("exclude string"))
            .collect::<Vec<_>>(),
        vec!["./node_modules"],
        "{text}",
    );

    // Top-level TypeScript order: compilerOptions, references, files,
    // include, exclude.
    let options_at = text
        .find("\"compilerOptions\"")
        .expect("compilerOptions key");
    let references_at = text.find("\"references\"").expect("references key");
    let files_at = text.find("\"files\"").expect("files key");
    let include_at = text.find("\"include\"").expect("include key");
    let exclude_at = text.find("\"exclude\"").expect("exclude key");
    assert!(options_at < references_at, "{text}");
    assert!(references_at < files_at, "{text}");
    assert!(files_at < include_at, "{text}");
    assert!(include_at < exclude_at, "{text}");

    // Implied options appear inside the compilerOptions block (after the
    // explicit entries, before the block closes) — not between top-level
    // keys.
    let module_resolution_at = text
        .find("\"moduleResolution\"")
        .expect("moduleResolution key");
    let module_detection_at = text
        .find("\"moduleDetection\"")
        .expect("moduleDetection key");
    let module_at = text.find("\"module\":").expect("module key");
    assert!(
        module_at < module_resolution_at,
        "explicit before implied: {text}"
    );
    assert!(
        module_resolution_at < module_detection_at,
        "implied order: {text}"
    );
    assert!(
        module_detection_at < references_at,
        "implied options must be inside compilerOptions, before references: {text}",
    );

    // No absolute fallback for anything inside the project root.
    assert!(
        !text.contains(project.path.to_str().expect("UTF-8 scratch root")),
        "{text}"
    );

    // The trailing byte is exactly one newline.
    assert!(text.ends_with("}\n"), "{text}");

    // No emit happened on this route.
    assert!(!project.path.join("app/dist").exists());
    assert!(!project.path.join("shared/out").exists());
}

#[test]
fn show_config_build_dispatch_rejects_at_parse_time() {
    let project = ScratchDirectory::new();
    project.write("src/main.ts", "export const answer = 42;\n");
    project.write(
        "tsconfig.json",
        r#"{"files":["src/main.ts"],"compilerOptions":{"outDir":"dist"}}"#,
    );

    assert_parse_failure(
        &project
            .command()
            .args(["--build", "tsconfig.json", "--showConfig"])
            .current_dir(&project.path)
            .output()
            .expect("build showConfig rejection starts"),
        6387,
        "Compiler option 'showConfig' may not be used with '--build'.",
    );
}

#[test]
fn show_config_project_malformed_config_stays_fail_closed() {
    let project = ScratchDirectory::new();
    project.write("src/main.ts", "export const answer = 42;\n");
    project.write(
        "broken/tsconfig.json",
        r#"{"files":["../src/main.ts"],"compilerOptions":{"outDir":"dist""#,
    );

    let output = project
        .command()
        .args(["--showConfig", "-p", "broken"])
        .current_dir(&project.path)
        .output()
        .expect("malformed config probe starts");

    assert_eq!(output.status.code(), Some(1), "{}", stdout(&output));
    assert!(stderr(&output).is_empty());
    let text = stdout(&output);
    assert!(text.starts_with("error TS"), "{text}");
    assert!(!text.contains("compilerOptions"), "{text}");
}

#[test]
fn direct_mode_preserves_its_option_surface() {
    let project = ScratchDirectory::new();
    project.write("hello.ts", include_str!("fixtures/hello.ts"));

    let consumed = project
        .command()
        .args([
            "--ignoreConfig",
            "hello.ts",
            "--strict",
            "--pretty",
            "false",
        ])
        .current_dir(&project.path)
        .output()
        .expect("direct compile starts");
    assert_success(&consumed, "direct compile with consumed options");

    let rejected = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--diagnostics"])
        .current_dir(&project.path)
        .output()
        .expect("direct rejection starts");
    assert_not_implemented(&rejected, "diagnostics");

    let unset_watch = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--watch", "null"])
        .current_dir(&project.path)
        .output()
        .expect("direct null watch starts");
    assert_not_implemented(&unset_watch, "watch");
}

#[test]
fn tsc_direct_ignores_malformed_config_for_checking_and_native_emission() {
    let project = ScratchDirectory::new();
    project.write("hello.ts", include_str!("fixtures/hello.ts"));
    project.write("tsconfig.json", "{ invalid configuration");

    let checked = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--noEmit"])
        .current_dir(&project.path)
        .output()
        .expect("direct check starts");
    assert_success(&checked, "direct check ignores malformed configuration");

    let compiled = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--outDir", "out"])
        .current_dir(&project.path)
        .output()
        .expect("direct native compile starts");
    assert_success(
        &compiled,
        "direct native compile ignores malformed configuration",
    );
    let executable = project
        .path
        .join("out")
        .join(format!("hello{}", std::env::consts::EXE_SUFFIX));
    let output = Command::new(executable)
        .output()
        .expect("native executable starts");
    assert_success(&output, "direct native output executes");
    assert_eq!(output.stdout, b"hello from bamts\n");
    assert!(!project.path.join("hello.js").exists());
}

#[test]
fn tsc_direct_no_emit_applies_explicit_strict_null_checks() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "declare const value: string | null;\nconst text: string = value;\n",
    );

    for (strict, status) in [("false", 0), ("true", 1)] {
        let output = project
            .command()
            .args([
                "--ignoreConfig",
                "main.ts",
                "--noEmit",
                "--strictNullChecks",
                strict,
            ])
            .current_dir(&project.path)
            .output()
            .expect("direct strict-null check starts");
        assert_eq!(output.status.code(), Some(status), "{}", stdout(&output));
        assert_eq!(stdout(&output).contains(": error "), status != 0);
        assert!(!project.path.join("main.js").exists());
    }
}

#[test]
fn tsc_direct_native_output_can_stay_outside_the_source_root() {
    let project = ScratchDirectory::new();
    project.write("source/bamts.toml", "");
    project.write("source/hello.ts", include_str!("fixtures/hello.ts"));
    fs::create_dir(project.path.join("caller")).expect("caller directory is created");

    let output = project
        .command()
        .args(["--ignoreConfig", "--outDir", "../out"])
        .arg(project.path.join("source/hello.ts"))
        .current_dir(project.path.join("caller"))
        .output()
        .expect("direct native compile starts outside the source root");

    assert_success(
        &output,
        "native output keeps command-relative path semantics",
    );
    assert!(
        project
            .path
            .join("out")
            .join(format!("hello{}", std::env::consts::EXE_SUFFIX))
            .is_file()
    );
}

#[test]
fn tsc_native_root_dir_does_not_change_the_source_boundary() {
    let project = ScratchDirectory::new();
    project.write("src/bamts.toml", "");
    project.write("src/main.ts", include_str!("fixtures/hello.ts"));

    let checked = project
        .command()
        .args([
            "--ignoreConfig",
            "src/main.ts",
            "--rootDir",
            ".",
            "--noEmit",
        ])
        .current_dir(&project.path)
        .output()
        .expect("nested native check starts");
    assert_success(&checked, "rootDir may include the discovered source root");

    let compiled = project
        .command()
        .args([
            "--ignoreConfig",
            "src/main.ts",
            "--rootDir",
            ".",
            "--outDir",
            "out",
        ])
        .current_dir(&project.path)
        .output()
        .expect("nested native compilation starts");
    assert_success(&compiled, "native emission ignores artifact layout rootDir");
    let executable = project
        .path
        .join("out")
        .join(format!("main{}", std::env::consts::EXE_SUFFIX));
    let executed = Command::new(executable)
        .output()
        .expect("nested native executable starts");
    assert_success(&executed, "nested native executable runs");
    assert_eq!(executed.stdout, b"hello from bamts\n");

    project.write("outside.ts", "export const value = 42;\n");
    project.write(
        "src/main.ts",
        "import { value } from '../outside';\nprocess.stdout.write(String(value) + '\\n');\n",
    );
    let escaped = project
        .command()
        .args([
            "--ignoreConfig",
            "src/main.ts",
            "--rootDir",
            ".",
            "--noEmit",
        ])
        .current_dir(&project.path)
        .output()
        .expect("confined native check starts");
    assert!(
        !escaped.status.success(),
        "rootDir must not widen source access"
    );
}

const REMOVED_BASE_URL_DIAGNOSTIC: &str = concat!(
    "error TS5102: Option 'baseUrl' has been removed. ",
    "Please remove it from your configuration.\n",
);

#[test]
fn tsc_removed_base_url_precedes_semantic_and_resolution_errors() {
    for source in [
        "export const value = 1;\n",
        "const wrong: number = 'text';\n",
        "import { value } from 'missing-package';\nexport const result = value;\n",
    ] {
        let project = ScratchDirectory::new();
        project.write("main.ts", source);
        project.write("extra.ts", "export const other = 2;\n");

        for roots in [&["main.ts"][..], &["main.ts", "extra.ts"][..]] {
            for base_url in ["./deps", "../outside"] {
                let output = project
                    .command()
                    .args(["--ignoreConfig", "--noEmit", "--baseUrl", base_url])
                    .args(roots)
                    .current_dir(&project.path)
                    .output()
                    .expect("removed baseUrl check starts");

                assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
                assert_eq!(stdout(&output), REMOVED_BASE_URL_DIAGNOSTIC);
                assert!(stderr(&output).is_empty(), "{}", stderr(&output));
                assert!(!project.path.join("main.js").exists());
            }
        }
    }
}

#[test]
fn tsc_source_syntax_errors_precede_removed_base_url() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "import { value } from 'missing-package';\nconst broken = ;\nconst wrong: number = 'text';\n",
    );
    project.write("extra.ts", "export const other = 2;\n");

    for roots in [&["main.ts"][..], &["main.ts", "extra.ts"][..]] {
        let output = project
            .command()
            .args(["--ignoreConfig", "--noEmit", "--baseUrl", "./deps"])
            .args(roots)
            .current_dir(&project.path)
            .output()
            .expect("syntax-first direct check starts");

        assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
        let text = stdout(&output);
        assert!(
            text.contains("error TS1109: Expression expected."),
            "{text}"
        );
        assert_eq!(text.matches(": error ").count(), 1, "{text}");
        assert!(!text.contains("TS5102"), "{text}");
        assert!(stderr(&output).is_empty(), "{}", stderr(&output));
    }
}

#[test]
fn tsc_removed_base_url_preserves_native_emission_policy() {
    for (flags, status, emits) in [
        (&[][..], 2, true),
        (&["--noEmit"][..], 1, false),
        (&["--noEmitOnError"][..], 1, false),
    ] {
        let project = ScratchDirectory::new();
        project.write("hello.ts", include_str!("fixtures/hello.ts"));
        let output = project
            .command()
            .args(["--ignoreConfig", "hello.ts", "--baseUrl", "./deps"])
            .args(flags)
            .current_dir(&project.path)
            .output()
            .expect("removed baseUrl native compilation starts");

        assert_eq!(output.status.code(), Some(status), "{}", stderr(&output));
        assert_eq!(stdout(&output), REMOVED_BASE_URL_DIAGNOSTIC);
        assert!(stderr(&output).is_empty(), "{}", stderr(&output));
        let executable = project
            .path
            .join(format!("hello{}", std::env::consts::EXE_SUFFIX));
        assert_eq!(executable.is_file(), emits);
        assert!(!project.path.join("hello.js").exists());
        if emits {
            let executed = Command::new(executable)
                .output()
                .expect("native executable starts");
            assert_success(
                &executed,
                "native output executes despite the option diagnostic",
            );
            assert_eq!(executed.stdout, b"hello from bamts\n");
        }
    }
}

#[test]
fn tsc_removed_option_cannot_emit_native_code_with_unresolved_static_imports() {
    for source in [
        "import './missing';\nprocess.stdout.write('must not execute\\n');\n",
        "import { value } from './missing';\nprocess.stdout.write(String(value) + '\\n');\n",
        "import './dependency';\nprocess.stdout.write('must not execute\\n');\n",
    ] {
        let project = ScratchDirectory::new();
        project.write("main.ts", source);
        project.write("dependency.ts", "import './missing';\n");
        let executable = project
            .path
            .join(format!("main{}", std::env::consts::EXE_SUFFIX));

        for flag in ["--noEmit", "--noEmitOnError"] {
            let checked = project
                .command()
                .args(["--ignoreConfig", "main.ts", "--baseUrl", "./deps", flag])
                .current_dir(&project.path)
                .output()
                .expect("removed-option check starts");
            assert_eq!(checked.status.code(), Some(1), "{}", stderr(&checked));
            assert_eq!(stdout(&checked), REMOVED_BASE_URL_DIAGNOSTIC);
            assert!(stderr(&checked).is_empty(), "{}", stderr(&checked));
            assert!(!executable.exists());
        }

        let compiled = project
            .command()
            .args(["--ignoreConfig", "main.ts", "--baseUrl", "./deps"])
            .current_dir(&project.path)
            .output()
            .expect("native compilation with an unresolved dependency starts");
        assert_eq!(compiled.status.code(), Some(1), "{}", stderr(&compiled));
        assert!(
            stderr(&compiled).contains("unresolved static dependency \"./missing\""),
            "{}",
            stderr(&compiled)
        );
        assert!(!executable.exists(), "invalid native output was published");
        let launch = Command::new(&executable)
            .output()
            .expect_err("an unresolved static dependency must leave no executable to run");
        assert_eq!(launch.kind(), std::io::ErrorKind::NotFound);
        assert!(!project.path.join("main.js").exists());
    }
}

#[test]
fn tsc_native_emission_keeps_erased_and_lazy_unresolved_imports() {
    for source in [
        "import type { Missing } from './missing';\nprocess.stdout.write('ok\\n');\n",
        "const load = () => import('./missing');\nprocess.stdout.write('ok\\n');\n",
    ] {
        let project = ScratchDirectory::new();
        project.write("main.ts", source);
        let compiled = project
            .command()
            .args(["--ignoreConfig", "main.ts", "--baseUrl", "./deps"])
            .current_dir(&project.path)
            .output()
            .expect("native compilation with an erased or lazy import starts");
        assert_eq!(compiled.status.code(), Some(2), "{}", stderr(&compiled));
        assert_eq!(stdout(&compiled), REMOVED_BASE_URL_DIAGNOSTIC);
        let executable = project
            .path
            .join(format!("main{}", std::env::consts::EXE_SUFFIX));
        let executed = Command::new(executable)
            .output()
            .expect("native executable starts");
        assert_success(&executed, "erased and lazy imports do not block execution");
        assert_eq!(executed.stdout, b"ok\n");
    }
}

#[test]
fn tsc_native_emission_quarantines_unresolved_static_imports_in_lazy_modules() {
    for (source, expected) in [
        (
            "const load = () => import('./lazy.js');\nprocess.stdout.write('ok\\n');\n",
            "ok\n",
        ),
        (
            "import('./lazy.js').then(\n\
                 () => process.stdout.write('unexpected fulfillment\\n'),\n\
                 () => process.stdout.write('rejected\\n'),\n\
             );\n",
            "rejected\n",
        ),
    ] {
        let project = ScratchDirectory::new();
        project.write("main.ts", source);
        project.write(
            "lazy.ts",
            "import './missing.js';\nprocess.stdout.write('lazy body must not execute\\n');\n",
        );
        let compiled = project
            .command()
            .args(["--ignoreConfig", "main.ts", "--baseUrl", "./deps"])
            .current_dir(&project.path)
            .output()
            .expect("native compilation with an invalid lazy module starts");
        assert_eq!(compiled.status.code(), Some(2), "{}", stderr(&compiled));
        assert_eq!(stdout(&compiled), REMOVED_BASE_URL_DIAGNOSTIC);
        assert!(stderr(&compiled).is_empty(), "{}", stderr(&compiled));
        let executable = project
            .path
            .join(format!("main{}", std::env::consts::EXE_SUFFIX));
        let executed = Command::new(executable)
            .output()
            .expect("native executable with a quarantined lazy module starts");
        assert_success(&executed, "invalid lazy modules reject only when imported");
        assert_eq!(executed.stdout, expected.as_bytes());
        assert!(executed.stderr.is_empty(), "{}", stderr(&executed));
    }
}

#[test]
fn tsc_artifact_emission_preserves_unresolved_static_imports() {
    let project = ScratchDirectory::new();
    project.write(
        "main.ts",
        "import './missing';\nprocess.stdout.write('ok\\n');\n",
    );
    let compiled = project
        .command()
        .args([
            "--ignoreConfig",
            "main.ts",
            "--baseUrl",
            "./deps",
            "--declaration",
        ])
        .current_dir(&project.path)
        .output()
        .expect("JavaScript artifact compilation starts");
    assert_eq!(compiled.status.code(), Some(2), "{}", stderr(&compiled));
    assert_eq!(stdout(&compiled), REMOVED_BASE_URL_DIAGNOSTIC);
    let javascript =
        fs::read_to_string(project.path.join("main.js")).expect("JavaScript output is preserved");
    assert!(javascript.contains("import "), "{javascript}");
    assert!(javascript.contains("./missing"), "{javascript}");
    assert!(
        !project
            .path
            .join(format!("main{}", std::env::consts::EXE_SUFFIX))
            .exists()
    );
}

#[test]
fn tsc_removed_base_url_preserves_artifact_emission_policy() {
    for (flags, status, emits) in [
        (&[][..], 2, true),
        (&["--noEmit"][..], 1, false),
        (&["--noEmitOnError"][..], 1, false),
    ] {
        let project = ScratchDirectory::new();
        project.write("main.ts", "export const value = 1;\n");
        project.write("extra.ts", "export const other = 2;\n");
        let output = project
            .command()
            .args([
                "--ignoreConfig",
                "main.ts",
                "extra.ts",
                "--baseUrl",
                "./deps",
                "--declaration",
            ])
            .args(flags)
            .current_dir(&project.path)
            .output()
            .expect("removed baseUrl artifact compilation starts");

        assert_eq!(output.status.code(), Some(status), "{}", stderr(&output));
        assert_eq!(stdout(&output), REMOVED_BASE_URL_DIAGNOSTIC);
        assert!(stderr(&output).is_empty(), "{}", stderr(&output));
        for file in ["main.js", "extra.js", "main.d.ts", "extra.d.ts"] {
            assert_eq!(project.path.join(file).is_file(), emits, "{file}");
        }
    }
}

#[test]
fn tsc_removed_base_url_allows_direct_show_config_and_null() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "export const value = 1;\n");
    project.write("tsconfig.json", "{ invalid configuration");
    let shown = project
        .command()
        .args([
            "--ignoreConfig",
            "main.ts",
            "--baseUrl",
            "./deps",
            "--showConfig",
        ])
        .current_dir(&project.path)
        .output()
        .expect("direct showConfig starts");
    assert_success(&shown, "showConfig bypasses removed-option validation");
    let config: serde_json::Value = serde_json::from_slice(&shown.stdout).expect("config is JSON");
    assert_eq!(config["compilerOptions"]["baseUrl"], "./deps");

    for (source, status) in [
        ("export const value = 1;\n", 0),
        ("const wrong: number = 'text';\n", 1),
    ] {
        project.write("main.ts", source);
        let output = project
            .command()
            .args(["--ignoreConfig", "main.ts", "--baseUrl", "null", "--noEmit"])
            .current_dir(&project.path)
            .output()
            .expect("direct null override starts");
        assert_eq!(output.status.code(), Some(status), "{}", stderr(&output));
        assert_eq!(stdout(&output).contains(": error "), status != 0);
        assert!(!stdout(&output).contains("TS5102"), "{}", stdout(&output));
    }
}

#[test]
fn tsc_project_removed_base_url_is_positioned_with_utf16_and_precedes_semantics() {
    let project = ScratchDirectory::new();
    project.write(
        "tsconfig.json",
        "{\"label\":\"\u{1f600}\",\"compilerOptions\":{\"baseUrl\":\"deps\"},\"files\":[\"main.ts\"]}",
    );
    for source in [
        "export const value = 1;\n",
        "const wrong: number = 'text';\n",
        "import { value } from 'missing-package';\nexport const result = value;\n",
    ] {
        project.write("main.ts", source);
        let output = project
            .command()
            .args(["-p", "tsconfig.json", "--noEmit"])
            .current_dir(&project.path)
            .output()
            .expect("removed baseUrl project check starts");
        assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
        let text = stdout(&output);
        assert!(
            text.contains("tsconfig.json(1,34): error TS5102:"),
            "{text}"
        );
        assert_eq!(text.matches(": error ").count(), 1, "{text}");
        assert!(
            text.ends_with("  Use '\"paths\": {\"*\": [\"./deps/*\"]}' instead.\n"),
            "{text}"
        );
    }

    project.write("main.ts", "const broken = ;\n");
    let syntax = project
        .command()
        .args(["-p", "tsconfig.json", "--noEmit"])
        .current_dir(&project.path)
        .output()
        .expect("syntax-first project check starts");
    assert_eq!(syntax.status.code(), Some(1));
    assert!(stdout(&syntax).contains("TS1109"), "{}", stdout(&syntax));
    assert!(!stdout(&syntax).contains("TS5102"), "{}", stdout(&syntax));
}

#[test]
fn tsc_project_base_url_null_clears_inherited_and_command_line_values() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "export const value = 1;\n");
    project.write("base.json", r#"{"compilerOptions":{"baseUrl":"deps"}}"#);
    project.write(
        "tsconfig.json",
        r#"{"extends":"./base.json","files":["main.ts"]}"#,
    );

    let shown = project
        .command()
        .args(["-p", "tsconfig.json", "--showConfig"])
        .current_dir(&project.path)
        .output()
        .expect("project showConfig starts");
    assert_success(&shown, "project showConfig preserves removed options");
    let config: serde_json::Value = serde_json::from_slice(&shown.stdout).expect("config is JSON");
    assert_eq!(config["compilerOptions"]["baseUrl"], "./deps");

    for flag in ["--noEmit", "--showConfig"] {
        let output = project
            .command()
            .args(["-p", "tsconfig.json", "--baseUrl", "null", flag])
            .current_dir(&project.path)
            .output()
            .expect("project null override starts");
        assert_success(&output, "argv null clears inherited baseUrl");
        if flag == "--showConfig" {
            let config: serde_json::Value =
                serde_json::from_slice(&output.stdout).expect("config is JSON");
            assert!(config["compilerOptions"].get("baseUrl").is_none());
        }
    }

    project.write(
        "tsconfig.json",
        r#"{"extends":"./base.json","compilerOptions":{"baseUrl":null},"files":["main.ts"]}"#,
    );
    let output = project
        .command()
        .args(["-p", "tsconfig.json", "--noEmit"])
        .current_dir(&project.path)
        .output()
        .expect("config null override starts");
    assert_success(&output, "config null clears inherited baseUrl");
}

#[test]
fn tsc_base_url_null_preserves_the_paths_declaration_origin() {
    for (config, clear, expected_file, expected_value) in [
        (
            r#"{"compilerOptions":{"baseUrl":"vendor","paths":{"@util":["./util.ts"]}},"files":["main.ts"]}"#,
            true,
            "util.ts",
            "root",
        ),
        (
            r#"{"extends":"./configs/base.json","files":["main.ts"]}"#,
            true,
            "configs/util.ts",
            "base",
        ),
        (
            r#"{"extends":"./configs/base.json","compilerOptions":{"paths":{"@util":["./util.ts"]}},"files":["main.ts"]}"#,
            true,
            "util.ts",
            "root",
        ),
        (
            r#"{"extends":"./configs/base.json","compilerOptions":{"baseUrl":null},"files":["main.ts"]}"#,
            false,
            "configs/util.ts",
            "base",
        ),
        (
            r#"{"extends":"./configs/middle.json","files":["main.ts"]}"#,
            true,
            "configs/util.ts",
            "base",
        ),
        (
            r#"{"compilerOptions":{"baseUrl":"../outside","paths":{"@util":["./util.ts"]}},"files":["main.ts"]}"#,
            true,
            "util.ts",
            "root",
        ),
    ] {
        let project = ScratchDirectory::new();
        project.write("tsconfig.json", config);
        project.write(
            "configs/base.json",
            r#"{"compilerOptions":{"baseUrl":"vendor","paths":{"@util":["./util.ts"]}}}"#,
        );
        project.write(
            "configs/middle.json",
            r#"{"extends":"./base.json","compilerOptions":{"baseUrl":"elsewhere"}}"#,
        );
        project.write("util.ts", "export const selected: 'root' = 'root';\n");
        project.write(
            "configs/util.ts",
            "export const selected: 'base' = 'base';\n",
        );
        for file in [
            "vendor/util.ts",
            "configs/vendor/util.ts",
            "configs/elsewhere/util.ts",
        ] {
            project.write(file, "export const selected: 'stale' = 'stale';\n");
        }
        project.write(
            "main.ts",
            &format!("import {{ selected }} from '@util';\nexport const result: '{expected_value}' = selected;\n"),
        );
        let overrides = if clear {
            &["--baseUrl", "null"][..]
        } else {
            &[][..]
        };
        let checked = project
            .command()
            .args(["-p", "tsconfig.json", "--noEmit", "--listFiles"])
            .args(overrides)
            .current_dir(&project.path)
            .output()
            .expect("path mapping check starts");
        assert_success(
            &checked,
            "cleared baseUrl preserves paths declaration origin",
        );
        let expected = project
            .path
            .join(expected_file)
            .to_string_lossy()
            .replace('\\', "/");
        assert!(
            stdout(&checked).lines().any(|line| line == expected),
            "{}",
            stdout(&checked)
        );
        assert!(
            !stdout(&checked).contains("/vendor/"),
            "{}",
            stdout(&checked)
        );

        let shown = project
            .command()
            .args(["-p", "tsconfig.json", "--showConfig"])
            .args(overrides)
            .current_dir(&project.path)
            .output()
            .expect("path mapping showConfig starts");
        assert_success(&shown, "showConfig retains the paths substitution spelling");
        let shown: serde_json::Value =
            serde_json::from_slice(&shown.stdout).expect("config is JSON");
        assert_eq!(shown["compilerOptions"]["paths"]["@util"][0], "./util.ts");
        assert!(shown["compilerOptions"].get("baseUrl").is_none());
    }
}

#[test]
fn tsc_removed_base_url_never_rebases_path_mappings() {
    for (config, overrides, expected_file) in [
        (
            r#"{"compilerOptions":{"baseUrl":"vendor","paths":{"@util":["./util.ts"]}},"files":["main.ts"]}"#,
            &[][..],
            "util.ts",
        ),
        (
            r#"{"compilerOptions":{"baseUrl":"../outside","paths":{"@util":["./util.ts"]}},"files":["main.ts"]}"#,
            &[][..],
            "util.ts",
        ),
        (
            r#"{"extends":"./configs/base.json","files":["main.ts"]}"#,
            &["--baseUrl", "./new"][..],
            "configs/util.ts",
        ),
    ] {
        let project = ScratchDirectory::new();
        project.write("tsconfig.json", config);
        project.write(
            "configs/base.json",
            r#"{"compilerOptions":{"baseUrl":"vendor","paths":{"@util":["./util.ts"]}}}"#,
        );
        project.write(
            "main.ts",
            "import { value } from '@util';\nexport { value };\n",
        );
        for file in [
            "util.ts",
            "configs/util.ts",
            "vendor/util.ts",
            "configs/vendor/util.ts",
            "new/util.ts",
        ] {
            project.write(file, "export const value = 42;\n");
        }
        let output = project
            .command()
            .args(["-p", "tsconfig.json", "--noEmit", "--listFiles"])
            .args(overrides)
            .current_dir(&project.path)
            .output()
            .expect("removed baseUrl path mapping check starts");
        assert_eq!(output.status.code(), Some(1), "{}", stderr(&output));
        assert!(
            stdout(&output).contains("error TS5102"),
            "{}",
            stdout(&output)
        );
        let expected = project
            .path
            .join(expected_file)
            .to_string_lossy()
            .replace('\\', "/");
        assert!(
            stdout(&output).lines().any(|line| line == expected),
            "{}",
            stdout(&output)
        );
        assert!(stderr(&output).is_empty(), "{}", stderr(&output));
    }
}

#[test]
fn native_run_resolves_paths_from_the_config_directory() {
    let project = ScratchDirectory::new();
    project.write(
        "tsconfig.json",
        r#"{"compilerOptions":{"baseUrl":"../outside","paths":{"@util":["./util.ts"]}}}"#,
    );
    project.write("util.ts", "export const value: number = 42;\n");
    project.write(
        "main.ts",
        "import { value } from '@util';\nprocess.stdout.write(String(value) + '\\n');\n",
    );
    let output = project
        .command()
        .args(["--run", "--jit", "main.ts"])
        .current_dir(&project.path)
        .output()
        .expect("native config execution starts");
    assert_success(&output, "shared config parsing ignores baseUrl for paths");
    assert_eq!(output.stdout, b"42\n");
}

#[test]
fn tsc_direct_emits_declaration_for_single_root() {
    let project = ScratchDirectory::new();
    project.write("hello.ts", "export const value: number = 1;\n");

    let output = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--declaration"])
        .current_dir(&project.path)
        .output()
        .expect("direct declaration compile starts");

    assert_success(&output, "direct declaration compile");
    assert!(stderr(&output).is_empty(), "{}", stderr(&output));
    assert!(!stdout(&output).contains("error TS"), "{}", stdout(&output));
    let javascript =
        fs::read_to_string(project.path.join("hello.js")).expect("javascript output is written");
    assert_eq!(javascript, "export const value = 1;\n");
    let declaration =
        fs::read_to_string(project.path.join("hello.d.ts")).expect("declaration output is written");
    assert_eq!(declaration, "export declare const value: number;\n");
}

#[test]
fn tsc_direct_emits_source_map_trailer() {
    let project = ScratchDirectory::new();
    project.write("hello.ts", "export const value: number = 1;\n");

    let output = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--sourceMap"])
        .current_dir(&project.path)
        .output()
        .expect("direct source map compile starts");

    assert_success(&output, "direct source map compile");
    let javascript =
        fs::read_to_string(project.path.join("hello.js")).expect("javascript output is written");
    assert!(
        javascript.ends_with("//# sourceMappingURL=hello.js.map"),
        "{javascript}"
    );
    let map_text =
        fs::read_to_string(project.path.join("hello.js.map")).expect("map output is written");
    let map: serde_json::Value = serde_json::from_str(&map_text).expect("map is valid JSON");
    assert_eq!(map["version"], 3);
    assert_eq!(map["file"], "hello.js");
    assert_eq!(map["sources"], serde_json::json!(["hello.ts"]));
    assert_eq!(map["names"], serde_json::json!([]));
}

#[test]
fn tsc_direct_emits_combined_artifacts_without_declaration_map() {
    let project = ScratchDirectory::new();
    project.write("hello.ts", "export const value: number = 1;\n");

    let output = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--declaration", "--sourceMap"])
        .current_dir(&project.path)
        .output()
        .expect("direct combined compile starts");

    assert_success(&output, "direct combined compile");
    assert!(project.path.join("hello.js").is_file());
    assert!(project.path.join("hello.d.ts").is_file());
    assert!(project.path.join("hello.js.map").is_file());
    assert!(
        !project.path.join("hello.d.ts.map").exists(),
        "declarationMap stays off unless requested"
    );
    let declaration =
        fs::read_to_string(project.path.join("hello.d.ts")).expect("declaration output is written");
    assert!(!declaration.contains("sourceMappingURL"), "{declaration}");
}

#[test]
fn tsc_direct_compiles_multi_root_program() {
    let project = ScratchDirectory::new();
    project.write("a.ts", "export const value = 1;\n");
    project.write(
        "b.ts",
        "import { value } from \"./a\";\nexport const doubled = value * 2;\n",
    );

    let output = project
        .command()
        .args(["--ignoreConfig", "a.ts", "b.ts"])
        .current_dir(&project.path)
        .output()
        .expect("direct multi-root compile starts");

    assert_success(&output, "direct multi-root compile");
    assert!(!stdout(&output).contains("error TS"), "{}", stdout(&output));
    assert!(project.path.join("a.js").is_file());
    assert!(project.path.join("b.js").is_file());
    let imported = fs::read_to_string(project.path.join("b.js")).expect("b.js is written");
    assert!(imported.contains("import { value }"), "{imported}");
    assert!(imported.contains("doubled"), "{imported}");
}

#[test]
fn tsc_direct_multi_root_reports_errors_and_still_emits() {
    let project = ScratchDirectory::new();
    project.write("a.ts", "export const value = 1;\n");
    project.write("bad.ts", "export const broken: string = 1;\n");

    let output = project
        .command()
        .args(["--ignoreConfig", "a.ts", "bad.ts"])
        .current_dir(&project.path)
        .output()
        .expect("direct multi-root error compile starts");

    assert_eq!(
        output.status.code(),
        Some(2),
        "exit: {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status.code(),
        stdout(&output),
        stderr(&output)
    );
    assert!(stdout(&output).contains("bad.ts"), "{}", stdout(&output));
    assert!(
        project.path.join("a.js").is_file(),
        "present roots still emit by default"
    );
    assert!(project.path.join("bad.js").is_file());
}

#[test]
fn tsc_direct_reports_missing_root_like_typescript() {
    let project = ScratchDirectory::new();
    project.write("a.ts", "export const value = 1;\n");

    let output = project
        .command()
        .args(["--ignoreConfig", "a.ts", "missing.ts", "--declaration"])
        .current_dir(&project.path)
        .output()
        .expect("direct missing-root compile starts");

    assert_eq!(output.status.code(), Some(2));
    let out = stdout(&output);
    assert!(
        out.contains("error TS6053: File 'missing.ts' not found."),
        "{out}"
    );
    assert!(out.contains("Root file specified for compilation"), "{out}");
    assert!(project.path.join("a.js").is_file());
    assert!(project.path.join("a.d.ts").is_file());
}

#[test]
fn tsc_direct_places_artifacts_under_out_dir() {
    let project = ScratchDirectory::new();
    project.write("hello.ts", "export const value: number = 1;\n");

    let output = project
        .command()
        .args([
            "--ignoreConfig",
            "hello.ts",
            "--declaration",
            "--sourceMap",
            "--outDir",
            "out",
        ])
        .current_dir(&project.path)
        .output()
        .expect("direct outDir compile starts");

    assert_success(&output, "direct outDir compile");
    let javascript = fs::read_to_string(project.path.join("out/hello.js"))
        .expect("outDir javascript output is written");
    assert!(javascript.ends_with("//# sourceMappingURL=hello.js.map"));
    assert!(project.path.join("out/hello.d.ts").is_file());
    let map_text = fs::read_to_string(project.path.join("out/hello.js.map"))
        .expect("outDir map output is written");
    let map: serde_json::Value = serde_json::from_str(&map_text).expect("map is valid JSON");
    assert_eq!(map["sources"], serde_json::json!(["../hello.ts"]));
}

#[test]
fn tsc_direct_ignores_config_document_for_artifacts() {
    let project = ScratchDirectory::new();
    project.write("hello.ts", "export const value = 1;\n");
    project.write(
        "tsconfig.json",
        r#"{"compilerOptions":{"declaration":true,"outDir":"config-out"}}"#,
    );

    let output = project
        .command()
        .args(["--ignoreConfig", "hello.ts", "--sourceMap"])
        .current_dir(&project.path)
        .output()
        .expect("direct ignoreConfig compile starts");

    assert_success(&output, "direct ignoreConfig compile");
    assert!(
        !project.path.join("hello.d.ts").exists(),
        "the ignored config must not enable declarations"
    );
    assert!(
        !project.path.join("config-out").exists(),
        "the ignored config outDir must not be used"
    );
}

#[test]
fn tsc_direct_multi_root_no_emit_checks_without_writing() {
    let project = ScratchDirectory::new();
    project.write("a.ts", "export const value = 1;\n");
    project.write(
        "b.ts",
        "import { value } from \"./a\";\nexport const doubled = value * 2;\n",
    );

    let output = project
        .command()
        .args(["--ignoreConfig", "a.ts", "b.ts", "--noEmit"])
        .current_dir(&project.path)
        .output()
        .expect("direct multi-root noEmit compile starts");

    assert_success(&output, "direct multi-root noEmit compile");
    assert!(!stdout(&output).contains("error TS"), "{}", stdout(&output));
    assert!(!project.path.join("a.js").exists());
    assert!(!project.path.join("b.js").exists());
}

#[test]
fn mode_conflict_boundaries_fail_at_parse_time() {
    let project = ScratchDirectory::new();
    project.write("main.ts", "export const value = 1;\n");

    let run = |args: &[&str]| {
        project
            .command()
            .args(args)
            .current_dir(&project.path)
            .output()
            .expect("conflict command starts")
    };

    assert_parse_failure(
        &run(&["--dry", "main.ts"]),
        6388,
        "Compiler option 'dry' may only be used with '--build'.",
    );
    assert_parse_failure(
        &run(&["--build", "--target", "esnext"]),
        6387,
        "Compiler option 'target' may not be used with '--build'.",
    );
    assert_parse_failure(
        &run(&["-p", "tsconfig.json", "main.ts"]),
        5042,
        "Option 'project' cannot be mixed with source files on a command line.",
    );
    assert_parse_failure(
        &run(&["--build", "--clean", "--verbose"]),
        6370,
        "Options 'clean' and 'verbose' cannot be combined.",
    );
}

fn bamts_binary() -> &'static str {
    env!("CARGO_BIN_EXE_bamts")
}

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/hello.ts")
}

fn assert_success(output: &Output, command: &str) {
    assert!(
        output.status.success(),
        "{command} failed with {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

struct ExecutionOutput {
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    exit_code: i64,
}

fn assert_execution_success(output: &ExecutionOutput, command: &str) {
    assert_eq!(
        output.exit_code,
        0,
        "{command} failed with exit code {}\nstdout:\n{}\nstderr:\n{}",
        output.exit_code,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn wait_for_output(child: Child, command: &str) -> Output {
    wait_for_output_with_timeout(child, command, Duration::from_secs(120))
}

fn wait_for_output_with_timeout(mut child: Child, command: &str, timeout: Duration) -> Output {
    let deadline = Instant::now() + timeout;
    drop(child.stdin.take());
    thread::scope(|scope| {
        let stdout = child
            .stdout
            .take()
            .map(|pipe| scope.spawn(move || read_output(pipe)));
        let stderr = child
            .stderr
            .take()
            .map(|pipe| scope.spawn(move || read_output(pipe)));
        let (status, timed_out) = loop {
            match child.try_wait() {
                Ok(Some(status)) => break (status, false),
                Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(10)),
                Ok(None) => {
                    child.kill().expect("timed-out child is killed");
                    break (child.wait().expect("timed-out child is reaped"), true);
                }
                Err(error) => {
                    child.kill().expect("failed child wait is terminated");
                    child.wait().expect("failed child wait is reaped");
                    panic!("could not wait for {command}: {error}");
                }
            }
        };
        let output = Output {
            status,
            stdout: stdout.map_or_else(Vec::new, |reader| reader.join().expect("stdout reader")),
            stderr: stderr.map_or_else(Vec::new, |reader| reader.join().expect("stderr reader")),
        };
        assert!(
            !timed_out,
            "{command} exceeded {timeout:?}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        output
    })
}

fn read_output(mut pipe: impl Read) -> Vec<u8> {
    let mut bytes = Vec::new();
    pipe.read_to_end(&mut bytes)
        .expect("child pipe is readable");
    bytes
}

fn framed(payload: &[u8]) -> Vec<u8> {
    let mut frame = format!("Content-Length: {}\r\n\r\n", payload.len()).into_bytes();
    frame.extend_from_slice(payload);
    frame
}

fn decode_frames(bytes: &[u8]) -> Vec<serde_json::Value> {
    const MAX_FRAME_BYTES: usize = 32 * 1024 * 1024;
    let mut offset = 0;
    let mut responses = Vec::new();
    while offset < bytes.len() {
        let header_end = bytes[offset..]
            .windows(4)
            .position(|window| window == b"\r\n\r\n")
            .map(|position| offset + position)
            .expect("API response has a complete header");
        let header =
            std::str::from_utf8(&bytes[offset..header_end]).expect("API response header is UTF-8");
        let length = header
            .lines()
            .find_map(|line| {
                let (name, value) = line.split_once(':')?;
                name.eq_ignore_ascii_case("content-length")
                    .then(|| value.trim().parse::<usize>().expect("valid content length"))
            })
            .expect("API response declares content length");
        assert!(length <= MAX_FRAME_BYTES, "API response frame is bounded");
        let body_start = header_end + 4;
        let body_end = body_start
            .checked_add(length)
            .expect("frame length does not overflow");
        assert!(body_end <= bytes.len(), "API response body is complete");
        responses.push(
            serde_json::from_slice(&bytes[body_start..body_end])
                .expect("API response body is JSON"),
        );
        offset = body_end;
    }
    responses
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

struct ScratchDirectory {
    path: PathBuf,
}

impl ScratchDirectory {
    fn new() -> Self {
        let root = std::env::temp_dir();
        for _ in 0..128 {
            let index = NEXT_DIRECTORY.fetch_add(1, Ordering::Relaxed);
            let path = root.join(format!("bamts-cli-test-{}-{index}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self { path },
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("could not create `{}`: {error}", path.display()),
            }
        }
        panic!("could not allocate a unique CLI test directory");
    }

    fn write(&self, relative: &str, source: &str) {
        let path = self.path.join(relative);
        fs::create_dir_all(path.parent().expect("fixture path has a parent"))
            .expect("fixture directory is created");
        fs::write(path, source).expect("fixture source is written");
    }

    fn command(&self) -> Command {
        let mut command = Command::new(bamts_binary());
        command
            .env("BAMTS_CACHE_DIR", self.path.join("cache"))
            .env_remove("BAMTS_AOT_ENTRYPOINT");
        command
    }

    fn check(&self, entrypoint: &str) -> Output {
        self.check_from(".", entrypoint)
    }

    fn check_from(&self, directory: &str, entrypoint: &str) -> Output {
        self.command()
            .args(["--noEmit", "--pretty", "false", entrypoint])
            .current_dir(self.path.join(directory))
            .output()
            .expect("bamts type-check starts")
    }

    fn emit(&self, entrypoint: &str, output_directory: &str) -> (Output, PathBuf) {
        let output_directory = self.path.join(output_directory);
        let output = self
            .command()
            .args(["--pretty", "false", "--outDir"])
            .arg(&output_directory)
            .arg(entrypoint)
            .current_dir(&self.path)
            .output()
            .expect("bamts emit starts");
        let mut executable = Path::new(entrypoint)
            .file_stem()
            .expect("the entrypoint names a file")
            .to_os_string();
        executable.push(std::env::consts::EXE_SUFFIX);
        (output, output_directory.join(executable))
    }

    fn execute(&self, target: &str, entrypoint: &str, program_args: &[&str]) -> ExecutionOutput {
        let response = self.execute_response(target, entrypoint, program_args);
        assert!(
            response.get("error").is_none(),
            "compiler/execute returned an error: {response}"
        );
        let result = response["result"]
            .as_object()
            .expect("compiler/execute returns an object");
        ExecutionOutput {
            stdout: result["stdout"]
                .as_str()
                .expect("execution stdout is text")
                .as_bytes()
                .to_vec(),
            stderr: result["stderr"]
                .as_str()
                .expect("execution stderr is text")
                .as_bytes()
                .to_vec(),
            exit_code: result["exitCode"]
                .as_i64()
                .expect("execution exit code is an integer"),
        }
    }

    fn execute_response(
        &self,
        target: &str,
        entrypoint: &str,
        program_args: &[&str],
    ) -> serde_json::Value {
        let mut service_args = vec![
            "run".to_owned(),
            "--target".to_owned(),
            target.to_owned(),
            entrypoint.to_owned(),
        ];
        if !program_args.is_empty() {
            service_args.push("--".to_owned());
            service_args.extend(program_args.iter().map(|argument| (*argument).to_owned()));
        }
        let requests = [
            serde_json::json!({
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": { "root": self.path },
            }),
            serde_json::json!({
                "jsonrpc": "2.0",
                "id": 2,
                "method": "compiler/execute",
                "params": { "args": service_args },
            }),
        ];
        let mut input = Vec::new();
        for request in requests {
            let payload = serde_json::to_vec(&request).expect("API request serializes");
            input.extend(framed(&payload));
        }

        let mut child = self
            .command()
            .arg("--api")
            .current_dir(&self.path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("bamts API child starts");
        child
            .stdin
            .take()
            .expect("API child stdin is piped")
            .write_all(&input)
            .expect("API requests are written");
        let output = wait_for_output(child, "bamts --api");
        assert_success(&output, "bamts --api");
        let responses = decode_frames(&output.stdout);
        assert_eq!(responses.len(), 2, "initialize and execute both respond");
        assert!(
            responses[0].get("error").is_none(),
            "initialize returned an error: {}",
            responses[0]
        );
        responses.into_iter().nth(1).expect("execute response")
    }
}

impl Drop for ScratchDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}
