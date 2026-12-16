//! A serving compiler lane worker answers many requests from one process, and
//! gives each request the response and the failure of a one-request worker.

use std::{
    collections::BTreeSet,
    fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use bamts_verification::{
    evidence::{TerminalState, WorkingDirectoryPolicy},
    facets::DIAGNOSTIC_CODE_MAP_PATH,
    lane::{
        LANE_WORKER_DONE, LANE_WORKER_READY, LANE_WORKER_REQUEST, LANE_WORKER_SERVE, LaneBinding,
        LaneOutcome, LaneRequest, LaneResponse, ProcessExecutor, ServingExecutor, run_lane,
    },
    shard::{ExecutionMode, ObligationKey},
    suite::{DEFAULT_SNAPSHOT_REL, materialize_from_extracted},
};

const WORKER: &str = env!("CARGO_BIN_EXE_ts_lane_worker");
const CATALOG: &str = "typescript-7.0.2";
const RUN_ID: &str = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";
const OTHER_RUN_ID: &str = "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd";

fn scratch(label: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("time")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "bamts-lane-serving-{label}-{}-{nanos}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("scratch");
    dir
}

/// A request whose binding names no snapshot, which a worker answers without one.
fn unbound_request(request_id: u64) -> LaneRequest {
    LaneRequest::new(
        LaneBinding::unbound(RUN_ID).expect("binding"),
        request_id,
        ObligationKey::new(
            "typescript-7.0.2",
            format!("compiler/tests/cases/compiler/case{request_id}.ts"),
            "default",
            ExecutionMode::Aot,
            "x86_64-unknown-linux-gnu",
        )
        .expect("key"),
        BTreeSet::from(["diagnostics".to_owned()]),
        vec!["lane".to_owned()],
        WorkingDirectoryPolicy::RepositoryRoot,
        30_000,
    )
    .expect("request")
}

/// The name, the source and the lines of the `.types` baseline of each case. The
/// cases share the name `x`: a compile that keeps a declaration of the compile before
/// it sees a conflict, or the wrong type, and the last case declares no `x` at all.
const CASES: [(&str, &str, &str); 3] = [
    ("scalarPin", "var x: any;\n", ">x : any\n"),
    (
        "stringPin",
        "var x: string;\n",
        ">x : string\n>  : ^^^^^^\n",
    ),
    (
        "unresolvedPin",
        "var y = x;\n",
        ">y : any\n>  : ^^^\n>x : any\n>  : ^^^\n",
    ),
];

/// A compiler snapshot of [`CASES`] where a worker that runs in `dir` looks for one.
fn write_snapshot(dir: &Path) -> PathBuf {
    let extracted = dir.join("extracted");
    for (name, source, types) in CASES {
        let case = extracted.join(format!("tests/cases/compiler/{name}.ts"));
        fs::create_dir_all(case.parent().expect("case directory")).expect("case directory");
        fs::write(&case, source).expect("case");
        let baseline = extracted.join(format!("tests/baselines/reference/{name}.types"));
        fs::create_dir_all(baseline.parent().expect("baseline directory"))
            .expect("baseline directory");
        fs::write(
            &baseline,
            format!(
                "//// [tests/cases/compiler/{name}.ts] ////\n\n=== {name}.ts ===\n{source}{types}\n"
            ),
        )
        .expect("baseline");
    }
    fs::write(extracted.join("LICENSE"), b"Apache-2.0\n").expect("license");
    let root = dir.join(DEFAULT_SNAPSHOT_REL);
    fs::create_dir_all(&root).expect("snapshot root");
    materialize_from_extracted(&root, &extracted).expect("snapshot");
    let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    fs::copy(
        repository.join(DIAGNOSTIC_CODE_MAP_PATH),
        dir.join(DIAGNOSTIC_CODE_MAP_PATH),
    )
    .expect("diagnostic code map");
    root
}

fn bind_snapshot(root: &Path, run_id: &str) -> LaneBinding {
    let root = fs::canonicalize(root).expect("snapshot root");
    let read = |name: &str| fs::read(root.join(name)).expect("snapshot metadata");
    LaneBinding::unbound(run_id)
        .expect("binding")
        .with_snapshot(
            CATALOG,
            &root,
            &read("oracle/pin.json"),
            &read("index.json"),
            &read("ledger.json"),
        )
        .expect("snapshot binding")
}

fn bound_request(binding: &LaneBinding, request_id: u64) -> LaneRequest {
    case_request(binding, CASES[0].0, request_id)
}

fn case_request(binding: &LaneBinding, name: &str, request_id: u64) -> LaneRequest {
    LaneRequest::new(
        binding.clone(),
        request_id,
        ObligationKey::new(
            CATALOG,
            format!("compiler/tests/cases/compiler/{name}.ts"),
            "default#types",
            ExecutionMode::Aot,
            "x86_64-unknown-linux-gnu",
        )
        .expect("key"),
        BTreeSet::from(["types".to_owned()]),
        vec!["lane".to_owned()],
        WorkingDirectoryPolicy::RepositoryRoot,
        30_000,
    )
    .expect("request")
}

fn write_request(dir: &Path, request: &LaneRequest) -> PathBuf {
    let path = dir.join(format!("lane-{RUN_ID}-{}.json", request.request_id()));
    fs::write(&path, serde_json::to_vec(request).expect("encode")).expect("write request");
    path
}

fn response(request_path: &Path) -> LaneResponse {
    let body = fs::read(request_path.with_extension("response.json")).expect("response");
    serde_json::from_slice(&body).expect("decode response")
}

fn one_request_worker(dir: &Path, request_path: &Path) -> std::process::Output {
    Command::new(WORKER)
        .current_dir(dir)
        .env_remove(LANE_WORKER_SERVE)
        .env(LANE_WORKER_REQUEST, request_path)
        .output()
        .expect("one-request worker")
}

fn serving_worker(dir: &Path) -> std::process::Child {
    Command::new(WORKER)
        .current_dir(dir)
        .env_remove(LANE_WORKER_REQUEST)
        .env(LANE_WORKER_SERVE, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("serving worker")
}

/// The stack of the main thread, in the optional header of the image: after the
/// 4-byte signature and the 20-byte file header, at offset 72 in the PE32+ format.
#[cfg(target_env = "msvc")]
#[test]
fn a_lane_worker_has_the_main_thread_stack_of_unix() {
    let image = fs::read(WORKER).expect("worker image");
    let signature = u32::from_le_bytes(image[0x3c..0x40].try_into().expect("four bytes"));
    let reserve = usize::try_from(signature).expect("an offset") + 4 + 20 + 72;
    let bytes = image[reserve..reserve + 8].try_into().expect("eight bytes");
    assert_eq!(u64::from_le_bytes(bytes), 8 * 1024 * 1024);
}

#[test]
fn a_serving_worker_answers_each_request_like_a_one_request_worker() {
    let dir = scratch("answers");
    let single = write_request(&dir, &unbound_request(1));
    assert!(one_request_worker(&dir, &single).status.success());
    let expected = response(&single);

    let mut child = serving_worker(&dir);
    let mut stdin = child.stdin.take().expect("stdin");
    let mut lines = BufReader::new(child.stdout.take().expect("stdout"))
        .lines()
        .map(|line| line.expect("line"))
        .filter(|line| !line.is_empty());
    assert_eq!(lines.next().as_deref(), Some(LANE_WORKER_READY));
    for request_id in [2, 3] {
        let path = write_request(&dir, &unbound_request(request_id));
        writeln!(stdin, "{}", path.display()).expect("send request");
        stdin.flush().expect("flush request");
        assert_eq!(
            lines.next(),
            Some(format!("{LANE_WORKER_DONE} {request_id}"))
        );
        let answered = response(&path);
        assert_eq!(answered.request_id(), request_id);
        assert_eq!(answered.binding(), expected.binding());
        assert_eq!(answered.outcome(), expected.outcome());
    }
    drop(stdin);
    let status = child.wait().expect("worker exits");
    let _ = fs::remove_dir_all(&dir);
    assert!(status.success(), "{status}");
}

#[test]
fn a_serving_worker_keeps_the_snapshot_of_a_binding_until_the_binding_changes() {
    let dir = scratch("bound");
    let root = write_snapshot(&dir);
    let first = bind_snapshot(&root, RUN_ID);
    let second = bind_snapshot(&root, OTHER_RUN_ID);
    let single = write_request(&dir, &bound_request(&first, 1));
    assert!(one_request_worker(&dir, &single).status.success());
    let expected = response(&single);
    assert!(
        matches!(expected.outcome(), LaneOutcome::Completed { .. }),
        "{:?}",
        expected.outcome()
    );

    let mut child = serving_worker(&dir);
    let mut stdin = child.stdin.take().expect("stdin");
    let mut lines = BufReader::new(child.stdout.take().expect("stdout"))
        .lines()
        .map(|line| line.expect("line"))
        .filter(|line| !line.is_empty());
    assert_eq!(lines.next().as_deref(), Some(LANE_WORKER_READY));
    let mut ask = |binding: &LaneBinding, request_id: u64| {
        let path = write_request(&dir, &bound_request(binding, request_id));
        writeln!(stdin, "{}", path.display()).expect("send request");
        stdin.flush().expect("flush request");
        assert_eq!(
            lines.next(),
            Some(format!("{LANE_WORKER_DONE} {request_id}"))
        );
        response(&path)
    };

    assert_eq!(ask(&first, 2).outcome(), expected.outcome());
    // No binding matches the metadata on disk now, so a load fails. The next request
    // of the same binding can only be answered from the snapshot in memory.
    fs::write(root.join("index.json"), b"{}").expect("change the snapshot");
    assert_eq!(ask(&first, 3).outcome(), expected.outcome());
    // A new binding is authenticated again, and that lets go of the old snapshot.
    for (binding, request_id) in [(&second, 4), (&first, 5)] {
        let answered = ask(binding, request_id);
        assert_eq!(answered.binding(), binding);
        assert!(
            matches!(answered.outcome(), LaneOutcome::BlockingFail { .. }),
            "{:?}",
            answered.outcome()
        );
    }

    drop(stdin);
    let status = child.wait().expect("worker exits");
    let _ = fs::remove_dir_all(&dir);
    assert!(status.success(), "{status}");
}

fn observe_fourslash(facet: &str, cases: &[(&str, &str, &str, TerminalState)]) -> Vec<String> {
    let dir = scratch("fourslash");
    let inputs = dir.join("extracted/tests/cases/fourslash");
    fs::create_dir_all(&inputs).expect("inputs");
    for (file, source, operation, _) in cases {
        fs::write(
            inputs.join(format!("{file}.ts")),
            format!("//// {source}\n{operation}\n"),
        )
        .expect("write case");
    }
    let binding = bind_snapshot(&write_snapshot(&dir), RUN_ID);
    let requests = (1..)
        .zip(cases)
        .map(|(id, (name, ..))| {
            let key = ObligationKey::new(
                CATALOG,
                format!("fourslash/tests/cases/fourslash/{name}.ts"),
                format!("default#{facet}"),
                ExecutionMode::Aot,
                "x86_64-unknown-linux-gnu",
            )
            .expect("key");
            LaneRequest::new(
                binding.clone(),
                id,
                key,
                BTreeSet::from([facet.to_owned()]),
                vec!["lane".into()],
                WorkingDirectoryPolicy::RepositoryRoot,
                30_000,
            )
            .expect("request")
        })
        .collect::<Vec<_>>();
    let mut worker = ServingExecutor::new(WORKER, Vec::new(), &dir, dir.join("requests"));
    let rows = run_lane(&mut worker, &requests).expect("observe");
    drop(worker);
    fs::remove_dir_all(&dir).expect("remove workspace");
    assert_eq!(rows.len(), cases.len());
    let mut artifacts = Vec::new();
    for (row, (_, _, _, expected)) in rows.iter().zip(cases) {
        assert_eq!(row.state(), *expected, "{}: {}", row.key(), row.detail());
        assert_eq!(row.artifacts().contains_key(facet), expected.is_pass());
        if expected.is_pass() {
            artifacts.push(row.artifacts()[facet].clone());
        }
    }
    artifacts
}
#[test]
fn public_fourslash_results_depend_on_both_source_and_expected_errors() {
    use TerminalState::{BlockingFail, Pass};
    let valid = "const n: number = 42;";
    let invalid = "const n: number = \"bad\";";
    let none = "verify.noErrors();";
    let one = "verify.numberOfErrorsInCurrentFile(1);";
    let artifacts = observe_fourslash(
        "diagnostics",
        &[
            ("number", valid, none, Pass),
            ("wrongCount", valid, one, BlockingFail),
            ("wrongType", invalid, none, BlockingFail),
            ("oneError", invalid, one, Pass),
            (
                "laterError",
                valid,
                "verify.noErrors(); verify.numberOfErrorsInCurrentFile(1);",
                BlockingFail,
            ),
            ("inert", valid, "// verify.noErrors();", BlockingFail),
            (
                "foreignFacet",
                valid,
                "verify.quickInfoExists();",
                BlockingFail,
            ),
            (
                "nonLiteral",
                valid,
                "verify.numberOfErrorsInCurrentFile(unknown);",
                BlockingFail,
            ),
            (
                "changed",
                valid,
                "edit.insert('bad'); verify.noErrors();",
                BlockingFail,
            ),
        ],
    );
    assert_ne!(artifacts[0], artifacts[1]);
}
#[test]
fn public_fourslash_quick_info_depends_on_the_marked_position_and_expectation() {
    use TerminalState::{BlockingFail, Pass};
    let hit = "const s = \"\u{10400}\"; const x = 1; /*hit*/x;";
    let miss = "const s = \"\u{10400}\"; const x = 1; /*hit*/ x;";
    let positive = "goTo.marker('hit'); verify.quickInfoExists();";
    let negative = "goTo.marker('hit'); verify.not.quickInfoExists();";
    observe_fourslash(
        "types",
        &[
            ("hit", hit, positive, Pass),
            ("hitNegated", hit, negative, BlockingFail),
            ("miss", miss, positive, BlockingFail),
            ("missNegated", miss, negative, Pass),
            ("missingMarker", "const x = 1; x;", negative, BlockingFail),
            (
                "duplicateMarker",
                "const /*hit*/x = 1; /*hit*/x;",
                positive,
                BlockingFail,
            ),
            (
                "wrongDisplay",
                hit,
                "verify.quickInfoAt('hit', 'const x: 2');",
                BlockingFail,
            ),
            (
                "exactDisplay",
                hit,
                "verify.quickInfoAt('hit', 'const x: 1');",
                Pass,
            ),
        ],
    );
}
#[test]
fn public_fourslash_never_ignores_source_or_reorders_input_and_script() {
    use TerminalState::{BlockingFail, Pass};
    let valid = "const x = 1;";
    let none = "verify.noErrors();";
    observe_fourslash(
        "diagnostics",
        &[
            (
                "afterScript",
                valid,
                "verify.noErrors();\n//// const y = 2;",
                BlockingFail,
            ),
            (
                "indented",
                "const x = 1;\n  //// const y: number = \"bad\";",
                none,
                BlockingFail,
            ),
            (
                "emptyFile",
                valid,
                "// @filename: empty.ts\nverify.noErrors();",
                BlockingFail,
            ),
            (
                "explicitEmpty",
                valid,
                "// @filename: empty.ts\n////\nverify.noErrors();",
                Pass,
            ),
            (
                "cr",
                "const x = 1;\r//// const y: number = \"bad\";",
                "verify.numberOfErrorsInCurrentFile(1);",
                Pass,
            ),
        ],
    );
}

#[test]
fn public_fourslash_preserves_each_typescript_line_terminator() {
    use TerminalState::{BlockingFail, Pass};
    for separator in ["\n", "\r", "\r\n", "\u{2028}", "\u{2029}"] {
        let source = format!("const a = 1;{separator}//// const b: number = \"bad\";");
        observe_fourslash(
            "diagnostics",
            &[
                ("none", &source, "verify.noErrors();", BlockingFail),
                (
                    "one",
                    &source,
                    "verify.numberOfErrorsInCurrentFile(1);",
                    Pass,
                ),
            ],
        );
    }
}

#[test]
fn public_fourslash_rename_requires_the_requested_symbol_and_all_marked_edits() {
    use TerminalState::{BlockingFail, Pass};
    let both = "const [|x|] = 1; [|/*use*/x|];";
    let rename = "goTo.marker('use'); verify.renameInfoSucceeded('x');";
    observe_fourslash(
        "symbols",
        &[
            ("both", both, rename, Pass),
            (
                "wrongSymbol",
                both,
                "goTo.marker('use'); verify.renameInfoSucceeded('y');",
                BlockingFail,
            ),
            (
                "wrongSpan",
                "const [|x|] = [|1|]; /*use*/x;",
                rename,
                BlockingFail,
            ),
            (
                "incomplete",
                "const x = 1; [|/*use*/x|];",
                rename,
                BlockingFail,
            ),
            (
                "duplicate",
                "const [|x|] = 1; [|[|/*use*/x|]|];",
                rename,
                BlockingFail,
            ),
        ],
    );
}
#[test]
fn the_serving_executor_records_the_rows_of_one_worker_per_request() {
    let dir = scratch("executors");
    let root = write_snapshot(&dir);
    let binding = bind_snapshot(&root, RUN_ID);
    // Each case runs right after each other case, because a compile that leaks
    // leaks into the compile after it.
    let order = [0, 1, 2, 0, 2, 1, 0];
    let requests: Vec<LaneRequest> = (1_u64..)
        .zip(order)
        .map(|(request_id, case)| case_request(&binding, CASES[case].0, request_id))
        .collect();
    let mut one_per_request = ProcessExecutor::new(WORKER, Vec::new(), &dir, dir.join("one"));
    let expected = run_lane(&mut one_per_request, &requests).expect("one worker per request");
    let mut serving = ServingExecutor::new(WORKER, Vec::new(), &dir, dir.join("serving"));
    let served = run_lane(&mut serving, &requests).expect("one serving worker");
    let started = serving.workers_started();
    drop(serving);
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(started, 1, "one worker answers every request");
    assert_eq!(served.len(), expected.len());
    for (served, expected) in served.iter().zip(&expected) {
        assert_eq!(served.key(), expected.key());
        assert_eq!(served.state(), expected.state());
        assert_eq!(served.artifacts(), expected.artifacts());
        assert_eq!(served.detail(), expected.detail());
    }
    // An equal row proves nothing if it is a failure, or if every case gives the same row.
    assert!(
        expected
            .iter()
            .all(|row| row.state() == TerminalState::Pass),
        "{expected:#?}"
    );
    let answers: BTreeSet<_> = expected.iter().map(|row| row.artifacts()).collect();
    assert_eq!(answers.len(), CASES.len(), "{expected:#?}");
}

#[test]
fn a_serving_worker_ends_on_an_unreadable_request_like_a_one_request_worker() {
    let dir = scratch("unreadable");
    let missing = dir.join(format!("lane-{RUN_ID}-9.json"));
    let expected = one_request_worker(&dir, &missing);
    assert_eq!(expected.status.code(), Some(1));

    let mut child = serving_worker(&dir);
    let mut ready = String::new();
    BufReader::new(child.stdout.take().expect("stdout"))
        .read_line(&mut ready)
        .expect("ready line");
    assert_eq!(ready.trim_end(), LANE_WORKER_READY);
    let mut stdin = child.stdin.take().expect("stdin");
    writeln!(stdin, "{}", missing.display()).expect("send request");
    drop(stdin);
    let served = child.wait_with_output().expect("worker exits");
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(served.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&served.stderr),
        String::from_utf8_lossy(&expected.stderr)
    );
}
