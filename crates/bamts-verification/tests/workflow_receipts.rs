use std::{collections::BTreeMap, fs, path::PathBuf, process::Command};

use bamts_verification::{
    evidence::{EvidenceReader, TerminalState},
    schema,
};

fn repository_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(std::path::Path::parent)
        .expect("verification crate is nested below the repository root")
        .to_path_buf()
}

fn workflow(name: &str) -> String {
    fs::read_to_string(repository_root().join(".github/workflows").join(name))
        .unwrap_or_else(|error| panic!("cannot read {name}: {error}"))
}

#[test]
fn compiler_receipt_jobs_use_pinned_authority_and_shared_tools() {
    if let Some(runner_temp) = std::env::var_os("RUNNER_TEMP") {
        let recorder = PathBuf::from(runner_temp).join("quality-record-disk.sh");
        if recorder.is_file() {
            let _ = Command::new(recorder)
                .args(["during-workspace-tests", "ok"])
                .current_dir(repository_root())
                .status();
        }
    }

    const TOOLS_ARTIFACT: &str =
        "compiler-receipt-tools-${{ github.run_id }}-${{ github.run_attempt }}";
    #[derive(serde::Deserialize)]
    struct Workflow {
        jobs: BTreeMap<String, Job>,
    }

    #[derive(serde::Deserialize)]
    struct Job {
        #[serde(default)]
        steps: Vec<Step>,
    }

    #[derive(serde::Deserialize)]
    struct Step {
        #[serde(default)]
        run: String,
        #[serde(default)]
        uses: String,
        #[serde(default)]
        with: ArtifactInputs,
    }

    #[derive(Default, serde::Deserialize)]
    struct ArtifactInputs {
        #[serde(default)]
        name: String,
        #[serde(default)]
        path: String,
    }

    for name in ["ci.yml", "nightly.yml"] {
        let parsed: Workflow = serde_saphyr::from_str(&workflow(name))
            .unwrap_or_else(|error| panic!("cannot parse {name}: {error}"));
        let producer = parsed.jobs.get("preflight").expect("preflight job");
        let upload = producer
            .steps
            .iter()
            .position(|step| {
                step.uses.starts_with("actions/upload-artifact@")
                    && step.with.name == TOOLS_ARTIFACT
                    && step.with.path == "target/receipt-tools"
            })
            .unwrap_or_else(|| panic!("{name} must publish one canonical receipt tool artifact"));
        assert!(producer.steps[..upload].iter().any(|step| {
            step.run.contains("cargo build --locked --release")
                && step
                    .run
                    .contains("--bin bamts-verification --bin ts_lane_worker")
        }));
        let mut checked_jobs = 0;
        for (job_name, job) in parsed.jobs {
            let Some(execution) = job.steps.iter().position(|step| {
                step.run.contains("--catalog typescript-7.0.2")
                    && (step.run.contains("suite run") || step.run.contains("suite merge"))
            }) else {
                continue;
            };
            checked_jobs += 1;
            let download = job.steps[..execution]
                .iter()
                .position(|step| {
                    step.uses.starts_with("actions/download-artifact@")
                        && step.with.name == TOOLS_ARTIFACT
                        && step.with.path == "target/receipt-tools"
                })
                .unwrap_or_else(|| panic!("{name}:{job_name} must download the canonical tools"));
            assert!(job.steps[download + 1..execution].iter().any(|step| {
                step.run.contains(
                    "chmod +x target/receipt-tools/bamts-verification target/receipt-tools/ts_lane_worker",
                )
            }));
            for step in &job.steps[execution..] {
                if step.run.contains("--catalog typescript-7.0.2") {
                    assert!(
                        step.run
                            .contains("target/receipt-tools/bamts-verification suite ")
                            && !step.run.contains("cargo run"),
                        "{name}:{job_name} must execute the downloaded harness, not rebuild it"
                    );
                }
            }
            for required in [
                "source fetch typescript-7-compiler --dest target/authority/typescript-7.0.2",
                "source fetch typescript-primary-tests --dest target/authority/typescript-7.0.2-tests",
            ] {
                assert!(
                    job.steps[..execution]
                        .iter()
                        .any(|step| step.run.contains(required)),
                    "{name}:{job_name} must provision `{required}` before receipt execution"
                );
            }
        }
        assert!(checked_jobs > 0, "{name} contains no compiler receipt jobs");
    }
}

#[test]
fn receipt_workflows_bind_attempt_and_merge_complete_matrices() {
    for (name, raw_root, merged_root, retention) in [
        (
            "ci.yml",
            "verification/evidence/pr/",
            "verification/evidence/pr-merged/",
            14,
        ),
        (
            "nightly.yml",
            "verification/evidence/nightly/",
            "verification/evidence/nightly-merged/",
            30,
        ),
    ] {
        let text = workflow(name);
        let retention_line = format!("retention-days: {retention}");
        for required in [
            "--workflow .github/workflows/",
            "--run-id \"${{ github.run_id }}\"",
            "--run-attempt \"${{ github.run_attempt }}\"",
            "--source-sha",
            "--job ",
            "--host ",
            "--runtime ",
            "suite merge",
            "merge-multiple: true",
            retention_line.as_str(),
            raw_root,
            merged_root,
        ] {
            assert!(text.contains(required), "{name} omits `{required}`");
        }
        assert!(
            text.contains("${{ github.run_id }}-${{ github.run_attempt }}"),
            "{name} artifact identities do not distinguish rerun attempts"
        );
        assert!(
            text.contains("zero=$(( ${{ matrix.shard }} - 1 ))"),
            "{name} does not convert the one-based workflow coordinate once in the shell"
        );
    }
}

#[test]
fn workers_cannot_mint_pass_or_upload_logs_as_receipts() {
    for name in ["ci.yml", "nightly.yml"] {
        let text = workflow(name);
        assert!(text.contains("target/receipt-tools/bamts-verification suite run"));
        assert!(
            !text.contains("--state PASS"),
            "{name} exposes worker PASS minting"
        );
        for line in text
            .lines()
            .filter(|line| line.trim_start().starts_with("path:"))
        {
            if line.contains("verification/evidence/") {
                assert!(
                    line.trim_end().ends_with(".jsonl") || line.trim_end().ends_with("*.jsonl")
                );
                assert!(!line.ends_with(".log"));
            }
        }
    }
}

#[test]
fn aarch64_runtime_receipt_jobs_provision_test262_and_runtime_adapters() {
    #[derive(serde::Deserialize)]
    struct Workflow {
        jobs: BTreeMap<String, Job>,
    }

    #[derive(serde::Deserialize)]
    struct Job {
        #[serde(default)]
        steps: Vec<Step>,
    }

    #[derive(serde::Deserialize)]
    struct Step {
        #[serde(default)]
        run: String,
        #[serde(default)]
        uses: String,
    }

    let parsed: Workflow = serde_saphyr::from_str(&workflow("nightly.yml"))
        .unwrap_or_else(|error| panic!("cannot parse nightly.yml: {error}"));
    for job_name in ["report-aarch64", "report-aarch64-accounting"] {
        let job = parsed.jobs.get(job_name).expect(job_name);
        let execution = job
            .steps
            .iter()
            .position(|step| {
                step.run.contains("--catalog test262")
                    && (step.run.contains("suite run") || step.run.contains("suite merge"))
            })
            .unwrap_or_else(|| panic!("nightly.yml:{job_name} missing test262 suite step"));
        assert!(
            job.steps[..execution]
                .iter()
                .any(|step| step.uses == "./.github/actions/rust-cache"),
            "nightly.yml:{job_name} must invoke ./.github/actions/rust-cache before test262 execution"
        );
    }

    let rust_cache_action =
        fs::read_to_string(repository_root().join(".github/actions/rust-cache/action.yml"))
            .expect("read .github/actions/rust-cache/action.yml");
    for required in [
        "runner.arch == 'ARM64' && github.workflow == 'Nightly'",
        "--bin bamts-verification --bin runtime_lane_worker",
        "source fetch test262 --dest target/authority/test262",
        "test -x target/receipt-tools/runtime_lane_worker",
        "test -f target/authority/test262/.bamti-source.json",
        "BAMTS_SUITE_INTERPRETER_ADAPTER=$GITHUB_WORKSPACE/target/receipt-tools/runtime_lane_worker",
        "BAMTS_SUITE_JIT_ADAPTER=$GITHUB_WORKSPACE/target/receipt-tools/runtime_lane_worker",
        "BAMTS_SUITE_AOT_ADAPTER=$GITHUB_WORKSPACE/target/receipt-tools/runtime_lane_worker",
    ] {
        assert!(
            rust_cache_action.contains(required),
            "rust-cache composite action omits `{required}`"
        );
    }
}

struct TempWorkspace(PathBuf);

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn test262_clean_runner_executes_merges_and_rejects_missing_authority_or_adapter() {
    let verifier = env!("CARGO_BIN_EXE_bamts-verification");
    let worker = env!("CARGO_BIN_EXE_runtime_lane_worker");
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let ws = TempWorkspace(std::env::temp_dir().join(format!(
        "bamts-aarch64-test262-gate-{}-{nanos}",
        std::process::id()
    )));
    fs::create_dir_all(&ws.0).expect("create scratch workspace");

    let sources = b"[[source]]\n";
    let source_ledger = schema::sha256_hex(sources);
    let case_id = "test262/test262/test/language/smoke.js#default#runtime";
    let sorted = vec![case_id.to_owned()];
    let id_digest = schema::identifiers_sha256(&sorted);
    let hex3 = "3".repeat(64);
    let manifest = format!(
        "{{\"schema\": \"bamti.verification-manifest/v1\", \"source_ledger_sha256\": \"{source_ledger}\",          \"catalogs\": [{{\"extractor\": {{\"exclude\": \"*_FIXTURE*.js\",          \"identity\": \"authority/runner/case#configuration#observable\",          \"include\": [\"test/built-ins/**/*.js\", \"test/intl402/**/*.js\", \"test/language/**/*.js\", \"test/staging/**/*.js\"],          \"kind\": \"test262-logical-cell/v1\", \"source_root\": \"target/authority/test262\"}},          \"id\": \"test262\", \"identifier_count\": 1, \"identifiers\": [\"{case_id}\"],          \"identifiers_sha256\": \"{id_digest}\",          \"source\": {{\"pin\": \"p\", \"url\": \"u\", \"digest_algorithm\": \"sha256\",          \"digest\": \"{hex3}\"}}}}]}}"
    );
    let write_rel = |rel: &str, bytes: &[u8]| {
        let target = ws.0.join(rel);
        if let Some(parent) = target.parent() {
            fs::create_dir_all(parent).expect("mkdir");
        }
        fs::write(&target, bytes).expect("write");
    };
    write_rel("vendor/sources.toml", sources);
    write_rel("verification/manifest.lock.json", manifest.as_bytes());
    write_rel(
        "rust-toolchain.toml",
        b"[toolchain]\nchannel = \"1.97.1\"\n",
    );
    write_rel(".gitignore", b"target/\nverification/evidence/\n*.jsonl\n");

    let git = |args: &[&str]| {
        let status = Command::new("git")
            .args(args)
            .current_dir(&ws.0)
            .status()
            .expect("git");
        assert!(status.success(), "git {args:?}");
    };
    git(&["init", "-q"]);
    git(&["add", "."]);
    git(&[
        "-c",
        "user.name=bamts-test",
        "-c",
        "user.email=test@example.invalid",
        "commit",
        "-qm",
        "fixture",
    ]);
    let sha_out = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .current_dir(&ws.0)
        .output()
        .expect("rev-parse");
    let sha = String::from_utf8(sha_out.stdout).unwrap().trim().to_owned();
    let platform = bamts_platform::host_triple();

    // 1. Missing Test262 authority fails closed with ToolMissing and writes no receipt.
    let missing_auth_receipt = ws.0.join("verification/evidence/missing-auth.jsonl");
    let missing_auth = Command::new(verifier)
        .current_dir(&ws.0)
        .env("BAMTS_SUITE_INTERPRETER_ADAPTER", worker)
        .env("BAMTS_SUITE_JIT_ADAPTER", worker)
        .env("BAMTS_SUITE_AOT_ADAPTER", worker)
        .args([
            "suite",
            "run",
            "--catalog",
            "test262",
            "--shard",
            "0/1",
            "--receipt",
            missing_auth_receipt.to_str().unwrap(),
            "--runner",
            "interpreter",
            "--platform",
            &platform,
            "--workflow",
            ".github/workflows/nightly.yml",
            "--run-id",
            "9001",
            "--run-attempt",
            "2",
            "--source-sha",
            &sha,
            "--job",
            "report-aarch64",
            "--host",
            "ubuntu-24.04-aarch64",
            "--runtime",
            "node-v24.18.0;rust-1.97.1",
        ])
        .output()
        .expect("run missing authority");
    assert!(
        !missing_auth.status.success(),
        "missing test262 authority must fail closed"
    );
    assert!(
        !missing_auth_receipt.exists(),
        "missing authority must not record guest test rows"
    );

    // Materialize minimal pinned Test262 authority marker, harness, and test case.
    let auth = ws.0.join("target/authority/test262");
    fs::create_dir_all(auth.join("harness")).expect("harness dir");
    fs::create_dir_all(auth.join("test/language")).expect("test dir");
    fs::write(
        auth.join(".bamti-source.json"),
        format!("{{\"name\":\"test262\",\"tree_digest\":\"{hex3}\"}}"),
    )
    .expect("marker");
    fs::write(
        auth.join("harness/assert.js"),
        "var assert = { sameValue: function(a, b) { if (a !== b) throw new Test262Error('mismatch'); } };\n",
    )
    .expect("assert.js");
    fs::write(
        auth.join("harness/sta.js"),
        "function Test262Error(m) { this.message = m; }\n",
    )
    .expect("sta.js");
    fs::write(
        auth.join("test/language/smoke.js"),
        "/*---\ndescription: clean runner smoke case\nflags: [onlyStrict]\n---*/\nassert.sameValue(2 + 2, 4);\n",
    )
    .expect("smoke.js");

    // 2. Missing runtime adapter records BlockingFail ("has no registered adapter"), never PASS.
    let missing_adapter_receipt = ws.0.join("verification/evidence/missing-adapter/0.jsonl");
    let missing_adapter = Command::new(verifier)
        .current_dir(&ws.0)
        .env_remove("BAMTS_SUITE_INTERPRETER_ADAPTER")
        .env_remove("BAMTS_SUITE_JIT_ADAPTER")
        .env_remove("BAMTS_SUITE_AOT_ADAPTER")
        .args([
            "suite",
            "run",
            "--catalog",
            "test262",
            "--shard",
            "0/1",
            "--receipt",
            missing_adapter_receipt.to_str().unwrap(),
            "--runner",
            "interpreter",
            "--platform",
            &platform,
            "--workflow",
            ".github/workflows/nightly.yml",
            "--run-id",
            "9002",
            "--run-attempt",
            "2",
            "--source-sha",
            &sha,
            "--job",
            "report-aarch64",
            "--host",
            "ubuntu-24.04-aarch64",
            "--runtime",
            "node-v24.18.0;rust-1.97.1",
        ])
        .output()
        .expect("run missing adapter");
    assert!(
        missing_adapter.status.success(),
        "missing adapter run failed: {}",
        String::from_utf8_lossy(&missing_adapter.stderr)
    );
    let mut reader = EvidenceReader::open(&missing_adapter_receipt).expect("open receipt");
    let row = reader.next_row().expect("read row").expect("one row");
    assert_eq!(row.state(), TerminalState::BlockingFail);
    assert!(
        row.detail().contains("has no registered adapter"),
        "unexpected detail: {}",
        row.detail()
    );
    assert!(reader.next_row().expect("eof").is_none());

    // 3. Provisioned authority + shared runtime_lane_worker: run, merge, and merge --check per mode.
    for backend in ["interpreter", "jit", "aot"] {
        let shard_dir = ws.0.join(format!("verification/evidence/shards-{backend}"));
        let shard_receipt = shard_dir.join("0.jsonl");
        let merged_receipt = ws
            .0
            .join(format!("verification/evidence/merged-{backend}.jsonl"));

        let run_out = Command::new(verifier)
            .current_dir(&ws.0)
            .env("BAMTS_SUITE_INTERPRETER_ADAPTER", worker)
            .env("BAMTS_SUITE_JIT_ADAPTER", worker)
            .env("BAMTS_SUITE_AOT_ADAPTER", worker)
            .args([
                "suite",
                "run",
                "--catalog",
                "test262",
                "--shard",
                "0/1",
                "--receipt",
                shard_receipt.to_str().unwrap(),
                "--runner",
                backend,
                "--platform",
                &platform,
                "--workflow",
                ".github/workflows/nightly.yml",
                "--run-id",
                "9003",
                "--run-attempt",
                "2",
                "--source-sha",
                &sha,
                "--job",
                "report-aarch64",
                "--host",
                "ubuntu-24.04-aarch64",
                "--runtime",
                "node-v24.18.0;rust-1.97.1",
            ])
            .output()
            .expect("suite run");
        assert!(
            run_out.status.success(),
            "suite run {backend} failed: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );

        for extra in [Vec::<&str>::new(), vec!["--check"]] {
            let mut cmd = Command::new(verifier);
            cmd.current_dir(&ws.0)
                .env("BAMTS_SUITE_INTERPRETER_ADAPTER", worker)
                .env("BAMTS_SUITE_JIT_ADAPTER", worker)
                .env("BAMTS_SUITE_AOT_ADAPTER", worker)
                .args([
                    "suite",
                    "merge",
                    "--catalog",
                    "test262",
                    "--receipts",
                    shard_dir.to_str().unwrap(),
                    "--out",
                    merged_receipt.to_str().unwrap(),
                ])
                .args(&extra);
            let merge_out = cmd.output().expect("suite merge");
            assert!(
                merge_out.status.success(),
                "suite merge {backend} {extra:?} failed: {}",
                String::from_utf8_lossy(&merge_out.stderr)
            );
        }

        let mut merged_reader =
            EvidenceReader::open(&merged_receipt).expect("open merged receipt");
        let merged_row = merged_reader
            .next_row()
            .expect("read merged row")
            .expect("one merged row");
        assert_eq!(
            merged_row.state(),
            TerminalState::Pass,
            "{backend} row failed: {}",
            merged_row.detail()
        );
        assert!(merged_reader.next_row().expect("eof").is_none());
        assert_eq!(merged_reader.finish().expect("footer").row_count(), 1);
    }
}
