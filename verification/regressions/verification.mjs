import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { chmod, mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { promisify } from "node:util";

const run = promisify(execFile);
const root = new URL("../../", import.meta.url);
const read = path => readFile(new URL(path, root), "utf8");
const justfile = await read("Justfile");
const targets = justfile.match(/^xcheck_targets := "([^"]+)"$/m)[1].split(" ").sort();

test("doctor and xcheck cover both release matrices", async () => {
  for (const family of ["cli", "native"]) {
    const workflow = await read(`.github/workflows/${family}-release-build.yml`);
    const matrix = Array.from(workflow.matchAll(/^\s+target: ([\w-]+)$/gm), m => m[1]);
    assert.deepEqual(targets, matrix.sort(), family);
    assert.equal(matrix.length, 5, family);
  }
  const line = prefix => justfile.split("\n").find(s => s.trimStart().startsWith(prefix))
    .replace("{{xcheck_targets}}", targets.join(" "));
  const missing = "aarch64-apple-darwin";
  const installed = targets.filter(t => t !== missing).join("\n");
  const doctor = `rustup() { echo "${installed}"; }\n${line('installed=')}`;
  await assert.rejects(run("bash", ["-ec", doctor]), { stderr: `Missing Rust target: ${missing}\n` });
  const xcheck = `cargo() { echo "$6"; }\n${line('for target in')}`;
  const { stdout } = await run("bash", ["-ec", xcheck]);
  assert.deepEqual(stdout.trim().split("\n").sort(), targets);
});

const recorder = `#!/usr/bin/env bash
set -euo pipefail
action=$2
shift 2
check=no
while (( $# )); do
  case "$1" in
    --shard) shard=$2 ;;
    --receipt) receipt=$2 ;;
    --receipts) receipts=$2 ;;
    --out) out=$2 ;;
    --check) check=yes; break ;;
  esac
  shift 2
done
case "$action" in
  run)
    echo "$shard" > "$receipt"
    if [[ "$LABEL" == interrupted ]]; then exit 7; fi
    ;;
  merge)
    if [[ "$check" == yes ]]; then
      [[ "$FAIL_CHECK" == no ]] || exit 42
      cmp "$out" <(cat "$receipts"/*.jsonl)
    else
      echo "$receipts" > "$LABEL.dir"
      cat "$receipts"/*.jsonl > "$out"
    fi
    ;;
  status) ;;
  *) exit 2 ;;
esac
`;

test("a sweep checks only its own shards before replacing the stable receipt", async t => {
  const cwd = await mkdtemp(join(tmpdir(), "bamts-sweep-"));
  t.after(() => rm(cwd, { recursive: true, force: true }));
  await mkdir(join(cwd, "target/release"), { recursive: true });
  await mkdir(join(cwd, "verification/ts-suite"), { recursive: true });
  await writeFile(join(cwd, "verification/ts-suite/index.json"), "{}");
  await writeFile(join(cwd, "target/release/bamts-verification"), recorder, { mode: 0o755 });

  const body = justfile.match(/^sweep [^\n]+:\n((?:    [^\n]*\n)+)/m)[1];
  function sweep(label, shards, fail = "no") {
    const script = body.replaceAll("{{shards}}", String(shards))
      .replaceAll("{{jobs}}", "1").replaceAll("{{host_triple}}", "host")
      .replaceAll("{{catalog}}", "test262").replaceAll("{{runner}}", "interpreter");
    const stubs = `git() { if [[ "$1" == rev-parse ]]; then echo ${"a".repeat(40)}; fi; }
cargo() { :; }
rustc() { echo rustc; }
`;
    return run("bash", ["-c", stubs + script], {
      cwd, env: { ...process.env, LABEL: label, FAIL_CHECK: fail }, timeout: 15000,
    });
  }
  const output = path => readFile(join(cwd, path), "utf8");
  const stable = "target/evidence-local/merged/test262-interpreter-host.jsonl";
  await sweep("first", 4);
  assert.equal(await output(stable), "0/4\n1/4\n2/4\n3/4\n");
  await sweep("retry", 2);
  assert.equal(await output(stable), "0/2\n1/2\n");
  await assert.rejects(sweep("failed", 3, "yes"), { code: 42 });
  assert.equal(await output(stable), "0/2\n1/2\n");
  await assert.rejects(sweep("interrupted", 1));
  assert.equal(await output(stable), "0/2\n1/2\n");
  await Promise.all([sweep("left", 1), sweep("right", 2)]);
  assert.notEqual(await output("left.dir"), await output("right.dir"));
  assert.ok(["0/1\n", "0/2\n1/2\n"].includes(await output(stable)));
});


test("release-capture and release-stage bind one verifier, attempt, and complete 7-stream set", async t => {
  const cwd = await mkdtemp(join(tmpdir(), "bamts-release-stage-"));
  t.after(() => rm(cwd, { recursive: true, force: true }));
  const sha = "b".repeat(40);
  const host = "aarch64-apple-darwin";
  const priorDir = join(cwd, "verification/evidence/release");
  await mkdir(priorDir, { recursive: true });
  await writeFile(join(priorDir, "prior.jsonl"), "keep-on-failure\n");
  await mkdir(join(cwd, "proof"), { recursive: true });
  await writeFile(join(cwd, "proof/completeness-ledger.json"), "prior-ledger\n");
  await mkdir(join(cwd, "target/release"), { recursive: true });
  const verifier = join(cwd, "target/release/bamts-verification");
  await writeFile(verifier, `#!/usr/bin/env bash
if [[ "\${1:-}" == "ledger" && "\${2:-}" == "rebuild" ]]; then
  printf 'validated-ledger\\n' > proof/completeness-ledger.json
fi
if [[ "\${BAMTS_STAGE_VALIDATE_FAIL:-}" == "1" && "\${1:-}" == "completion" && "\${2:-}" == "verify" ]]; then
  exit 42
fi
exit 0
`);
  await chmod(verifier, 0o755);

  const stageBody = justfile.match(/^release-stage [^\n]+:\n((?:    [^\n]*\n)+)/m)[1];
  function runStage(runId, attempt, extraEnv = {}) {
    const script = stageBody
      .replaceAll("{{sha}}", sha)
      .replaceAll("{{run_id}}", runId)
      .replaceAll("{{run_attempt}}", String(attempt))
      .replaceAll("{{host}}", host);
    return run("bash", ["-c", script], {
      cwd,
      env: { ...process.env, ...extraEnv },
      timeout: 15000,
    });
  }

  async function seedAttempt(runId, attempt, { omitFormal = false, extraSuite = false, wrongAttemptInLean = false } = {}) {
    const base = join(cwd, `verification/evidence/attempts/${sha}/${runId}/${attempt}`);
    const suites = join(base, "suites");
    const formal = join(base, "formal/streams");
    await rm(base, { recursive: true, force: true });
    await mkdir(suites, { recursive: true });
    await mkdir(formal, { recursive: true });
    const header = (job, att = attempt) =>
      JSON.stringify({
        execution: {
          workflow: "Justfile",
          run_id: runId,
          run_attempt: att,
          source_sha: sha,
          host,
          job,
        },
      }) + "\n";
    for (const name of [
      `typescript-7.0.2-compiler-${host}.jsonl`,
      `test262-interpreter-${host}.jsonl`,
      `test262-jit-${host}.jsonl`,
      `test262-aot-${host}.jsonl`,
    ]) {
      await writeFile(join(suites, name), header("sweep"));
    }
    if (extraSuite) {
      await writeFile(join(suites, `stale-extra-${host}.jsonl`), header("sweep"));
    }
    const formalNames = [
      `formal-lean-lean-${host}.jsonl`,
      `formal-quint-quint-${host}.jsonl`,
      `formal-redex-redex-${host}.jsonl`,
    ];
    for (const name of omitFormal ? formalNames.slice(0, 2) : formalNames) {
      const att = wrongAttemptInLean && name.startsWith("formal-lean") ? attempt - 1 : attempt;
      await writeFile(join(formal, name), header("formal", att));
    }
  }

  // Omitting a formal stream fails before touching the prior release set.
  await seedAttempt("rel-1", 2, { omitFormal: true });
  await assert.rejects(runStage("rel-1", 2));
  assert.equal(await readFile(join(priorDir, "prior.jsonl"), "utf8"), "keep-on-failure\n");

  // Extra stale JSONL fails before touching the prior release set.
  await seedAttempt("rel-1", 2, { extraSuite: true });
  await assert.rejects(runStage("rel-1", 2));
  assert.equal(await readFile(join(priorDir, "prior.jsonl"), "utf8"), "keep-on-failure\n");

  // Mixing attempt 1 and attempt 2 fails before touching the prior release set.
  await seedAttempt("rel-1", 2, { wrongAttemptInLean: true });
  await assert.rejects(runStage("rel-1", 2));
  assert.equal(await readFile(join(priorDir, "prior.jsonl"), "utf8"), "keep-on-failure\n");

  // Interrupted staging leaves the prior release set intact and cleans up staging.
  await seedAttempt("rel-1", 2);
  await assert.rejects(runStage("rel-1", 2, { BAMTS_STAGE_INTERRUPT_TEST: "1" }), { code: 9 });
  assert.equal(await readFile(join(priorDir, "prior.jsonl"), "utf8"), "keep-on-failure\n");

  // Validation after publication restores the previous release set and ledger on failure.
  await seedAttempt("rel-1", 2);
  await assert.rejects(runStage("rel-1", 2, { BAMTS_STAGE_VALIDATE_FAIL: "1" }), { code: 42 });
  assert.equal(await readFile(join(priorDir, "prior.jsonl"), "utf8"), "keep-on-failure\n");
  assert.equal(await readFile(join(cwd, "proof/completeness-ledger.json"), "utf8"), "prior-ledger\n");

  // Valid attempt > 1 publishes exact 7 canonical streams and replaces prior set atomically.
  await runStage("rel-1", 2);
  const { stdout } = await run("bash", ["-c", "ls -1 verification/evidence/release | sort"], { cwd });
  assert.deepEqual(stdout.trim().split("\n"), [
    `formal-lean-lean-${host}.jsonl`,
    `formal-quint-quint-${host}.jsonl`,
    `formal-redex-redex-${host}.jsonl`,
    `test262-aot-${host}.jsonl`,
    `test262-interpreter-${host}.jsonl`,
    `test262-jit-${host}.jsonl`,
    `typescript-7.0.2-compiler-${host}.jsonl`,
  ]);

  // Verify release-capture recipe invokes target/release/bamts-verification (never cargo run) with adapters.
  const captureBody = justfile.match(/^release-capture [^\n]+:\n((?:    [^\n]*\n)+)/m)[1];
  assert.ok(!captureBody.includes("cargo run"), "release-capture must not invoke cargo run");
  assert.ok(captureBody.includes('export BAMTS_SUITE_COMPILER_ADAPTER="$compiler_worker"'));
  assert.ok(captureBody.includes('export BAMTS_SUITE_INTERPRETER_ADAPTER="$runtime_worker"'));
  assert.ok(captureBody.includes('"$verifier" formal audit'));
  assert.ok(!captureBody.includes('"$verifier" completion verify --root product'));
  assert.ok(stageBody.includes('"$verifier" completion regenerate --check'));
  assert.ok(stageBody.includes('"$verifier" ledger rebuild --write'));
  assert.ok(stageBody.includes('"$verifier" completion verify --root product'));
  assert.ok(stageBody.indexOf('mv "$staging" verification/evidence/release') < stageBody.indexOf('"$verifier" completion verify --root product'));
  assert.ok(stageBody.indexOf('"$verifier" completion verify --root product') < stageBody.lastIndexOf('rm -rf "$backup"'));
  assert.ok(stageBody.includes('ledger_backup="verification/evidence/.completeness-ledger.backup.$$"'));
  assert.ok(stageBody.includes('ledger_tmp="$ledger_backup.tmp"'));
  assert.ok(stageBody.includes('cp proof/completeness-ledger.json "$ledger_tmp"'));
  assert.ok(stageBody.includes('mv "$ledger_tmp" "$ledger_backup"'));
  assert.ok(stageBody.indexOf('cp proof/completeness-ledger.json "$ledger_tmp"') < stageBody.indexOf('mv "$ledger_tmp" "$ledger_backup"'));
  assert.ok(!stageBody.includes('ledger_backup="proof/.completeness-ledger.backup'));

  const gateBody = justfile.match(/^release-gate [^\n]+:\n((?:    [^\n]*\n)+)/m)[1];
  assert.ok(gateBody.includes('export BAMTS_RELEASE_RUN_ID="local-'));
  assert.ok(gateBody.includes('export BAMTS_RELEASE_RUN_ATTEMPT=1'));
  assert.ok(gateBody.indexOf('export BAMTS_RELEASE_RUN_ID') < gateBody.indexOf('just release-capture'));
  assert.ok(gateBody.indexOf('export BAMTS_RELEASE_RUN_ATTEMPT') < gateBody.indexOf('just release-capture'));
});

test("local evidence recipes use whitespace-free Rust runtime tags", async () => {
  const justfileText = await read("Justfile");
  const sweepBody = justfileText.match(/^sweep [^\n]+:\n((?:    [^\n]*\n)+)/m)[1];
  const shardBody = justfileText.match(/^conformance-shard [^\n]+:\n((?:    [^\n]*\n)+)/m)[1];
  for (const [name, body] of [["sweep", sweepBody], ["conformance-shard", shardBody]]) {
    assert.ok(body.includes("rustc --version | tr ' ' '-'"), name);
    assert.ok(!body.includes('rust-$(rustc --version)'), name);
  }
});

test("quality workflow preserves failed phase outcomes and logs for telemetry attribution", async () => {
  const workflow = await read(".github/workflows/ci.yml");
  for (const [phase, outcome] of [
    ["cargo-test-workspace", "BAMTS_QUALITY_TEST_WORKSPACE_OUTCOME"],
    ["pinned-node-oracles", "BAMTS_QUALITY_PINNED_NODE_ORACLES_OUTCOME"],
    ["build-cli", "BAMTS_QUALITY_BUILD_CLI_OUTCOME"],
  ]) {
    assert.ok(workflow.includes(`quality-${phase}.log`), phase);
    assert.ok(workflow.includes(outcome), outcome);
  }
  const qualityTest = await read("npm/test/quality-storage-and-regressions.test.mjs");
  assert.ok(qualityTest.includes('env[outcomeName] !== "failure"'));
  assert.ok(qualityTest.includes("classifyPhaseFailure(phase, logText, 1)"));
});
