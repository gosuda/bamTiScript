import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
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
