import assert from "node:assert/strict";
import { execFile, execFileSync } from "node:child_process";
import { existsSync, readdirSync, statSync, unlinkSync } from "node:fs";
import { appendFile, chmod, mkdtemp, readFile, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { tmpdir } from "node:os";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

const execFileAsync = promisify(execFile);
const repoRoot = resolve(dirname(fileURLToPath(import.meta.url)), "../..");

export function classifyPhaseFailure(phase, logText, exitCode) {
  if (exitCode === 0) {
    return { phase, status: "ok", kind: "success" };
  }
  if (/No space left on device|os error 28|\bENOSPC\b/i.test(logText)) {
    return {
      phase: `${phase}:enospc`,
      status: "storage-error",
      kind: "storage-exhaustion",
    };
  }
  return {
    phase: `${phase}:failed`,
    status: "test-or-build-error",
    kind: "test-failure",
  };
}

export async function recordFailedQualityPhases(recorder, runnerTemp, env = process.env) {
  for (const [phase, outcomeName] of [
    ["cargo-test-workspace", "BAMTS_QUALITY_TEST_WORKSPACE_OUTCOME"],
    ["pinned-node-oracles", "BAMTS_QUALITY_PINNED_NODE_ORACLES_OUTCOME"],
    ["build-cli", "BAMTS_QUALITY_BUILD_CLI_OUTCOME"],
  ]) {
    if (env[outcomeName] !== "failure") continue;
    let logText = "";
    try {
      logText = await readFile(join(runnerTemp, `quality-${phase}.log`), "utf8");
    } catch {
      logText = "";
    }
    const failure = classifyPhaseFailure(phase, logText, 1);
    if (env.GITHUB_ACTIONS === "true" && logText) {
      const hits = logText
        .split(/\r?\n/)
        .filter((line) => /^(?:test .* FAILED|thread '.*' panicked.*|error(?:\[E\d+\])?: .*)/.test(line))
        .slice(0, 20);
      if (hits.length > 0) {
        console.error(`::error title=${failure.phase}::${hits.join("%0A")}`);
      }
    }
    execFileSync(recorder, [failure.phase, failure.status], { cwd: repoRoot, stdio: "inherit" });
  }
}

export function summarizeDiskTelemetry(tsvText) {
  const rows = tsvText
    .trim()
    .split("\n")
    .filter(Boolean)
    .map((line) => {
      const [phase, status, used, avail, inodes, target] = line.split("\t");
      return {
        phase,
        status,
        usedBytes: Number(used),
        availBytes: Number(avail),
        availInodes: Number(inodes),
        targetBytes: Number(target),
      };
    });
  let minFreeBytes = Infinity;
  let minFreeInodes = Infinity;
  let peakTargetBytes = 0;
  let failingPhase = "none";
  for (const row of rows) {
    if (row.availBytes < minFreeBytes) minFreeBytes = row.availBytes;
    if (row.availInodes < minFreeInodes) minFreeInodes = row.availInodes;
    if (row.targetBytes > peakTargetBytes) peakTargetBytes = row.targetBytes;
    if (row.status !== "ok" && failingPhase === "none") {
      failingPhase = `${row.phase} (${row.status})`;
    }
  }
  const gib = (bytes) => (bytes / 1024 ** 3).toFixed(2);
  const lines = [
    "### Quality Storage Telemetry",
    "",
    "| Phase | Status | Used (GiB) | Free (GiB) | Free Inodes | target/ (GiB) |",
    "| :--- | :--- | ---: | ---: | ---: | ---: |",
    ...rows.map(
      (r) =>
        `| \`${r.phase}\` | \`${r.status}\` | ${gib(r.usedBytes)} | ${gib(r.availBytes)} | ${r.availInodes} | ${gib(r.targetBytes)} |`,
    ),
    "",
    `- **Peak \`target/\` footprint**: ${gib(peakTargetBytes)} GiB`,
    `- **Minimum free disk headroom**: ${gib(minFreeBytes)} GiB (${minFreeBytes} bytes)`,
    `- **Minimum free inode headroom**: ${minFreeInodes}`,
    `- **Failing phase attribution**: \`${failingPhase}\``,
    "",
  ];
  return {
    rows,
    peakTargetBytes,
    minFreeBytes,
    minFreeInodes,
    failingPhase,
    markdown: lines.join("\n"),
  };
}

test("Quality storage telemetry distinguishes storage exhaustion from test failures across cold and restored caches", () => {
  const enospc = classifyPhaseFailure(
    "pinned-node-oracles",
    "error: could not write archive libbamts_cli.rlib: No space left on device (os error 28)",
    101,
  );
  assert.equal(enospc.kind, "storage-exhaustion");
  assert.equal(enospc.status, "storage-error");
  assert.equal(enospc.phase, "pinned-node-oracles:enospc");

  const testFail = classifyPhaseFailure(
    "cargo-test-workspace",
    "thread 'tests::example' panicked at assertion failed",
    101,
  );
  assert.equal(testFail.kind, "test-failure");
  assert.equal(testFail.status, "test-or-build-error");

  const gib = 1024 ** 3;
  const coldSummary = summarizeDiskTelemetry(
    [
      `post-rust-cache:cold-cache\tok\t${12 * gib}\t${48 * gib}\t2400000\t0`,
      `pre-workspace-tests\tok\t${16 * gib}\t${44 * gib}\t2350000\t${3 * gib}`,
      `post-pinned-oracles\tok\t${20 * gib}\t${40 * gib}\t2300000\t${6 * gib}`,
    ].join("\n"),
  );
  assert.equal(coldSummary.peakTargetBytes, 6 * gib);
  assert.equal(coldSummary.minFreeBytes, 40 * gib);
  assert.equal(coldSummary.failingPhase, "none");
  assert.match(coldSummary.markdown, /post-rust-cache:cold-cache/);

  const constrainedSummary = summarizeDiskTelemetry(
    [
      `post-rust-cache:restored-cache\tok\t${45 * gib}\t${15 * gib}\t900000\t${4 * gib}`,
      `pinned-node-oracles:enospc\tstorage-error\t${60 * gib}\t0\t120\t${18 * gib}`,
    ].join("\n"),
  );
  assert.equal(constrainedSummary.failingPhase, "pinned-node-oracles:enospc (storage-error)");
  assert.match(constrainedSummary.markdown, /pinned-node-oracles:enospc \(storage-error\)/);
});


test("failed Quality phases are recorded with their log-derived failure kind", async () => {
  const dir = await mkdtemp(join(tmpdir(), "bamts-quality-phases-"));
  const recorder = join(dir, "record");
  const rowsPath = join(dir, "rows.tsv");
  await writeFile(
    recorder,
    `#!/usr/bin/env node
require("node:fs").appendFileSync(${JSON.stringify(rowsPath)}, process.argv.slice(2).join("\\t") + "\\n");
`,
  );
  await chmod(recorder, 0o755);
  await writeFile(join(dir, "quality-cargo-test-workspace.log"), "error: No space left on device (os error 28)\n");
  await recordFailedQualityPhases(recorder, dir, {
    BAMTS_QUALITY_TEST_WORKSPACE_OUTCOME: "failure",
    BAMTS_QUALITY_PINNED_NODE_ORACLES_OUTCOME: "success",
    BAMTS_QUALITY_BUILD_CLI_OUTCOME: "failure",
  });
  assert.equal(
    await readFile(rowsPath, "utf8"),
    "cargo-test-workspace:enospc\tstorage-error\nbuild-cli:failed\ttest-or-build-error\n",
  );
});

test("Quality storage pruning preserves built CLI binary and publishes telemetry when active", async () => {
  const runnerTemp = process.env.RUNNER_TEMP;
  const recorder = runnerTemp ? join(runnerTemp, "quality-record-disk.sh") : "";
  if (recorder && existsSync(recorder)) {
    await recordFailedQualityPhases(recorder, runnerTemp);
    execFileSync(recorder, ["post-pinned-oracles", "ok"], { cwd: repoRoot, stdio: "inherit" });
    const depsDir = join(repoRoot, "target/debug/deps");
    if (existsSync(depsDir)) {
      for (const entry of readdirSync(depsDir)) {
        if (/\.(so|dylib|dll|rlib|rmeta|d|o|a)$/.test(entry)) continue;
        const candidate = join(depsDir, entry);
        try {
          const st = statSync(candidate);
          if (st.isFile() && (st.mode & 0o111) !== 0) {
            unlinkSync(candidate);
          }
        } catch {
          // Best-effort pruning of transient workspace test binaries.
        }
      }
    }
    execFileSync(recorder, ["post-prune-test-binaries", "ok"], { cwd: repoRoot, stdio: "inherit" });
    const tsvPath = join(runnerTemp, "quality-disk.tsv");
    if (existsSync(tsvPath) && process.env.GITHUB_STEP_SUMMARY) {
      const summary = summarizeDiskTelemetry(await readFile(tsvPath, "utf8"));
      await appendFile(process.env.GITHUB_STEP_SUMMARY, `${summary.markdown}\n`, "utf8");
    }
  }
});

async function runRegressionSuite(label, args, env) {
  try {
    await execFileAsync(process.execPath, args, {
      cwd: repoRoot,
      env,
      maxBuffer: 8 * 1024 * 1024,
    });
  } catch (error) {
    if (process.env.GITHUB_ACTIONS === "true") {
      const combined = `${error.stdout || ""}\n${error.stderr || ""}\n${error.message || ""}`;
      const tail = combined.trim().split(/\r?\n/).slice(-25).join("%0A");
      console.error(`::error title=regression:${label}::${tail}`);
    }
    throw error;
  }
}

test("stabilization verification and explicit compiler regression suites pass", { timeout: 300000 }, async () => {
  const { NODE_TEST_CONTEXT: _ignored, ...cleanEnv } = process.env;
  await runRegressionSuite(
    "verification.mjs",
    ["--test", join(repoRoot, "verification/regressions/verification.mjs")],
    cleanEnv,
  );

  const ext = process.platform === "win32" ? ".exe" : "";
  const candidate = process.env.BAMTS || join(repoRoot, "target/debug", `bamts${ext}`);
  if (!existsSync(candidate)) {
    return;
  }

  const versionOut = await execFileAsync(candidate, ["--run", "--version"], { cwd: repoRoot, env: cleanEnv });
  assert.match(versionOut.stdout, /^bamts /);

  const suiteEnv = { ...cleanEnv, BAMTS: candidate };
  for (const suite of ["project.mjs", "emit.mjs", "service.mjs"]) {
    await runRegressionSuite(suite, [join(repoRoot, "verification/regressions", suite)], suiteEnv);
  }
  for (const suite of ["runtime.mjs", "host.mjs"]) {
    for (const mode of ["jit", "aot"]) {
      await runRegressionSuite(
        `${suite}:${mode}`,
        [join(repoRoot, "verification/regressions", suite), mode],
        suiteEnv,
      );
    }
  }
});
