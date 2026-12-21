# Verification and release reliability

The [stabilization tracker](https://github.com/gosuda/bamTiScript/issues/315)
lists the related work. This change addresses two local recipes. The CI and
release changes below remain proposals. Publication stays disabled.

## Local checks included here

Run `node --test verification/regressions/verification.mjs` from the repository
root with Node 24 and Bash. The tests execute the recipe shell with recording
stand-ins for Cargo, Rust, Git and the verifier. They check orchestration only.

### [#311](https://github.com/gosuda/bamTiScript/issues/311) Isolate sweep retries

Each [sweep](../../Justfile) gets a private directory. Merge reads only its
shards. The recipe checks the staged result before renaming it over the
stable receipt. When successful attempts overlap, the last rename wins.
The status report runs after publication.

Run four shards and then two at the same commit. The second merge must read
only `0/2` and `1/2`. Overlap two runs and verify distinct input directories.
Stop one before publication or fail its check. The previous receipt must
remain intact. Scratch files left by a hard stop cannot enter a later merge.

### [#313](https://github.com/gosuda/bamTiScript/issues/313) Cover Apple Silicon

`doctor` now names a missing Rust target. Both it and `xcheck` include
`aarch64-apple-darwin`. Compare the five targets with both the
[CLI](../../.github/workflows/cli-release-build.yml) and
[addon](../../.github/workflows/native-release-build.yml) release matrices.
Remove the Apple Silicon target in a fixture and check the reported name.
On a machine with all five installed, run `just xcheck`. Native execution
still needs separate smoke tests.

## Proposed CI changes

### [#268](https://github.com/gosuda/bamTiScript/issues/268) Separate host checks from portable tests

[Three tests failed](https://github.com/gosuda/bamTiScript/actions/runs/50707858662/job/156471419532)
before their assertions because the runner omitted CPU microcode. Use the
[existing machine and condition fixtures](../../crates/bamts-verification/src/perf.rs)
for substitution and baseline tests. Keep a required live integration check
on the designated host. Run the portable tests with and without microcode.
A matching fixture must round-trip. Missing real evidence or a BH1 mismatch
must stop capture before a write.

### [#308](https://github.com/gosuda/bamTiScript/issues/308) Run Test262 on clean AArch64 hosts

In both [Nightly jobs](../../.github/workflows/nightly.yml), fetch the pinned
Test262 tree. Share one ARM64 verifier and runtime worker across capture and
accounting. Set each mode's adapter explicitly. Execute a real case in each
mode, merge and repeat with `--check`. Missing sources or workers must be
reported as setup failures before any guest verdict.

### [#312](https://github.com/gosuda/bamTiScript/issues/312) Preserve the cause of a timeout

Carry the execution cause from the [Test262 oracle](../../crates/bamts-verification/src/oracles/test262.rs)
to the [worker](../../crates/bamts-verification/src/bin/runtime_lane_worker.rs).
Choose the outcome before formatting the detail. In positive tests, an
assertion or `$DONE` error containing `timeout`, `Timeout`, `FuelExhausted`
or `fuel exhausted` must remain `BlockingFail`. Only actual budget exhaustion
or expiry should produce `Timeout`.

### [#314](https://github.com/gosuda/bamTiScript/issues/314) Measure storage during Quality

[One run exhausted disk space](https://github.com/gosuda/bamTiScript/actions/runs/49875940537/job/153698450911)
while Cargo built a CLI archive. Record free bytes, free inodes and profile
sizes before and after each [Quality phase](../../.github/workflows/ci.yml),
including failures. Compare cold and restored caches before moving the
oracle job or reducing duplicate builds. Report minimum observed headroom.
A constrained run must name the failing phase. Keep all three pinned Node
checks and the npm smoke test against the built CLI.

## Proposed release changes

### [#309](https://github.com/gosuda/bamTiScript/issues/309) Carry the assigned run through replay

Build the release verifier and workers once. Supply the same executable
paths and adapters to each phase. Follow the [execution contract](../../crates/bamts-verification/src/completion/observations.rs)
for source, host, run ID and attempt. Preserve each producer's job name.
Replay an assigned attempt 2. Reject a different verifier, an absent worker
or mixed attempts. Keep local sweeps separate from assigned evidence.

### [#310](https://github.com/gosuda/bamTiScript/issues/310) Stage the complete release set

Use the assigned run from #309. Select the [seven required streams](../../crates/bamts-verification/src/completion/observations/index.rs)
explicitly. Combine the compiler and three runtime receipts with Lean,
Quint and Redex from that attempt's `formal/streams`. Check the exact set
and bindings in private staging before replacing the current set.
A missing stream, stale extra, mixed attempt or interrupted copy must
leave the prior set recoverable. Replay all seven with the assigned tools.
