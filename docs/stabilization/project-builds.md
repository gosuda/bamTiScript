# Project build regressions

The [project suite](../../verification/regressions/project.mjs) exercises eight
proposals from [the stabilization tracker](https://github.com/gosuda/bamTiScript/issues/315).
The linked issues trace the source. The assertions describe the target behavior.
Run them against a built CLI to determine which failures still reproduce.

## Run the checks

From the repository root, use the [pinned toolchain](../../CONTRIBUTING.md)
and Node 24.18.0.

```bash
cargo build --locked -p bamts-cli
BAMTS="$PWD/target/debug/bamts" node verification/regressions/project.mjs
```

Each test creates a temporary project and removes it after the final assertion.
Repeated commands share state only within a test. Each CLI invocation has a
30-second timeout. Check the command and captured output before attributing
a failure to a compiler defect. These opt-in checks issue no
[verification receipts](../explanation/verification.md).

## Implementation and validation

### [#269](https://github.com/gosuda/bamTiScript/issues/269) Keep errors on a warm build

[Project compilation](../../crates/bamts-compiler/src/project/effective.rs)
can save emitted files after an unsuccessful check. Restrict reuse to records
that prove a clean check. Rechecking erroneous projects costs time, but avoids
storing diagnostics with stale source positions. Invalidate older records.
Repeat the assignment error, check the same location and nonzero exit, then
repair the source and require two clean runs.

### [#270](https://github.com/gosuda/bamTiScript/issues/270) Match partial exclusions per file

A fixed glob prefix identifies where matching starts. Prune a directory only
when every descendant is excluded. This can visit more files. Compare
`--showConfig`, `--listFilesOnly` and emitted paths for nested tests and
production files. Keep whole-directory exclusion as a control.

### [#271](https://github.com/gosuda/bamTiScript/issues/271) Include Node module format in incremental state

Resolve the nearest applicable package type before checking the
[build signature](../../crates/bamts-compiler/src/project/build_mode.rs).
Share that result with emit and upstream signature calculation. This adds
a lookup but avoids invalidating output for unrelated package fields. Switch
from CommonJS to ESM and back. Compare the bytes with independent cold builds.

### [#272](https://github.com/gosuda/bamTiScript/issues/272) Count missing roots before writing output

Pass TS6053 into the [direct driver](../../crates/bamts-cli/src/driver/tsc.rs)
emission decision. Keep checking valid roots so users still receive their
diagnostics. Verify that both suppression flags preserve existing bytes and
return status 1 even when every input is missing. Without suppression, a mixed
build should write the valid root and return status 2.

### [#273](https://github.com/gosuda/bamTiScript/issues/273) Keep dotted configuration names distinct

In the [path calculation](../../crates/bamts-compiler/src/project/references.rs),
relocate the full filename before replacing its final extension. Respect explicit
`tsBuildInfoFile` paths. A cold rebuild is safer than reusing a shared legacy
record of uncertain ownership. Build two projects with and without `outDir`.
Clean one and compare the other project's files and state byte for byte.

### [#274](https://github.com/gosuda/bamTiScript/issues/274) Allow reference-only solutions

Represent a [solution](https://www.typescriptlang.org/docs/handbook/project-references.html#overall-structure)
with explicit empty roots and references as a graph node without local emit.
Retain child validation and failure propagation. This requires a separate
traversal case but keeps TS18002 for unrelated empty projects. Check dry,
cold, warm and clean runs against the child output directory.

### [#275](https://github.com/gosuda/bamTiScript/issues/275) Apply base settings in order

Merge each base after its own parents, then apply the derived config.
Preserve path origins and keep [references local](https://www.typescriptlang.org/tsconfig/extends.html).
Shared ancestors can occur in multiple branches, so distinguish an active
cycle from a repeated visit. Reverse conflicting bases, override locally
and build with a missing reference declared only by a base.

### [#276](https://github.com/gosuda/bamTiScript/issues/276) Preserve failure categories at the CLI

Keep typed errors through [project dispatch](../../crates/bamts-cli/src/driver/project.rs).
One explicit mapping for both command paths avoids inferring categories from
message text. Assert the [documented exit codes](../reference/cli.md#exit-codes)
and diagnostic details for output conflicts (3), reference cycles (4) and
missing configurations (1). Check that failed planning leaves no JavaScript.
