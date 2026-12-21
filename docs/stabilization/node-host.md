# Node host regression plan

Run the [host checks](../../verification/regressions/host.mjs) from the repository
root with Node 24.18.0. Build the CLI with the [pinned toolchain](../../CONTRIBUTING.md).
AOT also needs the host linker.

```sh
node verification/regressions/host.mjs node
cargo build --locked --release -p bamts-cli
BAMTS="$PWD/target/release/bamts" node verification/regressions/host.mjs jit
BAMTS="$PWD/target/release/bamts" node verification/regressions/host.mjs aot
```

Each case runs in a fresh directory and checks the exit status and exact bytes on
both streams. Node runs a CommonJS control. The other modes run the same source
as TypeScript. A compiler diagnostic or linker failure can stop execution before
a host callback runs. Inspect stderr first. These opt-in checks produce no
[release evidence](../explanation/verification.md).

## Guest execution

### [#301](https://github.com/gosuda/bamTiScript/issues/301) Stop on process.exit

The [exit builtin](../../crates/bamts-runtime/src/host_objects.rs) stores the
status and returns. Propagate a distinct exit result through interpreter and
native calls. This adds an exit path to both engines, but keeps the embedding
process alive and prevents guest catch handlers from resuming execution.
Check status 0 in a nested call and 23 with a pending promise and timer. In a
Rust embedding test, retain prior output and run a second guest after exit.

### [#302](https://github.com/gosuda/bamTiScript/issues/302) Defer process.nextTick

The builtin invokes callbacks inline. Validate the callback now and return
`undefined`. Keep callbacks and arguments in a FIFO traced by the garbage
collector. A separate queue costs memory but preserves tick priority at
[callback boundaries](../../crates/bamts-runtime/src/lib.rs). Charge work
against existing limits. The timer fixture expects `SABCP` as nested ticks
follow older ticks and precede promise jobs. In Rust, force collection before
dispatch and check throwing callbacks and cancellation.

## Host data

### [#303](https://github.com/gosuda/bamTiScript/issues/303) Preserve stream bytes

Both writers currently stringify chunks. Share validation and encoding before
calling the [host byte sinks](../../crates/bamts-node/src/lib.rs). Borrow only
the view's byte range during the synchronous write. String encodings can require
a temporary buffer. Check zero and 0xff bytes, nonzero offsets, empty views,
UTF-8 and hex. Invalid input must produce an error before any bytes reach the sink.

### [#304](https://github.com/gosuda/bamTiScript/issues/304) Reflect live environment keys

Reads consult the host map while key enumeration returns an empty list. Add
key iteration to the host interface and derive descriptors from the same map.
Enumeration can allocate a snapshot of keys without maintaining a second copy
of the environment. Check an injected key through overwrite, deletion and
recreation. Add a two-host Rust test for isolation and object spread.

### [#305](https://github.com/gosuda/bamTiScript/issues/305) Use Node platform names

Map Rust's `macos` to `darwin` and `windows` to `win32` at process construction.
Keep `linux` unchanged. This small translation keeps Rust target names in the
build system. Unit test all mappings on one host and run the platform case on
each supported OS. A Linux pass covers only Linux.

## Proposed Rust tests

These two cases require deterministic control inside the host.

### [#306](https://github.com/gosuda/bamTiScript/issues/306) Preserve AOT diagnostics

[write_aot_completion](../../crates/bamts-node/src/lib.rs) returns on the first
stdout error. Attempt each stream independently, retain the first I/O error
and keep a failing exit status. This adds a second I/O attempt when stdout
fails. Extend `FlushProbe` to fail a write or a flush with `BrokenPipe`. Combine
each failure with the existing runtime error fixture. Assert that writable
stderr flushes once and receives exactly the following bytes.

```text
host diagnostic
bamts: aot runtime: uncaught TypeError: boom
```

Also test a healthy completion, a stderr failure alone and distinct simultaneous
errors. Check that stdout takes precedence when both fail.

### [#307](https://github.com/gosuda/bamTiScript/issues/307) Arm the reported deadline

The [worker](../../crates/bamts-node/src/timers.rs) starts the full delay on
receipt. Carry one monotonic deadline from scheduling to insertion. Use the
same instant for the reported millisecond value. This ties the worker to the
provider's clock and removes queue lag from the requested delay.

With a controlled clock, request 12 ms at t=0. Hold delivery until t=10 and
request 4 ms then. Expect wakeups at 12 and 14 ms in that order. Repeat with
late delivery past the first deadline and check immediate readiness. Cover
reversed insertion, cancellation and stale generations after rearming.
Keep one live-worker smoke test without a startup timing threshold.
