# JavaScript emit regressions

These tests compare observable JavaScript behavior with the project emitter.
They cover [five open reports](https://github.com/gosuda/bamTiScript/issues/315).
The proposed compiler changes below are separate from the test runner.

## Run the checks

Use the pinned Node.js 24.18.0 from the repository root. The
[runner](../../verification/regressions/emit.mjs) uses Node built-ins and
creates a fresh temporary directory for each test.

```sh
node verification/regressions/emit.mjs --reference
cargo build --locked --release -p bamts-cli
BAMTS="$PWD/target/release/bamts" node verification/regressions/emit.mjs
```

The first command runs 23 source programs directly in Node. The last runs
29 project builds and checks the emitted JavaScript against the same
expectations. Each compiler or Node invocation has a 30-second timeout.
A build failure leaves the corresponding runtime behavior unverified.
The runner requires an explicit mode and exits nonzero on a failed check.

## Implementation plan

### [#282](https://github.com/gosuda/bamTiScript/issues/282) Preserve optional chain references

[The transform](../../crates/bamts-compiler/src/emitter/transforms.rs)
checks a prefix and resumes at the root. Lower each optional boundary
separately. Save the value and retain the receiver for a call. Move
`delete` into the live branch and return `true` on a nullish path.

Extra temporaries keep the getter count at one. Check receiver identity,
skipped arguments and computed keys, and deletion without a getter read.
Compare ES2019 with ES2020.

### [#283](https://github.com/gosuda/bamTiScript/issues/283) Read once for `??=`

The current transform saves a member's base and key but can read the
member again. Reuse the nullish expression transform with a saved value
and a separate assignment target. One more temporary avoids repeated
accessor calls. Compare ES2020 with ES2021. A stateful getter must report
`1/1`. Count base, key, getter, setter and right-hand side evaluations
for both nullish values, zero, false and a nonzero number.

### [#284](https://github.com/gosuda/bamTiScript/issues/284) Bind helpers before printing

The CommonJS plan fixes the helper namespace at `tslib_1` and rewrites
printed lines. Reserve a name with `RequireNames` and bind only generated
calls. The generated alias can change when a source name collides.
Check isolated and combined collisions with both import and inline
helpers. Require one helper request only when `importHelpers` is on.

### [#285](https://github.com/gosuda/bamTiScript/issues/285) Preserve module names

The current conversion strips boundary quotes and escapes raw backslashes
again. Use [the string literal decoder](../../crates/bamts-compiler/src/literal.rs)
for the semantic value. Quote it once when printing a synthesized name.
Keep valid source literals when no rewrite is needed to avoid unrelated
output changes. Compare exact loader requests for plain, escaped and
quoted names across side-effect imports, named imports and re-exports.

For both CommonJS reports the test loader records the requested names
before resolution. It supplies local fixtures so filesystem normalization
cannot hide a changed name. This isolates the emitter from package lookup.

### [#286](https://github.com/gosuda/bamTiScript/issues/286) Align generated source map positions

[The printer](../../crates/bamts-compiler/src/emitter.rs) advances the
generated line on LF alone. Share the line break rules in
[SourceText](../../crates/bamts-compiler/src/source.rs) and carry CR state
across writes. Keep that state local to source map generation.

Locate `throw` independently in source and output. Compare the decoded
line and UTF-16 column on both sides for CR, LF, CRLF, U+2028, U+2029,
adjacent breaks and a supplementary character after a module prelude.
Add a Rust unit test for CRLF split across two writes. The CLI cannot
force that internal boundary.

These are focused checks. Follow the [workspace gates](../../CONTRIBUTING.md)
and [verification requirements](../explanation/verification.md) for
TypeScript 7.0.2 conformance and release evidence.
