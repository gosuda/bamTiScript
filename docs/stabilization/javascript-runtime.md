# JavaScript runtime regression checks

Eight [fixtures](../../verification/regressions/runtime.mjs) capture behavior that applications can observe. The issues link to the source paths that motivate each change. Implement each change separately in `crates/bamts-runtime/src`. The runner leaves production code and the release gates unchanged.

## Run the checks

Use Linux and the repository's Node.js 24.18.0 reference. Run each mode from the workspace root. The native modes require a local build. AOT also requires the [host linker](../../CONTRIBUTING.md#native-linker).

```sh
node verification/regressions/runtime.mjs node
cargo build --locked --release -p bamts-cli
export BAMTS="$PWD/target/release/bamts"
node verification/regressions/runtime.mjs jit
node verification/regressions/runtime.mjs aot
```

Each mode compares a fresh process against the same fixed bytes. A case requires exit status zero and an exact stdout match. The runner reports stderr separately because the CLI can emit type diagnostics while running a program. It sets `TZ` per case and removes the temporary project and cache after each test.

Node mode checks the reference only. Confirm failures in the selected [execution mode](../reference/cli.md) and in interpreter tests before changing the runtime. A timeout, build error or unsupported timezone needs separate diagnosis. These checks do not establish [release readiness](../explanation/verification.md).

## Operators and indexed reads

### [#293](https://github.com/gosuda/bamTiScript/issues/293) Loose equality

In `Machine::abstract_equal`, return the strict comparison result for operands of the same ECMAScript type. A raw storage tag cannot distinguish all language types. Treat both number representations as numbers and compare flat strings and ropes by value.

The fixture separates two numeric strings and two arrays while retaining mixed numeric conversion and identity. Also test `!=` directly, signed zero, NaN and objects whose coercion hooks throw. Comparing distinct objects must leave those hooks untouched.

### [#294](https://github.com/gosuda/bamTiScript/issues/294) Prototype traversal

In `ordinary_has_instance`, fetch the first prototype before testing for a match. Keep the observable prototype operation on each step. Reading a cached chain could skip proxy traps or their exceptions.

The fixture expects both prototype operands to fail and an instance to pass. Add cases for a null prototype, a throwing proxy, a bound constructor and custom `Symbol.hasInstance` dispatch.

### [#295](https://github.com/gosuda/bamTiScript/issues/295) Typed array construction

For array-like inputs, capture length once and finish each index before reading the next. The constructor converts and stores each value. `TypedArray.from` maps first when requested. Iterables still require collection before mapping. Pass the captured iterator method to that path to avoid a second getter call.

The fixture checks that each mutation changes the second element to 9 and each iterator getter runs once. Add an abrupt conversion at index zero and assert that the index-one getter never runs.

## JSON conversion

### [#296](https://github.com/gosuda/bamTiScript/issues/296) Replacer keys

Carry `EcmaString` keys through ordered deduplication and property lookup. Lossy UTF-8 conversion merges a lone surrogate with U+FFFD. Keep numeric formatting separate and use observable string conversion for boxed entries.

Check the escaped high surrogate and U+FFFD as distinct properties. Repeat with a lone low surrogate, a valid pair, duplicates and reversed key order.

### [#297](https://github.com/gosuda/bamTiScript/issues/297) Arrays behind proxies

Use `array::is_array` in the serializer, replacer and reviver. It follows proxy targets without cloning the element vector. Read length and properties through the original object so traps remain observable.

Verify that a sparse array emits `null` for a hole, a proxied list selects only `b`, and the reviver visits index zero. Add nested proxies and require a revoked proxy to throw `TypeError`.

### [#298](https://github.com/gosuda/bamTiScript/issues/298) Boxed values

In `Serializer::property`, inspect the result after `toJSON` and the replacer. Convert Number and String objects through their hooks. Extract Boolean and BigInt primitives directly. Keep Symbol objects intact so enumerable properties survive.

The fixture checks both hook results and the symbol object's field. Verify callback order and thrown conversions. Preserve the BigInt error and the omission of primitive symbols in objects.

## Local dates

### [#299](https://github.com/gosuda/bamTiScript/issues/299) POSIX offset signs

End the standard abbreviation at the first digit or sign. Pass the complete offset to `parse_posix_offset`. Keep ISO offsets separate because the sign conventions differ.

At the epoch, `KST-9` must produce offset −540 minutes, hour 9 and day 1. Use `ControlledHost` to compare with `+09:00`. Cover fractional offsets and daylight transitions.

### [#300](https://github.com/gosuda/bamTiScript/issues/300) Invalid dates

For year setters that recover from NaN, start with zero as local calendar fields. Converting the epoch instant first can move the date into December of the previous year. Keep the existing local conversion for valid inputs and convert the final local result to UTC once.

Under `EST5`, both local setters must give January 1, 2024 at 05:00 UTC. The UTC setter must give midnight. Repeat under UTC and a positive offset, with explicit month and day. Check that unrelated setters leave invalid dates invalid.
