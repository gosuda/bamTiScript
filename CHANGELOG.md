# Changelog

This file records in-progress, evidence-backed changes only. It claims no release: no
version has shipped, and no tag or stable package exists while any gate in
`.outline/GATES.md` is open. Release notes remain a downstream F3.2 deliverable per
`docs/release/runbook.md`.

## Unreleased — in progress

### Changed

- `Array.prototype` search, join, slice, copy, fill, reverse, and sort methods
  now take direct slice fast paths when the receiver's `ArrayElementKind` is
  `Int32` or `Number`, preserving cooperative fuel, cancellation, and coercion
  ordering while falling back whenever user conversions mutate the receiver.
  Array-producing and full-overwrite builtins (`slice`, `splice`, `map`,
  `toReversed`, `toSorted`, `toSpliced`, `with`, `sort`, full-range `fill`,
  `Array.of`, `Array.from`, and `Array.fromAsync`) recompute the resulting
  element kind so dense numeric outputs stay eligible for speculative numeric
  indexing under `--jit`.
- Directory recount reruns every baseline PASS row under the selected case
  directory, without a sample limit. Family recount keeps its passing guard
  sample. Run `just recount '' CATALOG RUNNER '' DIRECTORY`; an empty
  receipt defaults from the catalog and runner. `suite recount --limit` caps
  the printed rows in both modes.
- Symbol comparison reports empty expected or actual names and source-line
  versus symbol-row mismatches separately. Ordinary name mismatches keep
  their existing family.
- Property definition and reference navigation now uses the same property
  identities as rename. Package API and LSP results keep unrelated objects
  separate, and LSP reference filtering respects declaration locations.
- API startup now duplicates inherited standard input instead of reopening
  `/dev/stdin`. Node-spawned socket input works with the existing reader
  cancellation and shutdown path.
- Child processes that bamts runs (the C toolchain probe, the linker, an AOT
  image, and `taskkill` on Windows) get no standard input, and `taskkill`
  output no longer reaches standard output. Under `--api` on Windows, AOT
  execution and its cancellation no longer hang while the client keeps the
  protocol stream open.

- `bamts-verification completion verify` takes exactly one of `--leaf`,
  `--cluster`, or `--root` and reads measured rows from
  `proof/completeness-ledger.json`. The aspect, track, and wave scopes, the
  `leaf-evidence`, `completion evidence`, `toolchain`, and `perf` commands, the
  Markdown gate ledgers, the target-cell records, and the weekly audit workflow
  are removed. The ledger and `verification/evidence/` are ignored build
  outputs; `just release-gate` regenerates them at HEAD:

  ```bash
  cargo run -p bamts-verification -- completion verify --root product
  cargo run -p bamts-verification -- ledger rebuild --write
  ```

- `CHANGELOG.md`: created under F3.1 as an in-progress evidence record. The runbook
  previously forbade an authored root changelog; that clause is updated to require
  this file carry in-progress entries only, so no line here asserts a release.

- Interface binding now records additive metadata for the identity and
  overload work ahead: per-member declaration occurrences, signature
  parameter symbols, call-candidate order, and written return-type
  provenance, plus a purity-guarded overload-signature view. Parameter
  labels and declared returns now participate in signature identity, so
  `(a: string)` and `(b: string)` spellings intern distinctly. No consumer
  reads the new surfaces yet; rendered output and relation checks are
  unchanged.
- Static global and module-export names are interned when a program loads,
  including dynamic module installs. Constant-string property keys reachable
  through single-write `LoadConst`/`Move`/`ToPropertyKey` chains are interned
  at load; dynamic or reassigned keys keep access-time interning.
  `bamts_bytecode::Instruction::visit_writes` is now public so the runtime can
  count register writes; nothing was removed or changed.
- Array element storage records a monotone element kind (`Int32`, `Number`,
  `Any`) beside the elements. A store of a non-number, a hole or a deletion
  widens the kind, and replacing a whole element vector recomputes it. The
  kind is internal; a later array fast path reads it.
- A string concatenation of 32 or more UTF-16 units builds a rope node that
  keeps its halves, and a reader flattens it on first use. A rope node is
  charged a constant. Room for the flat text is required when the rope is
  made, and the flat size is charged when the rope is flattened, so a long
  append chain stays inside the default heap limit.
- A collection hands the heap slots it vacates to later allocations, so an
  allocate-and-drop loop no longer grows the heap. `Limits` gains
  `collect_every_allocation`, a stress option that requests a collection
  after every allocation and runs it at the next safe point. Stress runs
  found three places where a Promise, an activation record or a module
  evaluation pair lived only in a Rust local across a safe point; each is
  rooted now.
- Under `--jit`, a function invoked often enough is recompiled with a
  speculative lowering. The interpreter records which operand types each
  `Binary`, `Unary` and indexed-read instruction saw. The optimized code
  checks them in registers and lowers numeric `Binary` and `Unary` (`void`,
  `+`, `-`, `~`, `!`, and primitive `ToPropertyKey`) operations to 32-bit
  integer or `f64` operations inline. A failed check returns the new trap
  `TRAP_SPECULATION`, adds the operand types to the profile and resumes the
  same activation in the interpreter at that instruction, with no visible
  effect from the failed attempt. A unit that fails eight times stays in
  baseline code. Indexed reads and in-bounds numeric indexed writes of arrays
  that hold only numbers use the new helpers `bamts_array_get_number` and
  `bamts_array_set_number`. AOT images never promote.
- Collections are generational. A slot a collection keeps becomes old, and a
  write barrier in the new `Heap` type remembers each old slot written
  afterwards. A scheduled collection is minor: it traces the slots allocated
  since the last collection and the remembered old slots, and sweeps only the
  young ones. Every eighth collection is major, as is one after a minor
  collection that freed under a quarter of the young slots and any collection
  once the heap passes half of its limits. Weak references, weak collections
  and finalization cells are processed only in a major collection; a minor
  collection keeps every weak target it reaches. A collection also waits for
  8,192 live slots or 1 MiB of growth before the next one runs, which removed
  a case where a program with few live objects collected every few
  allocations.
- Removed the empty Cargo feature `bamts-runtime/aot-main`. The runtime native
  engine and `run_linked_program` are unconditional with no replacement
  feature; the concrete AOT `main` stays in `bamts-node` behind its own
  `aot-main` feature.
- Removed `bamts_runtime::run_with_telemetry` and `RunTelemetry`; call
  `bamts_runtime::run` for the same outcome. Peak RSS stays available where
  it is consumed, via `bamts_platform::peak_memory_bytes`.
- Removed the `bamts_compiler::lower::{ExecutableModuleProvenance,
  ExecutableProgram, ProgramLowerError, ProgramLowerErrorKind,
  ProgramLowerPhase, lower_program}` re-exports; use
  `bamts_compiler::program::{...}` for the same items.

### Known incomplete

- F3.2 (final TypeScript-product release gate and tag evidence) is blocked: the
  authenticated evidence authority is unavailable.
- Completion roots (`authority`, `compiler`, `package`, `runtime`, `native`,
  `product`) exit 1 until receipt-backed obligations are proven.
