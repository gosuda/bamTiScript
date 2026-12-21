# Editor service regression plan

Run the [service probes](../../verification/regressions/service.mjs) from
the repository root on Linux with Node 24 and the pinned Rust toolchain.

```sh
cargo build --locked -p bamts-cli
BAMTS="$PWD/target/debug/bamts" node verification/regressions/service.mjs
```

Each case sends framed requests to a fresh `bamts --api` process. The
assertions describe the proposed behavior, so an affected build can fail.
Inspect setup, framing and process errors separately from assertion failures.
These opt-in checks cover editor behavior only. See the
[verification guide](../explanation/verification.md) for release requirements.

## Renames

- [#287](https://github.com/gosuda/bamTiScript/issues/287) checks both
  directions of capture. In `ServiceState::rename`, resolve the proposed
  binding at each affected use before building edits. Include existing uses
  of the destination name. This costs more than checking one scope, but
  keeps unrelated shadowing legal. Reject capture from either cursor and
  recheck the definitions after a legal rename.
- [#288](https://github.com/gosuda/bamTiScript/issues/288) checks object
  shorthand. Use the existing property anchors to distinguish key edits
  from value edits. Expansion adds text only at shorthand sites. Apply the
  edits in reverse UTF-16 order, reparse, and check diagnostics and binding
  identity. The inverse operation must preserve the local name.

## Relative imports

- [#289](https://github.com/gosuda/bamTiScript/issues/289) enables resolution
  before sharing the initialized service with the async adapter. Configure
  the canonical root once per session. Keep unrooted library construction
  available to avoid extra file reads for those callers. Compare TS2307
  ranges in empty and populated roots. Check the fallback and NodeNext
  rules for extensionless imports.
- [#290](https://github.com/gosuda/bamTiScript/issues/290) depends on #289
  for API coverage. Resolve against open documents first. Track missing
  paths as well as resolved dependencies so a change can refresh diagnostics
  without reparsing the importer. This adds dependency bookkeeping. The
  probe checks TS2307 before opening an unsaved file, while it is open,
  and after close. Add Rust tests for disk creation and deletion, open
  buffers over disk, unrelated snapshots and frozen snapshot retention.

## Positions and completions

- [#291](https://github.com/gosuda/bamTiScript/issues/291) uses
  `SourceText::utf16_to_byte` before each document-backed AST search.
  The extra lookup keeps document validation out of pathless range math.
  Check both sides of an emoji, the split pair, EOF and out-of-bounds
  input. Preserve the two methods' different EOF results.
- [#292](https://github.com/gosuda/bamTiScript/issues/292) distinguishes
  absent receiver information from a known empty member set. Carry that
  distinction through member enumeration so lexical fallback stays
  available for ordinary identifiers. Check disjoint and overlapping
  unions, an empty record, private members, prefix filtering and the
  replacement span.
