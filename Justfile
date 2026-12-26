set shell := ["bash", "-euo", "pipefail", "-c"]

host_triple := `rustc -vV | awk '/^host:/{print $2}'`
export PATH := env_var_or_default('HOME', '') + "/.nvm/versions/node/v24.18.0/bin:/opt/homebrew/opt/lld/bin:/opt/homebrew/opt/llvm/bin:" + env_var('PATH')
xcheck_targets := "aarch64-apple-darwin x86_64-apple-darwin x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu x86_64-pc-windows-msvc"

doctor:
    [[ "$(node -v)" == "v24.18.0" ]]
    [[ "$(rustc -V)" == "rustc 1.97.1 "* ]]
    [[ "$(racket --version)" == *" v9.2 "* ]]
    command -v ld.lld
    command -v llvm-readelf
    command -v lake
    command -v npm
    test -x formal/quint/node_modules/.bin/quint
    installed="$(rustup target list --installed)"; for target in {{xcheck_targets}}; do grep -qx "$target" <<< "$installed" || { echo "Missing Rust target: $target" >&2; exit 1; }; done
    printf '%s\n' 'DOCTOR PASS'

# The finish line: prints PRODUCT COMPLETE or a bounded failure summary.
gate-status:
    cargo run --locked -q -p bamts-verification --bin bamts-verification -- completion verify --root product

ci: ci-quality ci-npm ci-corpus ci-native-boundary xcheck portability-check
    printf '%s\n' 'LOCAL CI PASS'

ci-quality:
    cargo fmt --all --check
    cargo check --workspace --locked
    cargo clippy --workspace --all-targets --locked -- -D warnings
    cargo test --workspace --locked

# Every npm test except the two groups that need the assembled five-host release
# set: the staged leaf archives and the clean-consumer install. One machine cannot
# build all five leaves, so those run in ci-npm-release instead of being dropped.
ci-npm:
    npm ci
    node --test --test-skip-pattern='staged cli-|clean consumer' npm/test/*.test.mjs

# The whole npm suite. It needs every host's leaf archive in npm/dist, so it is the
# gate for the five-host install, not for a single machine.
ci-npm-release:
    npm ci
    node --test npm/test/*.test.mjs

ci-corpus:
    cargo test -p bamts-verification --test corpus_differential --locked -- --nocapture

# The cache ownership and publication tests, which the CI job "Windows native boundary"
# also runs. `cargo test --workspace` leaves the cache-guard feature off, so on a Windows host
# ci-quality never builds the Win32 module or its tests. On other hosts the feature
# compiles only the portable part of the module, which has no tests of its own.
ci-native-boundary:
    cargo test --locked -p bamts-native --features cache-guard

ci-accounting:
    cargo run --locked -p bamts-verification --bin ts_conformance -- sync --verify-pin --write-snapshot
    cargo run --locked -p bamts-verification --bin ts_conformance -- audit-ledger --require-complete

authority:
    cargo run --locked -p bamts-verification -- source fetch typescript-7-compiler --dest target/authority/typescript-7.0.2
    cargo run --locked -p bamts-verification -- source fetch typescript-primary-tests --dest target/authority/typescript-7.0.2-tests
    cargo run --locked -p bamts-verification -- source fetch test262 --dest target/authority/test262

ci-catalog: authority
    cargo run --locked -p bamts-verification --bin bamts-verification -- authority verify --release typescript-7.0.2
    cargo run --locked -p bamts-verification --bin bamts-verification -- catalog regenerate --release typescript-7.0.2 --check

ci-formal: ci-catalog
    cargo run --locked -p bamts-verification --bin bamts-verification -- formal audit --gates G1,G2,G5,G3,G4

ci-string-oracle:
    node npm/scripts/native-string-oracle.mjs

sweep catalog runner shards="32" jobs="10":
    #!/usr/bin/env bash
    set -euo pipefail
    test -z "$(git status --porcelain)" || { echo "sweep needs a clean tree"; exit 1; }
    cargo build --locked --release -p bamts-verification --bin bamts-verification --bin ts_lane_worker --bin runtime_lane_worker
    sha="$(git rev-parse HEAD)"
    run="local-${sha:0:12}"
    mkdir -p target/evidence-local/merged target/evidence-local/.sweep-tmp
    attempt="$(mktemp -d target/evidence-local/.sweep-tmp/sweep.XXXXXXXXXX)"
    out="$attempt/shards"
    mkdir "$out"
    trap 'rm -f "$out"/*.jsonl "$attempt/result.jsonl"; rmdir "$out" "$attempt"' EXIT
    export BAMTS_SUITE_COMPILER_ADAPTER=target/release/ts_lane_worker
    export BAMTS_SUITE_INTERPRETER_ADAPTER=target/release/runtime_lane_worker
    export BAMTS_SUITE_JIT_ADAPTER=target/release/runtime_lane_worker
    export BAMTS_SUITE_AOT_ADAPTER=target/release/runtime_lane_worker
    test -f verification/ts-suite/index.json || cargo run --locked -p bamts-verification --bin ts_conformance -- sync --verify-pin --write-snapshot
    seq 0 $(( {{shards}} - 1 )) | xargs -P {{jobs}} -I{} target/release/bamts-verification suite run \
      --catalog {{catalog}} --shard "{}/{{shards}}" --receipt "$out/{}.jsonl" \
      --runner {{runner}} --platform {{host_triple}} \
      --workflow Justfile --run-id "$run" --run-attempt 1 --source-sha "$sha" \
      --job sweep --host "$(uname -sm | tr ' ' '-')" \
      --runtime "node-v24.18.0;rust-$(rustc --version | tr ' ' '-')"
    merged="target/evidence-local/merged/{{catalog}}-{{runner}}-{{host_triple}}.jsonl"
    target/release/bamts-verification suite merge --catalog {{catalog}} --receipts "$out" --out "$attempt/result.jsonl"
    target/release/bamts-verification suite merge --catalog {{catalog}} --receipts "$out" --out "$attempt/result.jsonl" --check
    mv -f "$attempt/result.jsonl" "$merged"
    target/release/bamts-verification suite status --receipts target/evidence-local/merged --out target/evidence-local/status.md
    printf 'SWEEP PASS %s\n' "$merged"

# Counts by state, facet and failure family for one sweep. `receipt` defaults to
# the merged file `sweep` writes; pass another, such as a smoke shard, to read it.
status catalog runner receipt="" top="20":
    #!/usr/bin/env bash
    set -euo pipefail
    receipt="{{receipt}}"
    receipt="${receipt:-target/evidence-local/merged/{{catalog}}-{{runner}}-{{host_triple}}.jsonl}"
    cargo run --locked -q -p bamts-verification --bin bamts-verification -- suite families "$receipt" --top {{top}}

# The rows of one failure family, smallest input first. Family names come from `status`.
family-show family catalog="typescript-7.0.2" runner="compiler" receipt="":
    #!/usr/bin/env bash
    set -euo pipefail
    case "{{catalog}}" in
      typescript-7.0.2) root=target/authority/typescript-7.0.2-tests ;;
      test262) root=target/authority/test262 ;;
      *) echo "family-show: no authority tree is known for catalog {{catalog}}"; exit 1 ;;
    esac
    receipt="{{receipt}}"
    receipt="${receipt:-target/evidence-local/merged/{{catalog}}-{{runner}}-{{host_triple}}.jsonl}"
    cargo run --locked -q -p bamts-verification --bin bamts-verification -- suite families "$receipt" --family "{{family}}" --root "$root"

recount $family $catalog="typescript-7.0.2" $runner="compiler" $receipt="" $directory="":
    #!/usr/bin/env bash
    set -euo pipefail
    if [[ -n "$family" && -z "$directory" ]]; then
        selector=(--family "$family")
    elif [[ -z "$family" && -n "$directory" ]]; then
        selector=(--directory "$directory")
    else
        printf '%s\n' 'recount requires either a family or a directory' >&2
        exit 2
    fi
    receipt="${receipt:-target/evidence-local/merged/${catalog}-${runner}-{{host_triple}}.jsonl}"
    cargo build --locked --release -p bamts-verification --bin ts_lane_worker --bin runtime_lane_worker
    export BAMTS_SUITE_COMPILER_ADAPTER=target/release/ts_lane_worker
    export BAMTS_SUITE_INTERPRETER_ADAPTER=target/release/runtime_lane_worker
    export BAMTS_SUITE_JIT_ADAPTER=target/release/runtime_lane_worker
    export BAMTS_SUITE_AOT_ADAPTER=target/release/runtime_lane_worker
    cargo run --locked -q -p bamts-verification --bin bamts-verification -- suite recount --catalog "$catalog" --runner "$runner" --baseline "$receipt" "${selector[@]}" --fail-on-regression

# Rewrites target/evidence-local/status.md from every receipt in a directory (the merged
# ones `sweep` writes) and shows what changed since the previous report.
status-report receipts="target/evidence-local/merged" out="target/evidence-local/status.md":
    cargo run --locked -q -p bamts-verification --bin bamts-verification -- suite status --receipts {{receipts}} --out {{out}}

nightly: ci ci-accounting ci-formal
    just sweep typescript-7.0.2 compiler
    just sweep test262 interpreter
    just sweep test262 jit
    just sweep test262 aot
    printf '%s\n' 'NIGHTLY PASS'

# Deterministic receipt-aware TypeScript product release root.
#
# A receipt content-addresses the binary that measured it, so the process
# verifying a receipt has to resolve the same lane worker the process that
# wrote it resolved. That makes BAMTS_SUITE_COMPILER_ADAPTER load-bearing at
# verification time, not only at capture time: without it, `ledger rebuild`
# resolves the harness, the receipt names the worker, and every row is
# rejected as a stale candidate binding.
release-gate shards="32" jobs="10":
    #!/usr/bin/env bash
    set -euo pipefail
    if [[ -z "${BAMTS_RELEASE_RUN_ID:-}" ]]; then
        export BAMTS_RELEASE_RUN_ID="local-$(date +%Y%m%d%H%M%S)-$$"
    fi
    if [[ -z "${BAMTS_RELEASE_RUN_ATTEMPT:-}" ]]; then
        export BAMTS_RELEASE_RUN_ATTEMPT=1
    fi
    just ci
    just release-capture {{shards}} {{jobs}}

release-capture shards="32" jobs="10":
    #!/usr/bin/env bash
    set -euo pipefail
    test -z "$(git status --porcelain)" || { echo "release-gate needs a clean tree" >&2; exit 1; }
    if [[ -z "${BAMTS_RELEASE_RUN_ID:-}" || ! "${BAMTS_RELEASE_RUN_ID}" =~ ^[A-Za-z0-9_-]+$ ]]; then
        echo "missing or invalid BAMTS_RELEASE_RUN_ID" >&2
        exit 1
    fi
    if [[ -z "${BAMTS_RELEASE_RUN_ATTEMPT:-}" || ! "${BAMTS_RELEASE_RUN_ATTEMPT}" =~ ^[1-9][0-9]*$ ]]; then
        echo "expected a positive BAMTS_RELEASE_RUN_ATTEMPT" >&2
        exit 1
    fi
    for d in verification/receipts verification/evidence/pr-merged verification/evidence/nightly-merged verification/evidence/typescript-7.0.2; do
        test -z "$(ls -A "$d" 2>/dev/null)" || { echo "stale receipt set: $d" >&2; exit 1; }
    done
    cargo build --locked --release -p bamts-verification --bin bamts-verification --bin ts_lane_worker --bin runtime_lane_worker --bin ts_conformance
    verifier="target/release/bamts-verification"
    compiler_worker="target/release/ts_lane_worker"
    runtime_worker="target/release/runtime_lane_worker"
    conformance_tool="target/release/ts_conformance"
    for tool in "$verifier" "$compiler_worker" "$runtime_worker" "$conformance_tool"; do
        test -x "$tool" || { echo "missing release tool: $tool" >&2; exit 1; }
    done
    export BAMTS_SUITE_COMPILER_ADAPTER="$compiler_worker"
    export BAMTS_SUITE_INTERPRETER_ADAPTER="$runtime_worker"
    export BAMTS_SUITE_JIT_ADAPTER="$runtime_worker"
    export BAMTS_SUITE_AOT_ADAPTER="$runtime_worker"
    unset BAMTS_SUITE_LEAN_ADAPTER BAMTS_SUITE_QUINT_ADAPTER BAMTS_SUITE_REDEX_ADAPTER
    sha="$(git rev-parse HEAD)"
    host="{{host_triple}}"
    rust_version="$(rustc --version)"
    runtime_tag="node-v24.18.0;rust-${rust_version// /-}"
    attempt_root="verification/evidence/attempts/${sha}/${BAMTS_RELEASE_RUN_ID}/${BAMTS_RELEASE_RUN_ATTEMPT}"
    "$verifier" source fetch typescript-7-compiler --dest target/authority/typescript-7.0.2
    "$verifier" source fetch typescript-primary-tests --dest target/authority/typescript-7.0.2-tests
    "$verifier" source fetch test262 --dest target/authority/test262
    test -f verification/ts-suite/index.json || "$conformance_tool" sync --verify-pin --write-snapshot
    "$verifier" authority verify --release typescript-7.0.2
    "$verifier" catalog regenerate --release typescript-7.0.2 --check
    "$verifier" formal audit --gates G1,G2,G5,G3,G4
    suite_stage="$attempt_root/suites"
    rm -rf "$suite_stage"
    mkdir -p "$suite_stage"
    for pair in "typescript-7.0.2:compiler" "test262:interpreter" "test262:jit" "test262:aot"; do
        catalog="${pair%%:*}"
        runner="${pair##*:}"
        shard_dir="$suite_stage/${catalog}-${runner}-shards"
        merged_out="$suite_stage/${catalog}-${runner}-${host}.jsonl"
        mkdir -p "$shard_dir"
        seq 0 $(( {{shards}} - 1 )) | xargs -P {{jobs}} -I{} "$verifier" suite run \
          --catalog "$catalog" --shard "{}/{{shards}}" --receipt "$shard_dir/{}.jsonl" \
          --runner "$runner" --platform "$host" \
          --workflow Justfile --run-id "$BAMTS_RELEASE_RUN_ID" --run-attempt "$BAMTS_RELEASE_RUN_ATTEMPT" \
          --source-sha "$sha" --job sweep --host "$host" --runtime "$runtime_tag"
        "$verifier" suite merge --catalog "$catalog" --receipts "$shard_dir" --out "$merged_out"
        "$verifier" suite merge --catalog "$catalog" --receipts "$shard_dir" --out "$merged_out" --check
    done
    just release-stage "$sha" "$BAMTS_RELEASE_RUN_ID" "$BAMTS_RELEASE_RUN_ATTEMPT" "$host"
    printf '%s\n' 'RELEASE GATE PASS'

release-stage sha run_id run_attempt host="{{host_triple}}":
    #!/usr/bin/env bash
    set -euo pipefail
    attempt_root="verification/evidence/attempts/{{sha}}/{{run_id}}/{{run_attempt}}"
    suite_dir="$attempt_root/suites"
    formal_dir="$attempt_root/formal/streams"
    mkdir -p verification/evidence
    staging="$(mktemp -d verification/evidence/.release-staging.XXXXXXXXXX)"
    backup=""
    ledger_backup=""
    ledger_missing=0
    published=0
    cleanup() {
        status=$?
        rm -rf "$staging"
        if [[ $status -ne 0 ]]; then
            if [[ "$published" == "1" ]]; then
                rm -rf verification/evidence/release
            fi
            if [[ -n "$backup" && -d "$backup" ]]; then
                mv "$backup" verification/evidence/release
            fi
            if [[ -n "$ledger_backup" && -f "$ledger_backup" ]]; then
                mv "$ledger_backup" proof/completeness-ledger.json
            elif [[ "$ledger_missing" == "1" ]]; then
                rm -f proof/completeness-ledger.json
            fi
        fi
    }
    trap cleanup EXIT
    expected=(
        "$suite_dir/typescript-7.0.2-compiler-{{host}}.jsonl:sweep"
        "$suite_dir/test262-interpreter-{{host}}.jsonl:sweep"
        "$suite_dir/test262-jit-{{host}}.jsonl:sweep"
        "$suite_dir/test262-aot-{{host}}.jsonl:sweep"
        "$formal_dir/formal-lean-lean-{{host}}.jsonl:formal"
        "$formal_dir/formal-quint-quint-{{host}}.jsonl:formal"
        "$formal_dir/formal-redex-redex-{{host}}.jsonl:formal"
    )
    for source_dir in "$suite_dir" "$formal_dir"; do
        test -d "$source_dir" || { echo "missing release stream directory: $source_dir" >&2; exit 1; }
    done
    suite_count="$(find "$suite_dir" -maxdepth 1 -type f -name '*.jsonl' | wc -l | tr -d ' ')"
    formal_count="$(find "$formal_dir" -maxdepth 1 -type f -name '*.jsonl' | wc -l | tr -d ' ')"
    [[ "$suite_count" == "4" ]] || { echo "expected 4 suite streams in $suite_dir, found $suite_count" >&2; exit 1; }
    [[ "$formal_count" == "3" ]] || { echo "expected 3 formal streams in $formal_dir, found $formal_count" >&2; exit 1; }
    manifest_args=()
    for spec in "${expected[@]}"; do
        src="${spec%%:*}"
        expected_job="${spec##*:}"
        test -f "$src" || { echo "missing required release stream: $src" >&2; exit 1; }
        base="$(basename "$src")"
        cp "$src" "$staging/$base"
        manifest_args+=("$staging/$base:$expected_job")
    done
    node -e '
      const fs = require("node:fs");
      const [sha, runId, attempt, host, ...specs] = process.argv.slice(1);
      for (const spec of specs) {
        const splitAt = spec.lastIndexOf(":");
        const file = spec.slice(0, splitAt);
        const job = spec.slice(splitAt + 1);
        const first = fs.readFileSync(file, "utf8").split("\n")[0];
        const header = JSON.parse(first);
        const exec = header.execution || {};
        if (exec.workflow !== "Justfile" || exec.run_id !== runId || String(exec.run_attempt) !== attempt || exec.source_sha !== sha || exec.host !== host || exec.job !== job) {
          console.error(`mismatched execution binding in ${file}`);
          process.exit(1);
        }
      }
    ' "{{sha}}" "{{run_id}}" "{{run_attempt}}" "{{host}}" "${manifest_args[@]}"
    if [[ "${BAMTS_STAGE_INTERRUPT_TEST:-}" == "1" ]]; then
        exit 9
    fi
    staged_count="$(find "$staging" -maxdepth 1 -type f -name '*.jsonl' | wc -l | tr -d ' ')"
    [[ "$staged_count" == "7" ]] || { echo "expected 7 staged release streams, found $staged_count" >&2; exit 1; }
    if [[ -d verification/evidence/release ]]; then
        backup="verification/evidence/.release-backup.$$"
        rm -rf "$backup"
        mv verification/evidence/release "$backup"
    fi
    if [[ -f proof/completeness-ledger.json ]]; then
        ledger_backup="verification/evidence/.completeness-ledger.backup.$$"
        ledger_tmp="$ledger_backup.tmp"
        rm -f "$ledger_tmp" "$ledger_backup"
        if cp proof/completeness-ledger.json "$ledger_tmp" && mv "$ledger_tmp" "$ledger_backup"; then
            :
        else
            rm -f "$ledger_tmp" "$ledger_backup"
            ledger_backup=""
            echo "could not back up proof/completeness-ledger.json" >&2
            exit 1
        fi
    else
        ledger_missing=1
    fi
    mv "$staging" verification/evidence/release
    published=1
    verifier="target/release/bamts-verification"
    test -x "$verifier" || { echo "missing release verifier: $verifier" >&2; exit 1; }
    "$verifier" completion regenerate --check
    "$verifier" ledger rebuild --write
    "$verifier" completion verify --root product
    rm -rf "$backup"
    backup=""
    rm -f "$ledger_backup"
    ledger_backup=""

# Run one compiler conformance shard locally with the lane worker wired.
# The compiler runner ships no built-in adapter, so without
# BAMTS_SUITE_COMPILER_ADAPTER every cell records BLOCKING_FAIL carrying
# "no registered adapter" and the receipt measures nothing at all.
conformance-shard index count="4" catalog="typescript-7.0.2":
    cargo build --locked --release -p bamts-verification --bin ts_lane_worker
    receipt="target/evidence-local/{{catalog}}/{{index}}.jsonl" && mkdir -p "$(dirname "$receipt")" && BAMTS_SUITE_COMPILER_ADAPTER=target/release/ts_lane_worker cargo run --locked --release -p bamts-verification --bin bamts-verification -- suite run --catalog {{catalog}} --shard "{{index}}/{{count}}" --receipt "$receipt" --runner compiler --platform {{host_triple}} --workflow local --run-id local --run-attempt 1 --source-sha "$(git rev-parse HEAD)" --job conformance-shard --host "$(uname -sm | tr ' ' '-')" --runtime "node-v24.18.0;rust-$(rustc --version | tr ' ' '-')" && printf 'SHARD %s/%s RECEIPT %s\n' "{{index}}" "{{count}}" "$receipt"

# Check that the whole workspace, tests included, still builds for every host
# the product targets. This proves only that it compiles.
xcheck:
    for target in {{xcheck_targets}}; do cargo check --workspace --all-targets --locked --target "$target"; done
    printf '%s\n' 'XCHECK PASS'

# Fail when code outside bamts-platform reads /proc or /sys, or runs numactl or
# sysctl, so OS facts stay behind the platform crate. It is a tripwire for
# literals, not a proof: it misses a path built from parts or a command named by
# a variable. It uses grep because it exists on every host; an rg missing from
# PATH would make a ripgrep search print nothing and pass.
#
# A search that cannot see must not pass. BSD grep on macOS exits 1 for a missing
# directory, the same as "no match", so exit codes cannot tell. bamts-platform
# reads /proc and /sys by design, so a search that finds nothing there is blind.
portability-check:
    #!/usr/bin/env bash
    set -euo pipefail
    pattern='"/(proc|sys)/|Command::new\("(numactl|sysctl)"'
    status=0
    found="$(grep -rnE --include='*.rs' "$pattern" crates)" || status=$?
    if [[ $status -gt 1 ]]; then
        printf '%s\n' 'PORTABILITY ERROR: the search itself failed'
        exit 1
    fi
    if ! grep -q '^crates/bamts-platform/src/' <<<"$found"; then
        printf '%s\n' 'PORTABILITY ERROR: the search found nothing in bamts-platform, so it cannot be trusted'
        exit 1
    fi
    hits="$(grep -v '^crates/bamts-platform/src/' <<<"$found" || true)"
    if [[ -n "$hits" ]]; then
        printf '%s\n' "$hits"
        printf '%s\n' 'PORTABILITY FAIL'
        exit 1
    fi
    printf '%s\n' 'PORTABILITY PASS'
