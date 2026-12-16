# bamTiScript

Check TypeScript, run it, or compile it to a native executable.

bamTiScript is a clean-room TypeScript compiler and JavaScript runtime written in Rust. Its `bamts` command accepts familiar `tsc` options. The main difference is what you get back: compile one file with `--outDir` and you get a program you can run directly.

- **Status:** Pre-release. [TypeScript 7.0.2](package.json) is the reference for comparisons, not a claim of full compatibility.
- **Platform:** The [source build](#install) below targets Linux x64. The native executable runs without a separate Node.js installation.
- **Output:** Request [declarations or source maps](docs/reference/cli.md#output-options) to emit JavaScript instead of a native executable.

After [Install](#install) and [Quick start](#quick-start), run the same file two ways:

```bash
bamts --run --jit hello.ts
# hello from bamts
bamts --run --aot hello.ts
# hello from bamts
```

[Install](#install) · [Quick start](#quick-start) · [Features](#features) · [Usage](#usage) · [Configuration](#configuration) · [Development](#development) · [License](#license)

## Install

Download the source from [the repository](https://github.com/gosuda/bamTiScript) using Code > Download ZIP. Extract it and open Bash in the extracted directory on Linux x64. You need Cargo, the [pinned Rust toolchain](rust-toolchain.toml) and a C compiler driver. The linker uses `cc` unless you set `CC`.

```bash
cargo build --locked --release -p bamts-cli
export PATH="$PWD/target/release:$PATH"
bamts --version
```

`Version 7.0.2` identifies the TypeScript command-line target. The [workspace version](Cargo.toml) is separate. Keep this shell open for the examples.

Use the source build, not npm, for this guide. The published `bamti-cli` wrapper depends on a Linux x64 package that npm does not supply. In this checkout, [`bamti`](npm/bamti/package.json) declares a `tsc` command that runs through [`bamti-cli`](npm/bamti-cli/package.json). It requires a verified platform binary and does not fall back to the Node-API addon.

## Quick start

Create a file in a new directory, check it without writing output, then compile and run it:

```bash
demo=$(mktemp -d)
cd "$demo"
cat > hello.ts <<'EOF'
const message: string = "hello from bamts";
process.stdout.write(`${message}\n`);
EOF
bamts --ignoreConfig --noEmit --pretty false hello.ts
bamts --ignoreConfig hello.ts --outDir out
./out/hello
# hello from bamts
```

A successful check prints nothing. Compiling with `--outDir out` creates `out/hello`, not `out/hello.js`.

## Features

- Check a single file or a project and read [diagnostics](docs/reference/diagnostics.md) with UTF-16 source positions.
- Run a program with just-in-time compilation (`--jit`) or ahead-of-time compilation (`--aot`). The [execution engines](docs/explanation/architecture.md) share verified bytecode.
- Embed the compiler through the [Rust library](crates/bamts/src/lib.rs). The runtime implements a [subset of Node.js APIs](docs/explanation/architecture.md#5-host-capabilities-and-nodejs-interface).

## Usage

To generate JavaScript, declarations and a source map for the same file:

```bash
bamts --ignoreConfig hello.ts --declaration --sourceMap --outDir js
```

This writes `js/hello.js`, `js/hello.d.ts` and `js/hello.js.map`. It leaves `out/hello` in place.

### Commands and options

Run the project commands in a directory with a `tsconfig.json`. For `--build`, use a composite project.

| Task | Command |
|---|---|
| Show compiler options | `bamts --help` |
| Show execution options | `bamts --run --help` |
| Check the current project | `bamts --noEmit` |
| Compile a specific project | `bamts --project ./tsconfig.json` |
| Build project references | `bamts --build` |

The [CLI reference](docs/reference/cli.md) covers response files, unsupported options, exit codes and input limits.

## Configuration

Without explicit files, `bamts` looks for `tsconfig.json`. Use `bamts --init` to create one. It will not overwrite an existing file.

If you name a source file in a directory that already has `tsconfig.json`, the compiler reports `TS5112`. Use `--ignoreConfig` for a direct file check or `--project` to use the configuration. Project mode emits JavaScript rather than a native executable.

## Development

From the demo directory, run `cd -` to return to the repository root. Put [Node.js 24.18.0](crates/bamts-cli/tests/README.md) and npm on `PATH`, then install the locked TypeScript package and run the CLI tests:

```bash
npm ci
cargo test --locked -p bamts-cli
```

See [verification evidence](docs/explanation/verification.md) for what these checks establish. The [release runbook](docs/release/runbook.md) describes the additional evidence required for a stable release.

### Contributing

Read [CONTRIBUTING.md](CONTRIBUTING.md) for the required local checks and [continuous integration](docs/reference/ci.md) for the checks that run on a pull request. [Compiler rules](crates/bamts-compiler/RULES.md) and the [UTF-16 string design](docs/solutions/architecture-patterns/exact-ecmascript-utf16-strings.md) describe the contracts behind diagnostics and runtime strings.

## License

[MIT](LICENSE)
