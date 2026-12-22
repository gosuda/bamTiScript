# bamti-cli

`bamti-cli` provides the `bamts` command. At runtime its small JavaScript shim
selects an optional package for the current operating system and CPU, then starts
the native executable from that package. It does not use a postinstall script.

## Pre-release status

Version 0.1.0 is published on npm, but the platform artifact packages referenced
by its optional dependencies are unavailable. Build the CLI from source to use it
today. The JavaScript shim reports the missing package when an artifact is absent;
it does not fall back to an unrelated executable.

The package manifests reserve artifacts for Linux x64 and arm64, macOS x64 and
arm64, and Windows x64. These targets describe the planned package layout, not a
published support guarantee.

The package also defines this programmatic API:

```js
import { run } from "bamti-cli";

const exitCode = await run(["input.ts"]);
```

`run` cleans up the temporary executable when the child exits. It returns only
an exit code. Use `stdio: "pipe"` to discard output and supply EOF on stdin.

To manage a child yourself, call `acquireBinary()` and start the child with
the returned `path`. Call `release()` on the same object after the child
exits or if spawning fails. Repeated calls are safe. The existing
`resolveBinary()` API returns only a path and leaves cleanup to the caller.
