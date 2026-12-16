import { resolve } from "node:path";
import test from "node:test";
import { comparison } from "./oracle-support.mjs";

const fsModule = await import("../bamti/unstable/fs.js");
const pinnedFs = await import("typescript/unstable/fs");
const byName = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

test("package shape: ./unstable/fs declares exactly one operation (bamti package.json, not an oracle comparison)", (t) => {
  const compare = comparison(t, "exports");
  compare(Object.keys(fsModule).sort(byName), ["osFileSystem"]);
});

test("fs.osFileSystem returns the frozen OS descriptor rooted at the resolved path", (t) => {
  const compare = comparison(t, "explicit-root");
  const root = resolve("fixtures", "virtual-root");
  const descriptor = fsModule.osFileSystem(root);
  compare(Object.keys(descriptor).sort(byName), ["kind", "root"]);
  compare(
    { kind: descriptor.kind, root: descriptor.root },
    { kind: "os", root },
  );
  compare(Object.isFrozen(descriptor), true);
});

test("fs.osFileSystem defaults its root to the process working directory", (t) => {
  const compare = comparison(t, "default-root");
  const descriptor = fsModule.osFileSystem();
  compare(
    { kind: descriptor.kind, root: descriptor.root },
    { kind: "os", root: resolve() },
  );
});

test("pinned counterpart note: typescript/unstable/fs exports only createVirtualFileSystem and fsCallbackNames; osFileSystem has no pinned counterpart, so its documented {kind, root} shape is asserted instead", (t) => {
  const compare = comparison(t, "pinned-exports");
  compare(Object.keys(pinnedFs).sort(byName), [
    "createVirtualFileSystem",
    "fsCallbackNames",
  ]);
});
