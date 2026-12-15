import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import fs from "node:fs";
import { registerHooks } from "node:module";
import os from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const npmRoot = join(dirname(fileURLToPath(import.meta.url)), "..");
registerHooks({
  resolve(specifier, context, nextResolve) {
    if (specifier === "bamti-cli") {
      return {
        shortCircuit: true,
        url: pathToFileURL(join(npmRoot, "bamti-cli", "index.js")).href,
      };
    }
    return nextResolve(specifier, context);
  },
});

const { createSession } = await import("../bamti/internal/session.js");
const { API } = await import("typescript/unstable/sync");
export const pinnedAst = await import("typescript/unstable/ast");
const { visitEachChild } = await import("typescript/unstable/ast/visitor");

const worktreeRoot = join(npmRoot, "..");
const targetDir = process.env.CARGO_TARGET_DIR ?? join(worktreeRoot, "target");
const BINARY = join(targetDir, "debug", process.platform === "win32" ? "bamts.exe" : "bamts");

export const SOURCE = "const alpha = 1;";

export const RICH_SOURCE = [
  "/** Leading JSDoc. */",
  "// line comment",
  'const café = "𝒳y";',
  "function outer(count) {",
  "  if (count > 0) {",
  "    return café.length + count;",
  "  }",
  "  return 0;",
  "}",
  "outer(2);",
  "",
].join("\r\n");

export const NESTED_SOURCE = "function outer() {\n  if (0) {\n    this.length;\n  }\n}\n";

export const CLASS_SOURCE = "class C { #x; m() { this.#x; } }";

export const BROKEN_SOURCE = 'let text = "unterminated;\r\n';

function hashProjection(hash, value) {
  const json = JSON.stringify(value, function (key, item) {
    assert.ok(Object.is(this[key], item), "unexpected toJSON conversion");
    if (item === null || Array.isArray(item)) return item;
    if (typeof item === "object") {
      const prototype = Object.getPrototypeOf(item);
      assert.ok(prototype === Object.prototype || prototype === null, "expected a plain projection");
      const keys = Object.keys(item).sort((left, right) => (left < right ? -1 : left > right ? 1 : 0));
      assert.equal(keys.length, Reflect.ownKeys(item).length, "expected enumerable string keys");
      return Object.fromEntries(keys.map((name) => [name, item[name]]));
    }
    assert.ok(typeof item === "string" || typeof item === "boolean" || Number.isFinite(item), "expected a JSON scalar");
    return Object.is(item, -0) ? JSON.rawJSON("-0") : item;
  });
  hash.update(json).update("\n");
}

export function comparison(t, key) {
  assert.ok(typeof key === "string" && /^[a-z]+(?:-[a-z]+)*$/.test(key), "invalid comparison key");
  const actualHash = createHash("sha256");
  const expectedHash = createHash("sha256");
  let count = 0;
  let failed = false;
  t.after(() => {
    if (failed) return;
    assert.ok(count > 0, `no comparisons for ${key}`);
    const actualDigest = actualHash.digest("hex");
    const expectedDigest = expectedHash.digest("hex");
    assert.equal(actualDigest, expectedDigest);
    t.diagnostic(`comparison ${key} ${count} ${actualDigest} ${expectedDigest}`);
  });

  return function compare(actual, expected, message) {
    try {
      assert.deepStrictEqual(actual, expected, message);
      hashProjection(actualHash, actual);
      hashProjection(expectedHash, expected);
      count++;
    } catch (error) {
      failed = true;
      throw error;
    }
  };
}

export function pinnedRange(node, sf) {
  return { start: node.getStart(sf), end: node.end };
}

export function nonEmpty(collection, what) {
  assert.ok(collection.length > 0, `${what} is empty`);
  return collection;
}

export function pinnedPreorder(root, sf) {
  const preorder = [];
  const record = (node) => {
    if (node !== sf.endOfFileToken) {
      preorder.push(node);
    }
    return visitEachChild(node, record);
  };
  record(root);
  return nonEmpty(preorder, "pinned preorder");
}

export function pinnedRanges(preorder, sf) {
  return preorder.map((node) => pinnedRange(node, sf));
}

export function bamtiRanges(visited) {
  return nonEmpty(visited, "bamti nodes").map(({ range }) => ({ start: range.start, end: range.end }));
}

export function ancestorsOrSelf(node) {
  const chain = [];
  for (let current = node; current !== undefined; current = current.parent) {
    chain.push(current);
  }
  return chain;
}

export async function withSession(text, fn) {
  const session = createSession({ transportOptions: { binary: BINARY } });
  try {
    await session.open({ path: "a.ts", text, version: 1 });
    await fn(session);
  } finally {
    await session.dispose();
  }
}

export async function withPinnedSourceFile(text, fn) {
  const dir = fs.mkdtempSync(join(os.tmpdir(), "bamti-pinned-"));
  const file = join(dir, "a.ts");
  fs.writeFileSync(file, text);
  fs.writeFileSync(join(dir, "tsconfig.json"), JSON.stringify({ compilerOptions: {}, files: ["a.ts"] }));
  const api = new API({});
  const snap = api.updateSnapshot({ openProjects: [join(dir, "tsconfig.json")] });
  try {
    const project = snap.getProject(join(dir, "tsconfig.json"));
    assert.ok(project);
    const sf = project.program.getSourceFile(file);
    assert.ok(sf);
    await fn({ sf, file, program: project.program, preorder: pinnedPreorder(sf, sf) });
  } finally {
    snap.dispose();
    api.close();
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

const rangeKey = ({ start, end }) => `${start}:${end}`;

export function pairByUniqueRange(visited, preorder, sf) {
  const count = (keys) => keys.reduce((counts, key) => counts.set(key, (counts.get(key) ?? 0) + 1), new Map());
  const bamtiCounts = count(visited.map(({ range }) => rangeKey(range)));
  const pinnedCounts = count(preorder.map((node) => rangeKey(pinnedRange(node, sf))));
  const pairs = [];
  for (const pinned of preorder) {
    const key = rangeKey(pinnedRange(pinned, sf));
    if (pinnedCounts.get(key) === 1 && bamtiCounts.get(key) === 1) {
      pairs.push({ pinned, bamti: visited.find(({ range }) => rangeKey(range) === key) });
    }
  }
  return nonEmpty(pairs, "nodes with a range unique on both sides");
}

export async function withVisited(text, fn) {
  const visitor = await import("../bamti/unstable/ast/visitor.js");
  await withSession(text, async (session) => {
    await withPinnedSourceFile(text, async ({ sf, preorder }) => {
      const visited = await visitor.visitSourceFile(session, { path: "a.ts" });
      await fn({ session, sf, preorder, visited });
    });
  });
}
