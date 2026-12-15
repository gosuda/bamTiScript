import test from "node:test";
import {
  CLASS_SOURCE,
  NESTED_SOURCE,
  bamtiRanges,
  comparison,
  pairByUniqueRange,
  pinnedPreorder,
  pinnedRanges,
  withVisited,
} from "./oracle-support.mjs";

const visitor = await import("../bamti/unstable/ast/visitor.js");

test("package shape: the visitor subpath declares exactly two operations (bamti package.json, not an oracle comparison)", (t) => {
  const compare = comparison(t, "exports");
  compare(Object.keys(visitor).sort(), ["visitNode", "visitSourceFile"]);
});

for (const [name, text, sourceKey, subtreeKey] of [
  ["a nested if block, a function name, and a member name", NESTED_SOURCE, "source-nested", "subtree-nested"],
  ["a class name, a private field, a method name, and a private member access", CLASS_SOURCE, "source-class", "subtree-class"],
]) {
  test(`visitor.visitSourceFile range order equals pinned visitEachChild preorder on ${name}`, async (t) => {
    const compare = comparison(t, sourceKey);
    await withVisited(text, async ({ sf, preorder, visited }) => {
      compare(bamtiRanges(visited), pinnedRanges(preorder, sf));
    });
  });

  test(`visitor.visitNode range order equals pinned visitEachChild subtree preorder on ${name}`, async (t) => {
    const compare = comparison(t, subtreeKey);
    await withVisited(text, async ({ session, sf, preorder, visited }) => {
      for (const { pinned, bamti } of pairByUniqueRange(visited, preorder, sf)) {
        const subtree = await visitor.visitNode(session, { path: "a.ts", nodeId: bamti.id });
        compare(bamtiRanges(subtree), pinnedRanges(pinnedPreorder(pinned, sf), sf));
      }
    });
  });
}
