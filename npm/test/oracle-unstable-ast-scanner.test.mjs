import test from "node:test";
import { BROKEN_SOURCE, SOURCE, comparison, nonEmpty, pinnedAst, withPinnedSourceFile, withSession } from "./oracle-support.mjs";

const scanner = await import("../bamti/unstable/ast/scanner.js");
const pinnedScanner = await import("typescript/unstable/ast/scanner");

function pinnedTokens(sf) {
  const tokens = [];
  const lexer = pinnedScanner.createScanner(false, sf.languageVariant, sf.text);
  for (;;) {
    const kind = lexer.scan();
    tokens.push({ range: { start: lexer.getTokenStart(), end: lexer.getTokenEnd() }, text: lexer.getTokenText() });
    if (kind === pinnedAst.SyntaxKind.EndOfFile) {
      return nonEmpty(tokens, "pinned tokens");
    }
  }
}

test("package shape: the scanner subpath declares exactly one operation (bamti package.json, not an oracle comparison)", (t) => {
  const compare = comparison(t, "exports");
  compare(Object.keys(scanner).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)), ["scan"]);
});

for (const [key, name, text] of [
  ["variable", "a variable statement", SOURCE],
  ["unterminated", "an unterminated string", BROKEN_SOURCE],
]) {
  test(`scanner.scan token ranges and text equal pinned createScanner on ${name}`, async (t) => {
    const compare = comparison(t, key);
    await withSession(text, async (session) => {
      await withPinnedSourceFile(text, async ({ sf }) => {
        const scanned = await scanner.scan(session, { path: "a.ts" });
        compare(
          scanned.tokens.map(({ range, text: lexeme }) => ({ range, text: lexeme })),
          pinnedTokens(sf),
        );
      });
    });
  });
}
