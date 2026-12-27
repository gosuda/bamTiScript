import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { isAbsolute, join } from "node:path";
import { test } from "node:test";
import { pathToFileURL } from "node:url";

const binary = process.env.BAMTS;
if (!binary || !isAbsolute(binary)) {
  throw new Error("Run BAMTS=/absolute/path/to/bamts node verification/regressions/service.mjs");
}
const path = "main.ts";
const invalidParams = -32602;

function frame([method, params], index) {
  const body = Buffer.from(JSON.stringify({ jsonrpc: "2.0", id: index + 1, method, params }));
  return Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`), body]);
}

function frameLsp(message) {
  const body = Buffer.from(JSON.stringify(message));
  return Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`), body]);
}

function decodeLsp(bytes) {
  const list = [];
  const utf8 = new TextDecoder("utf-8", { fatal: true });
  while (bytes.length) {
    const end = bytes.indexOf("\r\n\r\n");
    assert.ok(end > 0, "missing LSP header");
    const header = bytes.subarray(0, end).toString("latin1");
    assert.match(header, /^Content-Length: [0-9]+$/i);
    const stop = end + 4 + Number(header.split(":")[1]);
    assert.ok(stop <= bytes.length, "short LSP body");
    list.push(JSON.parse(utf8.decode(bytes.subarray(end + 4, stop))));
    bytes = bytes.subarray(stop);
  }
  return list;
}

function decode(bytes) {
  const messages = new Map();
  const utf8 = new TextDecoder("utf-8", { fatal: true });
  while (bytes.length) {
    const end = bytes.indexOf("\r\n\r\n");
    assert.ok(end > 0, "missing response header");
    const header = bytes.subarray(0, end).toString("latin1");
    assert.match(header, /^Content-Length: [0-9]+$/i);
    const stop = end + 4 + Number(header.split(":")[1]);
    assert.ok(stop <= bytes.length, "short response body");
    const response = JSON.parse(utf8.decode(bytes.subarray(end + 4, stop)));
    assert.equal(response.jsonrpc, "2.0");
    assert.ok(!messages.has(response.id), "duplicate response ID");
    assert.notEqual("result" in response, "error" in response);
    messages.set(response.id, response);
    bytes = bytes.subarray(stop);
  }
  return messages;
}

function ok(response) {
  assert.ok("result" in response, JSON.stringify(response));
  return response.result;
}

function session(text, calls, { diskDep = false, async = false, config } = {}) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "bamts-service-")));
  try {
    if (diskDep) writeFileSync(join(root, "missing.ts"), "export const x = 1;");
    if (config) writeFileSync(join(root, "tsconfig.json"), JSON.stringify(config));
    const requests = [
      ["initialize", { root }],
      ["service/open", { path, text, version: 1, async }],
      ...calls,
    ];
    const run = spawnSync(binary, ["--api"], {
      cwd: root,
      input: Buffer.concat(requests.map(frame)),
      timeout: 15_000,
      killSignal: "SIGKILL",
      maxBuffer: 4 * 1024 * 1024,
    });
    if (run.error) throw run.error;
    assert.equal(run.status, 0, run.stderr.toString("utf8"));
    const responses = decode(run.stdout);
    assert.equal(responses.size, requests.length);
    const replies = requests.map(([method], index) => {
      assert.ok(responses.has(index + 1), `missing ${method} reply`);
      return responses.get(index + 1);
    });
    assert.equal(ok(replies[0]).root, root);
    const document = ok(replies[1]);
    assert.equal(document.path, join(root, path));
    assert.equal(document.version, 1);
    assert.equal(document.open, true);
    const results = replies.slice(2);
    for (const [index, [method]] of calls.entries()) {
      if (method === "service/rename" && "result" in results[index]) {
        for (const edit of results[index].result.edits) assert.equal(edit.path, document.path);
      }
    }
    return results;
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

function rename(text, position, newName) {
  const [reply] = session(text, [["service/rename", { path, position, newName }]]);
  return reply;
}

function applyEdits(text, reply) {
  let end = text.length;
  let suffix = "";
  const { edits } = ok(reply);
  for (const edit of edits.toSorted((a, b) => b.range.start - a.range.start)) {
    const { range, replacement } = edit;
    const { start, end: stop } = range;
    assert.ok(Number.isSafeInteger(start) && Number.isSafeInteger(stop));
    assert.ok(0 <= start && start <= stop && stop <= end, "invalid or overlapping edits");
    assert.equal(typeof replacement, "string");
    suffix = replacement + text.slice(stop, end) + suffix;
    end = start;
  }
  return text.slice(0, end) + suffix;
}

test("#287 reject nested capture at declaration and use, including reverse capture", () => {
  const direct = "const outer = 1; { const replacement = 2; outer; }";
  const reverse = "const replacement = 1; { const outer = 2; replacement; outer; }";
  for (const text of [direct, reverse]) {
    for (const position of [text.indexOf("outer"), text.lastIndexOf("outer")]) {
      const reply = rename(text, position, "replacement");
      assert.equal(reply.error?.code, invalidParams, JSON.stringify(reply));
    }
  }
});

test("#287 allow unrelated shadowing and recheck the edited references", () => {
  const text = "const outer = 1; { const replacement = 2; replacement; } outer;";
  const edited = applyEdits(text, rename(text, 6, "replacement"));
  assert.equal(edited, text.replaceAll("outer", "replacement"));
  const [inner, outer] = session(edited, [
    ["service/definition", { path, position: edited.indexOf("replacement;") }],
    ["service/definition", { path, position: edited.lastIndexOf("replacement;") }],
  ]);
  assert.equal(ok(inner).range.start, edited.indexOf("replacement = 2"));
  assert.equal(ok(outer).range.start, edited.indexOf("replacement = 1"));
});

test("#288 keep object keys when renaming a binding with multiple shorthand uses", () => {
  const text = 'const tag = "😀"; const value = 1; const a = { value }; const b = { value }; value; a.value;';
  const edited = applyEdits(text, rename(text, text.indexOf("value"), "result"));
  const expected = text.replace("const value", "const result")
    .replaceAll("{ value }", "{ value: result }")
    .replace("; value;", "; result;");
  assert.equal(edited.replaceAll(/\{\s*value\s*:\s*result\s*\}/g, "{ value: result }"), expected);
  const [diagnostics, definition] = session(edited, [
    ["service/diagnostics", { path }],
    ["service/definition", { path, position: edited.lastIndexOf("result") }],
  ]);
  assert.deepEqual(ok(diagnostics).filter(d => d.severity === "error"), []);
  assert.equal(ok(definition).range.start, edited.indexOf("result"));
});

test("#288 keep the binding when renaming a shorthand property", () => {
  const text = "const value = 1; const a = { value }; a.value;";
  const edited = applyEdits(text, rename(text, text.lastIndexOf("value"), "result"));
  assert.match(edited, /^const value = 1; const a = \{\s*result\s*:\s*value\s*\}; a\.result;$/);
});

const importer = 'import { x } from "./missing.js";';

function missingRanges(reply) {
  const diagnostics = ok(reply);
  for (const diagnostic of diagnostics) assert.equal(typeof diagnostic.code, "string");
  return diagnostics.filter(d => d.code === "2307").map(d => d.range);
}

function literalRange(text) {
  return { start: text.indexOf('"'), end: text.lastIndexOf('"') + 1 };
}

for (const async of [false, true]) {
  const query = ["service/diagnostics", { path, async }];
  test(`#289 resolve imports from the initialized root (async=${async})`, () => {
    const [present] = session(importer, [query], { diskDep: true, async });
    const [missing] = session(importer, [query], { async });
    assert.deepEqual(missingRanges(present), []);
    assert.deepEqual(missingRanges(missing), [literalRange(importer)]);
  });
}

test("#289 respect the root's NodeNext mode for extensionless imports", () => {
  const text = 'import { x } from "./missing";';
  const calls = [["service/diagnostics", { path }]];
  const config = { compilerOptions: { moduleResolution: "nodenext" } };
  const [plain] = session(text, calls, { diskDep: true });
  const [configured] = session(text, calls, { diskDep: true, config });
  assert.deepEqual(missingRanges(plain), []);
  assert.deepEqual(missingRanges(configured), [literalRange(text)]);
});

test("#290 refresh the importer after an unsaved dependency opens and closes", () => {
  const query = ["service/diagnostics", { path }];
  const [before, opened, during, closed, after, snapshot] = session(importer, [
    query,
    ["service/open", { path: "missing.ts", text: "export const x = 1;", version: 1 }],
    query,
    ["service/close", { path: "missing.ts" }],
    query,
    ["service/snapshot", {}],
  ]);
  assert.equal(ok(opened).open, true);
  assert.equal(ok(closed).closed, true);
  const documents = ok(snapshot).documents;
  assert.equal(documents.length, 1);
  assert.equal(documents[0].version, 1);
  assert.equal(documents[0].open, true);
  const missing = [literalRange(importer)];
  assert.deepEqual([before, during, after].map(missingRanges), [missing, [], missing]);
});

for (const method of ["ast/utils/narrowestContaining", "ast/range"]) {
  test(`#291 ${method} rejects a split UTF-16 pair and preserves EOF behavior`, () => {
    const text = 'const s = "😀";';
    const [left, middle, right, eof, past, control] = session(text, [
      ...[11, 12, 13, text.length, text.length + 1].map(position => [method, { path, position }]),
      ["service/quickInfo", { path, position: 12 }],
    ]);
    for (const [reply, position] of [[left, 11], [right, 13]]) {
      const result = ok(reply);
      const range = method === "ast/range" ? result : result.range;
      assert.ok(range.start <= position && position < range.end);
    }
    assert.equal(control.error?.code, invalidParams);
    if (method === "ast/range") assert.equal(eof.error?.code, invalidParams);
    else assert.equal(ok(eof), null);
    assert.equal(middle.error?.code, invalidParams, JSON.stringify(middle));
    assert.equal(past.error?.code, invalidParams, JSON.stringify(past));
  });
}

function completions(text) {
  const [reply] = session(text, [["service/completions", { path, position: text.length }]]);
  return ok(reply);
}

for (const [context, source] of [
  ["disjoint union", "declare const u: {a:number} | {b:string}; u."],
  ["empty record", "const u = {}; u."],
  ["private members only", "class C { private hidden = 1; } const u = new C(); u."],
]) {
  test(`#292 keep lexical names out of member completions for ${context}`, () => {
    const result = completions("const globalOnly = 1; " + source);
    assert.deepEqual(result, []);
  });
}

test("#292 preserve common members, prefix ranges and lexical names", () => {
  const text = "declare const u: {abc:number; c:string} | {abc:number; c:boolean}; u.ab";
  const items = completions(text);
  assert.deepEqual(items.map(item => item.name), ["abc"]);
  assert.deepEqual(items[0].replacement, { start: text.length - 2, end: text.length });
  assert.ok(completions("const globalOnly = 1; glo").some(item => item.name === "globalOnly"));
});

test("LSP 3.17 pull diagnostics unchanged resultId, token-aware signatureHelp, and reverse-ordered rename", () => {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "bamts-lsp-hardening-")));
  try {
    const file = join(root, "main.ts");
    const uri = pathToFileURL(file).href;
    const text = [
      "function greet<T>(label: string, count: number): string {",
      "  const value = label;",
      "  return value.repeat(count);",
      "}",
      'greet<Map<string, number>>("a,b)c", 2);',
      "function tri(x: boolean, y: boolean, z: number): number { return z; }",
      "const a = 1, b = 2, c = 3, d = 4;",
      "tri(a < b, c > d, 9);",
      "",
    ].join("\n");
    writeFileSync(file, text);

    const runMessages = (msgs) => {
      const run = spawnSync(binary, ["--lsp"], {
        cwd: root,
        input: Buffer.concat(msgs.map(frameLsp)),
        timeout: 15_000,
        killSignal: "SIGKILL",
        maxBuffer: 4 * 1024 * 1024,
      });
      if (run.error) throw run.error;
      assert.equal(run.status, 0, run.stderr.toString("utf8"));
      return decodeLsp(run.stdout);
    };

    const responses = runMessages([
      {
        jsonrpc: "2.0",
        id: 1,
        method: "initialize",
        params: { processId: null, rootUri: pathToFileURL(root).href, capabilities: {} },
      },
      { jsonrpc: "2.0", method: "initialized", params: {} },
      {
        jsonrpc: "2.0",
        method: "textDocument/didOpen",
        params: { textDocument: { uri, languageId: "typescript", version: 1, text } },
      },
      {
        jsonrpc: "2.0",
        id: 2,
        method: "textDocument/diagnostic",
        params: { textDocument: { uri } },
      },
      {
        jsonrpc: "2.0",
        id: 3,
        method: "textDocument/signatureHelp",
        params: { textDocument: { uri }, position: { line: 4, character: 36 } },
      },
      {
        jsonrpc: "2.0",
        id: 4,
        method: "textDocument/rename",
        params: { textDocument: { uri }, position: { line: 1, character: 9 }, newName: "renamed" },
      },
      {
        jsonrpc: "2.0",
        id: 5,
        method: "textDocument/signatureHelp",
        params: { textDocument: { uri }, position: { line: 7, character: 18 } },
      },
      { jsonrpc: "2.0", id: 6, method: "shutdown", params: null },
      { jsonrpc: "2.0", method: "exit", params: null },
    ]);

    const diagResp = responses.find((m) => m.id === 2);
    assert.equal(diagResp?.result?.kind, "full");
    assert.equal(typeof diagResp?.result?.resultId, "string");

    const unchangedResponses = runMessages([
      {
        jsonrpc: "2.0",
        id: 1,
        method: "initialize",
        params: { processId: null, rootUri: pathToFileURL(root).href, capabilities: {} },
      },
      { jsonrpc: "2.0", method: "initialized", params: {} },
      {
        jsonrpc: "2.0",
        method: "textDocument/didOpen",
        params: { textDocument: { uri, languageId: "typescript", version: 1, text } },
      },
      {
        jsonrpc: "2.0",
        id: 2,
        method: "textDocument/diagnostic",
        params: { textDocument: { uri }, previousResultId: diagResp.result.resultId },
      },
      { jsonrpc: "2.0", id: 3, method: "shutdown", params: null },
      { jsonrpc: "2.0", method: "exit", params: null },
    ]);
    const unchanged = unchangedResponses.find((m) => m.id === 2);
    assert.equal(unchanged?.result?.kind, "unchanged");
    assert.equal(unchanged?.result?.resultId, diagResp.result.resultId);

    const sigResp = responses.find((m) => m.id === 3);
    assert.equal(sigResp?.result?.activeParameter, 1);
    const relSigResp = responses.find((m) => m.id === 5);
    assert.equal(relSigResp?.result?.activeParameter, 2);

    const renameResp = responses.find((m) => m.id === 4);
    const edits = renameResp?.result?.changes?.[uri] ?? [];
    assert.ok(edits.length >= 2);
    assert.ok(
      edits[0].range.start.line > edits[1].range.start.line ||
        (edits[0].range.start.line === edits[1].range.start.line &&
          edits[0].range.start.character > edits[1].range.start.character),
    );
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
