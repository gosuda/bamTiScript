import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { accessSync, constants, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { SourceMap } from "node:module";
import { tmpdir } from "node:os";
import { isAbsolute, join } from "node:path";
import test from "node:test";

const reference = process.argv[2] === "--reference";
const compiler = process.env.BAMTS;
if (process.argv.length !== (reference ? 3 : 2) || (!reference && !isAbsolute(compiler ?? ""))) {
  throw new Error("Use --reference or set BAMTS to the absolute path of the compiled CLI.");
}
if (!reference) accessSync(compiler, constants.X_OK);

const fixtures = [
  {
    issue: 282, name: "optional prefix", source: `let reads = 0;
const o = { get child() { reads++; return { v: 7 }; } };
process.stdout.write(String(o.child?.v) + " " + reads);`,
    expected: "7 1",
  },
  {
    issue: 282, name: "optional receiver", source: `const o = { value: 7, m() { return this.value; } };
process.stdout.write(String(o.m?.()));`,
    expected: "7",
  },
  {
    issue: 282, name: "skipped operands", source: `let keys = 0, args = 0;
function f(x) { return x?.child?.[++keys]; }
function g(x) { return x?.callMe?.(++args); }
process.stdout.write([String(f({})), String(f({child: null})), keys, f({child: {1: 7}}), keys,
  String(g(null)), String(g({})), args].join(" "));`,
    expected: "undefined undefined 0 7 1 undefined undefined 0",
  },
  {
    issue: 282, name: "delete reference", source: `let reads = 0;
const o = { get p() { return ++reads; } };
function remove(x) { return delete x?.p; }
process.stdout.write([remove(o), "p" in o, reads, remove(null)].join(" "));`,
    expected: "true false 0 true",
  },
  {
    issue: 283, name: "stateful getter", source: `let reads = 0;
const x = { get p() { return ++reads; }, set p(v) { reads += 10; } };
const result = (x.p ??= 9);
process.stdout.write(result + "/" + reads);`,
    expected: "1/1",
  },
  {
    issue: 283, name: "evaluation counts", source: `function check(initial) {
  let bases = 0, reads = 0, writes = 0, rhs = 0, keys = 0;
  const o = { get p() { reads++; return initial; }, set p(v) { writes++; } };
  function base() { bases++; return o; }
  function key() { keys++; return "p"; }
  const result = (base()[key()] ??= ++rhs);
  process.stdout.write([result, bases, keys, reads, writes, rhs].join(" ") + "\\n");
}
check(7);
check(0);
check(false);
check(null);
check(undefined);`,
    expected: "7 1 1 1 0 0\n0 1 1 1 0 0\nfalse 1 1 1 0 0\n1 1 1 1 1 1\n1 1 1 1 1 1\n",
  },
  {
    issue: 284, name: "helper alias", request: "./a.js", helpers: true,
    source: `import d from "./a.js";
const tslib_1 = 7;
process.stdout.write(String(tslib_1 + d));`,
    expected: "12",
  },
  {
    issue: 284, name: "helper literal", request: "./__importDefault(x).js", helpers: true,
    source: `import d from "./__importDefault(x).js";
process.stdout.write(String(d));`,
    expected: "5",
  },
  ...[true, false].map(helpers => ({
    issue: 284, name: helpers ? "combined collisions" : "inline helpers",
    request: "./__importDefault(x).js", helpers,
    source: `import d from "./__importDefault(x).js";
const tslib_1 = 7, tslib_1_1 = 1;
process.stdout.write(String(tslib_1 + tslib_1_1 + d));`,
    expected: "13",
  })),
  {
    issue: 285, name: "plain import", request: "./a.js",
    source: 'import "./a.js";', expected: "",
  },
  {
    issue: 285, name: "escaped letter", request: "./a.js",
    source: String.raw`import "./\u0061.js";`, expected: "",
  },
  {
    issue: 285, name: "named import", request: "./a.js",
    source: String.raw`import { value } from "./\x61.js";
process.stdout.write(String(value));`, expected: "5",
  },
  {
    issue: 285, name: "escaped re-export", request: "./a.js",
    source: String.raw`export * from "./\u0061.js";`, expected: "",
  },
  {
    issue: 285, name: "trailing apostrophe", request: "./a'",
    source: `import "./a'";`, expected: "",
  },
  {
    issue: 285, name: "literal backslash", request: "./a\\b.js",
    source: String.raw`import "./a\\b.js";`, expected: "",
  },
  ...[
    ["CR", "\r"], ["LF", "\n"], ["CRLF", "\r\n"], ["LS", "\u2028"], ["PS", "\u2029"],
    ["adjacent breaks", "\n\u2028"],
  ].map(([name, separator]) => ({
    issue: 286, name, map: true,
    source: 'const value = `a' + separator + 'b`;\nthrow new Error("marker");',
  })),
  {
    issue: 286, name: "UTF-16 columns after prelude", map: true, prelude: true,
    source: 'const value = `a\u2029b`;\n"\u{1f680}"; throw new Error("marker");\nexport {};',
  },
];

const loader = `
const { registerHooks } = require("node:module");
const { appendFileSync } = require("node:fs");
const { pathToFileURL } = require("node:url");
const entry = pathToFileURL(process.argv[1]).href;
registerHooks({
  resolve(id, context, next) {
    if (context.parentURL !== entry) return next(id, context);
    appendFileSync("requests.txt", JSON.stringify(id) + "\\n");
    if (id === "tslib") return next(id, context);
    return { shortCircuit: true, url: pathToFileURL("fixture.cjs").href };
  }
});
`;

function prepare(cwd, fixture) {
  const put = (file, body) => writeFileSync(join(cwd, file), body + "\n");
  put("ref.mjs", fixture.source);
  put("main.ts", fixture.source);
  put("package.json", '{"type":"commonjs"}');
  if (fixture.request) {
    put("loader.cjs", loader);
    put("fixture.cjs", fixture.issue === 284 ? "module.exports = 5;" : "exports.value = 5;");
    const declarations = fixture.issue === 284
      ? "declare const value: number; export default value;"
      : "export declare const value: number;";
    for (const name of ["a", "__importDefault(x)", "a'"]) put(name + ".d.ts", declarations);
    mkdirSync(join(cwd, "a"));
    put("a/b.d.ts", declarations);
  }
  if (fixture.helpers) {
    mkdirSync(join(cwd, "node_modules/tslib"), { recursive: true });
    put("node_modules/tslib/package.json", '{"name":"tslib","main":"index.js","types":"index.d.ts"}');
    put("node_modules/tslib/index.d.ts", "export declare function __importDefault<T>(v: T): { default: T };");
    put("node_modules/tslib/index.js", "exports.__importDefault = value => ({ default: value });");
  }
}

function run(executable, args, cwd) {
  const result = spawnSync(executable, args, { cwd, encoding: "utf8", timeout: 30000 });
  if (result.error) throw result.error;
  assert.equal(result.signal, null, result.signal);
  return result;
}

function throwLocation(source) {
  const index = source.search(/\bthrow\b/u);
  assert.ok(index >= 0, source);
  const lines = source.slice(0, index).split(/\r\n|[\r\n\u2028\u2029]/u);
  return { line: lines.length - 1, column: lines.at(-1).length };
}

function checkMap(file, fixture, result, emitted) {
  assert.equal(result.status, 1, result.stderr);
  assert.match(result.stderr, /Error: marker/);
  const { line, column } = throwLocation(readFileSync(file, "utf8"));
  assert.ok(result.stderr.includes((emitted ? "main.js:" : "ref.mjs:") + (line + 1) + "\n"), result.stderr);
  if (!emitted) return;
  const original = throwLocation(fixture.source);
  if (fixture.prelude) assert.ok(line > original.line, "Expected a CommonJS prelude");
  const map = new SourceMap(JSON.parse(readFileSync(file + ".map", "utf8")));
  const entry = map.findEntry(line, column);
  assert.deepEqual(
    [entry.generatedLine, entry.generatedColumn, entry.originalLine, entry.originalColumn],
    [line, column, original.line, original.column],
  );
}

function execute(cwd, fixture, target) {
  const file = target ? target + "/main.js" : "ref.mjs";
  const args = ["--no-enable-source-maps"];
  if (fixture.request) {
    writeFileSync(join(cwd, "requests.txt"), "");
    args.push("--require", "./loader.cjs");
  }
  const result = run(process.execPath, [...args, file], cwd);
  if (fixture.map) return checkMap(join(cwd, file), fixture, result, !!target);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(result.stdout, fixture.expected);
  if (fixture.request) {
    const requests = readFileSync(join(cwd, "requests.txt"), "utf8").split("\n").filter(Boolean);
    const expected = target && fixture.helpers ? ["tslib", fixture.request] : [fixture.request];
    assert.deepEqual(requests.map(id => JSON.parse(id)), expected);
  }
}

function build(cwd, fixture, target) {
  const options = {
    target, module: "commonjs", strict: false, rootDir: ".", outDir: target,
    esModuleInterop: true, importHelpers: !!fixture.helpers, sourceMap: !!fixture.map,
  };
  writeFileSync(join(cwd, "tsconfig.json"), JSON.stringify({ files: ["main.ts"], compilerOptions: options }));
  const result = run(compiler, ["--project", "tsconfig.json"], cwd);
  assert.equal(result.status, 0, "Build failed before execution.\n" + result.stdout + result.stderr);
  const output = readFileSync(join(cwd, target, "main.js"), "utf8");
  if (fixture.issue === 282 && target === "es2019") assert.ok(!output.includes("?."));
  if (fixture.issue === 283 && target === "es2020") assert.ok(!output.includes("??="));
}

function targets(issue) {
  if (issue === 282) return ["es2019", "es2020"];
  if (issue === 283) return ["es2020", "es2021"];
  return [issue === 286 ? "es2020" : "es2019"];
}

for (const fixture of fixtures) {
  const modes = reference ? [undefined] : targets(fixture.issue);
  for (const target of modes) {
    test(`#${fixture.issue} ${fixture.name} (${target ?? "Node reference"})`, () => {
      const cwd = mkdtempSync(join(tmpdir(), "bamts-emit-"));
      try {
        prepare(cwd, fixture);
        if (target) build(cwd, fixture, target);
        execute(cwd, fixture, target);
      } finally {
        rmSync(cwd, { recursive: true, force: true });
      }
    });
  }
}
