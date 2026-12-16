#!/usr/bin/env node
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { lstat, readFile, readdir, realpath, writeFile } from "node:fs/promises";
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { promisify } from "node:util";
import { isDeclarationName, isExpression, isIdentifier, isLiteralExpression, isPrivateIdentifier, isPropertyName } from "typescript/unstable/ast/is";
import { visitEachChild } from "typescript/unstable/ast/visitor";
import { API } from "typescript/unstable/sync";

const PROTOCOL = "bamti.oracle.tsc/v1";
const CLI_ERROR = /^(?:(.+)\(\d+,\d+\): )?error TS(\d+): (.*)$/;
const FILE_FAMILIES = ["javascript", "declaration", "source_map", "build_info"];
const MAX_OUTPUT = 1 << 20;
const OPTIONS = new Map();

function accept(names, valid) {
  for (const name of names.trim().split(/\s+/)) {
    const key = name.replace(/_([a-z])/g, (_, letter) => letter.toUpperCase());
    const rule = { key, valid };
    OPTIONS.set(name, rule).set(key, rule);
  }
}

function choice(values) {
  const allowed = new Set(values.split(" "));
  return (value) => typeof value === "string" && allowed.has(value.toLowerCase());
}

function localPath(value) {
  return typeof value === "string" && value.length > 0 && !value.startsWith("/")
    && !/[\0\r\n\\:]|\$\{/.test(value)
    && !value.split("/").some((part) => part !== "." && /[. ]$/.test(part));
}

accept(`strict no_implicit_any strict_null_checks always_strict declaration source_map declaration_map
  no_emit no_lib skip_lib_check isolated_modules es_module_interop allow_js check_js incremental composite pretty
  allowArbitraryExtensions allowImportingTsExtensions allowSyntheticDefaultImports allowUnreachableCode
  allowUnusedLabels allowUmdGlobalAccess downlevelIteration emitBOM emitDeclarationOnly emitDecoratorMetadata erasableSyntaxOnly exactOptionalPropertyTypes
  experimentalDecorators forceConsistentCasingInFileNames importHelpers inlineSourceMap inlineSources
  isolatedDeclarations libReplacement noCheck noEmitHelpers noEmitOnError noErrorTruncation noFallthroughCasesInSwitch
  noImplicitOverride noImplicitReturns noImplicitThis noPropertyAccessFromIndexSignature noResolve
  noUncheckedIndexedAccess noUncheckedSideEffectImports noUnusedLocals noUnusedParameters preserveConstEnums
  preserveSymlinks removeComments resolveJsonModule resolvePackageJsonExports resolvePackageJsonImports
  rewriteRelativeImportExtensions skipDefaultLibCheck strictBindCallApply strictBuiltinIteratorReturn
  strictFunctionTypes strictPropertyInitialization stripInternal traceResolution useDefineForClassFields
  useUnknownInCatchVariables verbatimModuleSyntax`, (value) => typeof value === "boolean");
accept("target", choice("es3 es5 es6 es2015 es2016 es2017 es2018 es2019 es2020 es2021 es2022 es2023 es2024 es2025 esnext"));
accept("module", choice("none commonjs amd umd system es6 es2015 es2020 es2022 esnext node16 node18 node20 nodenext preserve"));
accept("jsx", choice("preserve react react-native react-jsx react-jsxdev"));
accept("module_resolution", choice("classic node node10 node16 nodenext bundler"));
accept("moduleDetection", choice("auto legacy force"));
accept("newLine", choice("lf crlf"));
accept("outDir declarationDir rootDir sourceRoot mapRoot jsxImportSource baseUrl outFile", localPath);
accept("paths", (value) => value !== null && typeof value === "object" && !Array.isArray(value)
  && Object.entries(value).every(([key, targets]) => key.length > 0 && Array.isArray(targets) && targets.length > 0 && targets.every(localPath)));
accept("tsBuildInfoFile", (value) => localPath(value) && value.endsWith(".tsbuildinfo"));
accept("jsxFactory jsxFragmentFactory", (value) => typeof value === "string" && value.length > 0);
accept("lib", (value) => Array.isArray(value) && value.every((name) => typeof name === "string" && /^[\w.]+$/.test(name)));
accept("types typeRoots rootDirs", (value) => Array.isArray(value) && value.every(localPath));
accept("customConditions moduleSuffixes", (value) => Array.isArray(value)
  && value.every((item) => typeof item === "string" && !/[\0\r\n\\/:]/.test(item)));
accept("maxNodeModuleJsDepth", (value) => Number.isSafeInteger(value) && value >= 0);

function compilerOptions(options) {
  if (!options || typeof options !== "object" || Array.isArray(options)) {
    throw new Error("options must be an object");
  }
  const result = new Map();
  for (const [name, raw] of Object.entries(options)) {
    const rule = OPTIONS.get(name);
    const value = name === "jsx" && typeof raw === "string" ? raw.replace(/^react(native|jsx(?:dev)?)$/, "react-$1") : raw;
    if (!rule || !rule.valid(value) || result.has(rule.key)) {
      throw new Error(`unsupported compiler option or value: ${name}`);
    }
    result.set(rule.key, value);
  }
  return Object.fromEntries([...result].sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0));
}

function requestedArtifacts(observables) {
  if (!Array.isArray(observables) || !observables.length) throw new Error("missing observables");
  const declared = new Set(observables);
  if (declared.size !== observables.length || declared.has("javascript")) throw new Error("invalid observables");
  declared.delete("diagnostics");
  if (declared.delete("java_script")) declared.add("javascript");
  for (const kind of declared) {
    if (!FILE_FAMILIES.includes(kind) && !["trace", "write_set", "types", "symbols"].includes(kind)) {
      throw new Error(`unsupported observable: ${kind}`);
    }
  }
  return declared;
}

function virtualPath(cwd, fileName) {
  return relative(cwd, resolve(cwd, fileName)).replaceAll(sep, "/");
}

async function projectFiles(cwd) {
  const files = new Set();
  for (const entry of await readdir(cwd, { recursive: true, withFileTypes: true })) {
    if (entry.isDirectory()) continue;
    if (!entry.isFile()) throw new Error("project contains a non-regular file");
    files.add(virtualPath(cwd, join(entry.parentPath, entry.name)));
  }
  return files;
}

function projectPaths(requestName, files) {
  const sources = new Set();
  const folded = new Set([requestName.toLowerCase(), "tsconfig.json"]);
  for (const { path, text } of files) {
    if (typeof path !== "string" || typeof text !== "string" || /[\0\r\n\\:]/.test(path)
      || path.split("/").some((part) => !part || part === "." || part === "..")
      || folded.has(path.toLowerCase())) {
      throw new Error(`invalid or conflicting project file: ${path}`);
    }
    sources.add(path);
    folded.add(path.toLowerCase());
  }
  return { sources, folded };
}

function projectRoots(sources, roots = [...sources]) {
  if (!Array.isArray(roots) || !roots.length || new Set(roots).size !== roots.length
    || roots.some((path) => !sources.has(path))) {
    throw new Error("invalid project roots");
  }
  return roots;
}

async function rejectAncestorPackages(cwd) {
  let directory = cwd;
  while (directory !== dirname(directory)) {
    directory = dirname(directory);
    const path = join(directory, "package.json");
    try {
      await lstat(path);
    } catch (error) {
      if (error.code === "ENOENT") continue;
      throw error;
    }
    throw new Error(`undeclared ancestor package.json: ${path}`);
  }
}

async function prepareProject(requestPath) {
  const cwd = await realpath(dirname(resolve(requestPath)));
  const requestName = basename(requestPath);
  const request = JSON.parse(await readFile(requestPath, "utf8"));
  const { files, phase } = request;
  if (request.protocol !== PROTOCOL || !["parse", "check"].includes(phase)
    || !Array.isArray(files) || !files.length) throw new Error("invalid TypeScript oracle request");
  const declared = requestedArtifacts(request.observables);
  const options = compilerOptions(request.options);
  const { sources, folded } = projectPaths(requestName, files);
  const roots = projectRoots(sources, request.root_files);
  const inputs = await projectFiles(cwd);
  if (!inputs.delete(requestName) || sources.symmetricDifference(inputs).size) {
    throw new Error("unexpected project files");
  }
  for (const { path, text } of files) {
    if (await readFile(join(cwd, path), "utf8") !== text) throw new Error(`input mismatch: ${path}`);
  }
  if (!sources.has("package.json")) await rejectAncestorPackages(cwd);
  const config = join(cwd, "tsconfig.json");
  await writeFile(config, JSON.stringify({ compilerOptions: options, files: roots }), { flag: "wx" });
  inputs.add(requestName).add("tsconfig.json");
  const emit = declared.has("trace") || declared.has("write_set") || FILE_FAMILIES.some((kind) => declared.has(kind));
  return { cwd, config, inputs, sources, folded, roots, options, phase, declared, emit };
}

function checkOutput(path, { cwd, folded }) {
  const output = virtualPath(cwd, path);
  if (!output || output === ".." || output.startsWith("../") || isAbsolute(output)) {
    throw new Error("output escaped project");
  }
  if (folded.has(output.toLowerCase())) throw new Error(`output would overwrite input: ${output}`);
}

function checkOutputs(path, project) {
  if (/\.d\.[cm]?ts$/i.test(path)) return;
  const { cwd, options } = project;
  const source = /\.([cm]?)[jt]s(x?)$/i.exec(path);
  if (!source) throw new Error(`unsupported program input: ${path}`);
  const [, module, jsx] = source;
  const local = relative(resolve(cwd, options.rootDir ?? "."), join(cwd, path));
  if (!local || local.startsWith(`..${sep}`)) throw new Error("program input outside rootDir");
  function output(directory, extension) {
    const file = (directory ? join(directory, local) : path).slice(0, -source[0].length) + extension;
    checkOutput(file, project);
    return file;
  }
  if (!options.emitDeclarationOnly) {
    const suffix = jsx && options.jsx?.toLowerCase() === "preserve" ? "x" : "";
    const js = output(options.outDir, `.${module}js${suffix}`);
    if (options.sourceMap) checkOutput(`${js}.map`, project);
  }
  if (options.declaration || options.composite || options.declarationMap || options.emitDeclarationOnly) {
    const declaration = output(options.declarationDir ?? options.outDir, `.d.${module}ts`);
    if (options.declarationMap) checkOutput(`${declaration}.map`, project);
  }
}

function libraryPath(program, name, folded) {
  const source = program.getSourceFile(name);
  if (!source || !program.isSourceFileDefaultLibrary(source)) {
    throw new Error("program resolved a source outside the selected inputs");
  }
  const library = `lib/${basename(name)}`;
  if (folded.has(library.toLowerCase())) {
    throw new Error(`default library conflicts with project input: ${library}`);
  }
  return library;
}

function programLocations(program, project) {
  const { cwd, sources, roots, options, declared, emit } = project;
  const remaining = new Set(roots);
  const names = new Map([["tsconfig.json", "tsconfig.json"]]);
  const files = new Map();
  const semantic = declared.has("types") || declared.has("symbols");
  for (const name of program.getSourceFileNames()) {
    const path = virtualPath(cwd, name);
    if (!sources.has(path)) {
      names.set(path, libraryPath(program, name, project.folded));
      continue;
    }
    if (emit && !options.noEmit) checkOutputs(path, project);
    remaining.delete(path);
    names.set(path, path);
    if (!semantic) continue;
    const source = program.getSourceFile(name);
    if (!source) throw new Error(`missing program source: ${path}`);
    if (!program.isSourceFileDefaultLibrary(source)) files.set(path, source);
  }
  if (remaining.size) throw new Error("compiler omitted a root file");
  return { cwd, names, files };
}

function span(node, source) {
  const start = node.getStart(source);
  const end = node.end;
  if (!Number.isSafeInteger(start) || !Number.isSafeInteger(end) || start < 0 || end < start || end > source.text.length) {
    throw new Error("invalid checker span");
  }
  return [start, end];
}

function utf8Order(a, b) {
  return Buffer.compare(Buffer.from(a), Buffer.from(b));
}

function symbolRecord(symbol, { cwd, names }) {
  if (symbol === undefined) return undefined;
  const declarations = Array.from(symbol.declarations, (handle) => {
    const declaration = handle.resolve();
    if (!declaration) throw new Error("unresolved declaration handle");
    const source = declaration.getSourceFile();
    const file = names.get(virtualPath(cwd, source.fileName));
    if (!file) throw new Error("unknown declaration location");
    const anchor = declaration.name?.getStart ? declaration.name : declaration;
    return [file, ...span(anchor, source)];
  });
  declarations.sort((a, b) => utf8Order(a[0], b[0]) || a[1] - b[1] || a[2] - b[2]);
  return [symbol.name, declarations];
}

function digestRows(rows) {
  rows.sort((a, b) => a[0] - b[0] || b[1] - a[1] || utf8Order(a[2], b[2]));
  const hash = createHash("sha256").update("[");
  let previous;
  for (const [, , row] of rows) {
    if (row === previous) continue;
    if (previous !== undefined) hash.update(",");
    hash.update(row);
    previous = row;
  }
  return hash.update("]").digest("hex");
}

function semanticDigest(source, nodes, query, describe) {
  if (!nodes.length) return sha256Hex("[]");
  const values = query(nodes);
  if (!Array.isArray(values) || values.length !== nodes.length) throw new Error("incomplete checker batch");
  const cache = new Map();
  const rows = [];
  for (const [index, node] of nodes.entries()) {
    if (!Object.hasOwn(values, index)) throw new Error("missing checker batch entry");
    const value = values[index];
    let record = cache.get(value);
    if (!record) {
      record = describe(value);
      if (record === undefined) continue;
      if (typeof record[0] !== "string") throw new Error("invalid checker display");
      cache.set(value, record);
    }
    const [start, end] = span(node, source);
    rows.push([start, end, JSON.stringify([start, end, ...record])]);
  }
  return digestRows(rows);
}

function semanticNodes(source, declared) {
  const types = declared.has("types") ? [] : undefined;
  const symbols = declared.has("symbols") ? [] : undefined;
  function visit(node) {
    const name = isDeclarationName(node) && node.parent?.name === node;
    if (types && (isExpression(node) || isIdentifier(node) || name)) types.push(node);
    if (symbols && (isIdentifier(node) || isPrivateIdentifier(node)
      || name && isPropertyName(node) && isLiteralExpression(node))) symbols.push(node);
    visitEachChild(node, visit);
    return node;
  }
  visit(source);
  return { types, symbols };
}

function semanticArtifacts(checker, locations, declared) {
  const artifacts = {};
  function typeRecord(type) {
    if (!type) throw new Error("missing checker type");
    return [checker.typeToString(type)];
  }
  for (const [path, source] of locations.files) {
    const { types, symbols } = semanticNodes(source, declared);
    if (types) {
      artifacts.types ??= Object.create(null);
      artifacts.types[path] = semanticDigest(source, types, (nodes) => checker.getTypeAtLocation(nodes), typeRecord);
    }
    if (symbols) {
      artifacts.symbols ??= Object.create(null);
      artifacts.symbols[path] = semanticDigest(source, symbols,
        (nodes) => checker.getSymbolAtLocation(nodes), (symbol) => symbolRecord(symbol, locations));
    }
  }
  return artifacts;
}

function virtualMessage(cwd, text) {
  const prefix = cwd.replaceAll(sep, "/");
  return text.replaceAll(`${cwd}${sep}`, "").replaceAll(`${prefix}/`, "")
    .replaceAll(cwd, "/").replaceAll(prefix, "/");
}

function note(entry, { cwd, names }) {
  const message = virtualMessage(cwd, entry.text);
  if (!entry.fileName) return { message };
  const file = names.get(virtualPath(cwd, entry.fileName));
  if (!file) throw new Error("unknown diagnostic location");
  return { message, file, span: { start: entry.pos, end: entry.end } };
}

function diagnostic(entry, phase, locations) {
  const category = ["warning", "error", "suggestion", "message"][entry.category];
  if (!category) throw new Error(`unknown diagnostic category: ${entry.category}`);
  const result = { code: entry.code, category, phase, ...note(entry, locations) };
  if (entry.relatedInformation?.length) {
    result.related = entry.relatedInformation.map((related) => {
      if (related.messageChain?.length || related.relatedInformation?.length) {
        throw new Error("nested related information is not representable in v1");
      }
      return note(related, locations);
    });
  }
  if (entry.messageChain?.length) {
    result.message_chain = entry.messageChain.map((child) => diagnostic(child, phase, locations));
  }
  return result;
}

function observeProgram(project, tsserverPath) {
  const { cwd, config, options, phase } = project;
  const api = new API({ cwd, tsserverPath });
  try {
    using snapshot = api.updateSnapshot({ openProjects: [config] });
    const selected = snapshot.getProject(config);
    if (!selected) throw new Error("compiler did not open the requested project");
    const { program } = selected;
    const locations = programLocations(program, project);
    const diagnostics = new Map();
    function collect(entries, phase) {
      for (const entry of entries) {
        const result = diagnostic(entry, phase, locations);
        const key = JSON.stringify(result, (name, value) => name === "phase" ? undefined : value);
        if (!diagnostics.has(key)) diagnostics.set(key, result);
      }
    }
    collect(program.getSyntacticDiagnostics(), "parse");
    if (phase === "check") {
      collect(program.getBindDiagnostics(), phase);
      collect(program.getProgramDiagnostics(), phase);
      collect(program.getGlobalDiagnostics(), phase);
      collect(program.getConfigFileParsingDiagnostics(), phase);
      collect(program.getSemanticDiagnostics(), phase);
      if (options.declaration ?? options.composite) collect(program.getDeclarationDiagnostics(), phase);
    }
    return { diagnostics: [...diagnostics.values()], artifacts: semanticArtifacts(selected.checker, locations, project.declared) };
  } finally {
    api.close();
  }
}

function sha256Hex(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

function writeSetDigest(artifacts) {
  const rows = [];
  for (const kind of FILE_FAMILIES) {
    const table = artifacts[kind];
    if (!table) continue;
    const paths = Object.keys(table).sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
    for (const path of paths) rows.push(`${kind}\0${path}\0${table[path]}`);
  }
  return sha256Hex(rows.join("\n"));
}

function artifactKind(path) {
  if (/\.d\.[cm]?ts$/.test(path)) return "declaration";
  if (/\.(?:d\.[cm]?ts|[cm]?js|jsx)\.map$/.test(path)) return "source_map";
  if (/\.(?:[cm]?js|jsx)$/.test(path)) return "javascript";
  if (path.endsWith(".tsbuildinfo")) return "build_info";
  throw new Error(`unrecognized emitted file: ${path}`);
}

function diagnosticLines(entry) {
  const lines = entry.message.split(/\r?\n/);
  for (const child of entry.message_chain ?? []) lines.push(...diagnosticLines(child));
  return lines;
}

function requireCompilerErrors(lines, diagnostics, cwd) {
  const errors = diagnostics.filter((entry) => entry.category === "error");
  let continuation = [];
  for (const line of lines) {
    const text = virtualMessage(cwd, line);
    if (continuation.length && text.startsWith("  ") && text.trimStart() === continuation[0].trimStart()) {
      continuation.shift();
      continue;
    }
    if (continuation.length !== 0) throw new Error("incomplete compiler diagnostic");
    const match = CLI_ERROR.exec(text);
    if (!match) throw new Error("unexpected compiler output");
    const code = Number(match[2]);
    const file = match[1] && virtualPath(cwd, match[1]);
    const index = errors.findIndex((entry) => entry.code === code
      && (!file || entry.file === file)
      && entry.message.split(/\r?\n/, 1)[0] === match[3]);
    if (index < 0) throw new Error("compiler failure not backed by API diagnostics");
    const [entry] = errors.splice(index, 1);
    continuation = diagnosticLines(entry).slice(1);
  }
  if (continuation.length !== 0) throw new Error("incomplete compiler diagnostic");
}

function traceLine(line, prefix) {
  if (/\b(?:error|warning) TS\d+:/.test(line)) throw new Error("ambiguous resolution trace");
  const normalized = line.replaceAll(sep, "/");
  for (const [, path] of normalized.matchAll(/'((?:[A-Za-z]:)?\/[^']*)'/g)) {
    if (path !== prefix && !path.startsWith(`${prefix}/`)) throw new Error("trace escaped project");
  }
  return normalized.replaceAll(`${prefix}/`, "/").replaceAll(prefix, "/");
}

async function runCompiler(project, tsserverPath) {
  const { cwd, config, declared, options } = project;
  if (options.incremental || options.composite || options.tsBuildInfoFile) {
    const info = join(cwd, "tsconfig.tsbuildinfo");
    const root = resolve(cwd, options.rootDir ?? ".");
    checkOutput(options.tsBuildInfoFile ?? (options.outDir ? join(options.outDir, relative(root, info)) : info), project);
  }
  const args = ["--project", config, "--pretty", "false", "--listEmittedFiles"];
  if (declared.has("trace")) args.push("--traceResolution");
  else if (options.traceResolution) args.push("--traceResolution", "false");
  let output;
  try {
    output = await promisify(execFile)(tsserverPath, args, { cwd, maxBuffer: MAX_OUTPUT });
  } catch (error) {
    if (error.signal || error.killed || ![1, 2].includes(error.code)) throw error;
    output = error;
  }
  if (output.stderr) throw new Error(`tsc wrote to stderr: ${output.stderr}`);
  return output;
}

function emittedFiles(stdout, { cwd, folded }) {
  const emitted = new Set();
  const lines = [];
  const prefix = cwd.replaceAll(sep, "/");
  for (const line of stdout.split(/\r?\n/)) {
    if (!line) continue;
    if (!line.startsWith("TSFILE: ")) {
      lines.push(line);
      continue;
    }
    const file = line.slice(8);
    const path = virtualPath(cwd, file);
    if (!isAbsolute(file) || file.replaceAll(sep, "/") !== `${prefix}/${path}`
      || path.startsWith("../") || folded.has(path.toLowerCase()) || emitted.has(path)) {
      throw new Error("invalid or conflicting emitted path");
    }
    emitted.add(path);
  }
  return { emitted, lines };
}

async function emitArtifacts(project, tsserverPath, diagnostics, artifacts) {
  const { cwd, declared, inputs } = project;
  const { stdout, code } = await runCompiler(project, tsserverPath);
  const { emitted, lines } = emittedFiles(stdout, project);
  if (code) {
    const first = lines.findIndex((line) => CLI_ERROR.test(line));
    if (first < 0) throw new Error("compiler failed without a diagnostic");
    requireCompilerErrors(lines.splice(first), diagnostics, cwd);
  }
  if (declared.has("trace")) {
    const prefix = cwd.replaceAll(sep, "/");
    artifacts.trace = { "trace.json": sha256Hex(JSON.stringify(lines.map((line) => traceLine(line, prefix)))) };
  } else if (lines.length) {
    throw new Error("unexpected compiler output");
  }
  if ((await projectFiles(cwd)).symmetricDifference(inputs.union(emitted)).size) {
    throw new Error("emitted file list does not match project writes");
  }
  for (const path of emitted) {
    const kind = artifactKind(path);
    if (!declared.has(kind) && !declared.has("write_set")) continue;
    artifacts[kind] ??= {};
    artifacts[kind][path] = sha256Hex(await readFile(join(cwd, path)));
  }
  if (declared.has("write_set")) artifacts.write_set = writeSetDigest(artifacts);
  for (const kind of FILE_FAMILIES) {
    if (!declared.has(kind)) delete artifacts[kind];
  }
}

async function main(argv) {
  if (argv.length !== 4 || argv[0] !== "--protocol" || argv[1] !== PROTOCOL || argv[2] !== "--request-file") {
    throw new Error("exact argv required: --protocol bamti.oracle.tsc/v1 --request-file <path>");
  }
  const tsserverPath = process.env.BAMTS_STABLE_TSC;
  if (!tsserverPath || !isAbsolute(tsserverPath)) throw new Error("BAMTS_STABLE_TSC must be absolute");
  const project = await prepareProject(argv[3]);
  const { diagnostics, artifacts } = observeProgram(project, tsserverPath);
  if (project.emit) await emitArtifacts(project, tsserverPath, diagnostics, artifacts);
  for (const kind of project.declared) {
    if (!Object.hasOwn(artifacts, kind)) throw new Error(`missing ${kind}`);
  }
  return { protocol: PROTOCOL, phase: project.phase, diagnostics, artifacts };
}

try {
  const response = JSON.stringify(await main(process.argv.slice(2)));
  if (Buffer.byteLength(response) > MAX_OUTPUT) throw new Error("oracle response exceeds output limit");
  process.stdout.write(response);
} catch (error) {
  process.stderr.write(`${JSON.stringify({ protocol: PROTOCOL, error: error.message })}\n`);
  process.exitCode = 2;
}
