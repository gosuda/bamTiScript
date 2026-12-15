#!/usr/bin/env node
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { lstat, readFile, readdir, realpath, writeFile } from "node:fs/promises";
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import { promisify } from "node:util";
import { API } from "typescript/unstable/sync";

const PROTOCOL = "bamti.oracle.tsc/v1";
const CLI_ERROR = /^(?:(.+)\(\d+,\d+\): )?error TS(\d+): (.*)$/;
const FILE_FAMILIES = ["javascript", "declaration", "source_map", "build_info"];
const BOOLEAN_OPTIONS = new Set([
  "strict", "no_implicit_any", "strict_null_checks", "always_strict", "declaration",
  "source_map", "declaration_map", "no_emit", "no_lib", "skip_lib_check", "isolated_modules",
  "es_module_interop", "allow_js", "check_js", "incremental", "composite", "pretty",
]);
const ENUM_OPTIONS = {
  target: ["es3", "es5", "es2015", "es2016", "es2017", "es2018", "es2019", "es2020", "es2021", "es2022", "es2023", "es2024", "es2025", "esnext"],
  module: ["none", "commonjs", "amd", "umd", "system", "es2015", "es2020", "es2022", "esnext", "node16", "node18", "node20", "nodenext", "preserve"],
  jsx: ["preserve", "react", "reactnative", "reactjsx", "reactjsxdev"],
  module_resolution: ["classic", "node10", "node16", "nodenext", "bundler"],
};

function compilerOptions(options) {
  if (!options || typeof options !== "object" || Array.isArray(options)) {
    throw new Error("options must be an object");
  }
  const result = {};
  for (const [name, value] of Object.entries(options)) {
    const valid = BOOLEAN_OPTIONS.has(name) ? typeof value === "boolean"
      : Object.hasOwn(ENUM_OPTIONS, name) && ENUM_OPTIONS[name].includes(value);
    if (!valid) throw new Error(`unsupported compiler option or value: ${name}`);
    const key = name.replace(/_([a-z])/g, (_, letter) => letter.toUpperCase());
    result[key] = name === "jsx" ? value.replace(/^react(.+)$/, "react-$1") : value;
  }
  return result;
}

function requestedArtifacts(observables) {
  if (!Array.isArray(observables) || !observables.length) throw new Error("missing observables");
  const declared = new Set(observables);
  if (declared.size !== observables.length || declared.has("javascript")) throw new Error("invalid observables");
  declared.delete("diagnostics");
  if (declared.delete("java_script")) declared.add("javascript");
  for (const kind of declared) {
    if (!FILE_FAMILIES.includes(kind) && kind !== "trace" && kind !== "write_set") {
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
  return { cwd, config, inputs, sources, folded, roots, options, phase, declared };
}

function checkOutputs(path, { options, folded }) {
  if (/\.d\.[cm]?ts$/i.test(path)) return;
  const source = /^(.*)\.([cm]?)[jt]s(x?)$/i.exec(path);
  if (!source) throw new Error(`unsupported program input: ${path}`);
  const [, stem, module, jsx] = source;
  const js = `${stem}.${module}js${jsx && options.jsx === "preserve" ? "x" : ""}`;
  const declaration = `${stem}.d.${module}ts`;
  const outputs = [js];
  if (options.sourceMap) outputs.push(`${js}.map`);
  if (options.declaration || options.composite) outputs.push(declaration);
  if (options.declarationMap) outputs.push(`${declaration}.map`);
  for (const output of outputs) {
    if (folded.has(output.toLowerCase())) throw new Error(`output would overwrite input: ${output}`);
  }
}

function programLocations(program, project) {
  const { cwd, sources, roots, options, declared } = project;
  const remaining = new Set(roots);
  const names = new Map([["tsconfig.json", "tsconfig.json"]]);
  for (const name of program.getSourceFileNames()) {
    const path = virtualPath(cwd, name);
    if (sources.has(path)) {
      if (declared.size && !options.noEmit) checkOutputs(path, project);
      remaining.delete(path);
      names.set(path, path);
      continue;
    }
    const source = program.getSourceFile(name);
    if (!source || !program.isSourceFileDefaultLibrary(source)) {
      throw new Error("program resolved a source outside the selected inputs");
    }
    const library = `lib/${basename(name)}`;
    if (project.folded.has(library.toLowerCase())) {
      throw new Error(`default library conflicts with project input: ${library}`);
    }
    names.set(path, library);
  }
  if (remaining.size) throw new Error("compiler omitted a root file");
  return names;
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

function programDiagnostics(project, tsserverPath) {
  const { cwd, config, options, phase } = project;
  const api = new API({ cwd, tsserverPath });
  try {
    using snapshot = api.updateSnapshot({ openProjects: [config] });
    const selected = snapshot.getProject(config);
    if (!selected) throw new Error("compiler did not open the requested project");
    const { program } = selected;
    const locations = { cwd, names: programLocations(program, project) };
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
    return [...diagnostics.values()];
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

async function runCompiler({ cwd, config, declared, options, folded }, tsserverPath) {
  if ((options.incremental || options.composite) && folded.has("tsconfig.tsbuildinfo")) {
    throw new Error("build info would overwrite input");
  }
  const args = ["--project", config, "--pretty", "false", "--listEmittedFiles"];
  if (declared.has("trace")) args.push("--traceResolution");
  let output;
  try {
    output = await promisify(execFile)(tsserverPath, args, { cwd });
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

async function emitArtifacts(project, tsserverPath, diagnostics) {
  const { cwd, declared, inputs } = project;
  const { stdout, code } = await runCompiler(project, tsserverPath);
  const { emitted, lines } = emittedFiles(stdout, project);
  const artifacts = {};
  if (code) {
    const first = lines.findIndex((line) => CLI_ERROR.test(line));
    if (first < 0) throw new Error("compiler failed without a diagnostic");
    requireCompilerErrors(lines.splice(first), diagnostics, cwd);
  }
  if (declared.has("trace") && lines.length) {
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
  for (const kind of declared) {
    if (!Object.hasOwn(artifacts, kind)) throw new Error(`missing ${kind}`);
  }
  return artifacts;
}

async function main(argv) {
  if (argv.length !== 4 || argv[0] !== "--protocol" || argv[1] !== PROTOCOL || argv[2] !== "--request-file") {
    throw new Error("exact argv required: --protocol bamti.oracle.tsc/v1 --request-file <path>");
  }
  const tsserverPath = process.env.BAMTS_STABLE_TSC;
  if (!tsserverPath || !isAbsolute(tsserverPath)) throw new Error("BAMTS_STABLE_TSC must be absolute");
  const project = await prepareProject(argv[3]);
  const diagnostics = programDiagnostics(project, tsserverPath);
  const artifacts = project.declared.size ? await emitArtifacts(project, tsserverPath, diagnostics) : {};
  return { protocol: PROTOCOL, phase: project.phase, diagnostics, artifacts };
}

try {
  process.stdout.write(JSON.stringify(await main(process.argv.slice(2))));
} catch (error) {
  process.stderr.write(`${JSON.stringify({ protocol: PROTOCOL, error: error.message })}\n`);
  process.exitCode = 2;
}
