// BAMTS="$PWD/target/debug/bamts" node verification/regressions/project.mjs
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, isAbsolute, join, relative, resolve, sep } from "node:path";
import test from "node:test";

const bamts = process.env.BAMTS;
assert(bamts && isAbsolute(bamts) && existsSync(bamts), "Set BAMTS to the absolute path of the built CLI");

const main = "export const a = 1;\n";
const config = "tsconfig.json";
const project = (compilerOptions, file = "main.ts") => ({ files: [file], compilerOptions });

function fixture(t, files) {
  const cwd = realpathSync(mkdtempSync(join(tmpdir(), "bamts-project-")));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const path = name => join(cwd, name);
  function write(name, content) {
    mkdirSync(dirname(path(name)), { recursive: true });
    writeFileSync(path(name), typeof content === "string" ? content : JSON.stringify(content));
  }
  for (const [name, content] of Object.entries(files)) write(name, content);

  function run(expected, ...args) {
    const result = spawnSync(bamts, args, { cwd, encoding: "utf8", timeout: 30_000 });
    if (result.error) throw result.error;
    const statuses = Array.isArray(expected) ? expected : [expected];
    const observed = result.signal ?? result.status;
    assert(statuses.includes(result.status), [
      "bamts " + args.join(" "),
      "Expected exit " + statuses.join(" or ") + ", got " + observed,
      result.stdout, result.stderr,
    ].join("\n"));
    return result.stdout;
  }

  return {
    run, write,
    has: name => existsSync(path(name)),
    read: name => readFileSync(path(name), "utf8"),
    local: name => relative(cwd, resolve(cwd, name)).split(sep).join("/"),
  };
}

test("#269 repeated project checks retain the assignment diagnostic until repaired", t => {
  const { run, has, write } = fixture(t, {
    [config]: project({ incremental: true, noEmitOnError: false, outDir: "dist" }),
    "main.ts": "export const n: number = 'x';\n",
  });
  const args = ["-p", config, "--pretty", "false"];
  const first = run(2, ...args);
  assert.match(first, /main\.ts\(1,\d+\).*TS2322/);
  assert(has("dist/main.js"));
  assert.equal(run([1, 2], ...args), first);
  write("main.ts", "export const n: number = 1;\n");
  assert.equal(run(0, ...args), "");
  assert.equal(run(0, ...args), "");
});

for (const [label, include, exclude, expected] of [
  ["root glob", ["**/*.ts"], ["src/**/*.test.ts"], ["root.ts", "src/main.ts"]],
  ["default include", undefined, ["src/**/*.test.ts"], ["root.ts", "src/main.ts"]],
  ["explicit source glob", ["src/**/*.ts"], ["src/**/*.test.ts"], ["src/main.ts"]],
  ["whole directory", ["**/*.ts"], ["src"], ["root.ts"]],
]) {
  test("#270 source selection agrees across config, file list and emit with " + label, t => {
    const { run, has, local } = fixture(t, {
      [config]: { include, exclude, compilerOptions: { rootDir: ".", outDir: "dist" } },
      "root.ts": main,
      "src/main.ts": main,
      "src/a.test.ts": main,
      "src/nested/b.test.ts": main,
    });
    const shown = JSON.parse(run(0, "-p", config, "--showConfig"));
    assert.deepEqual(shown.files.map(local).sort(), expected);
    const listed = run(0, "-p", config, "--listFilesOnly").trim().split(/\r?\n/);
    assert.deepEqual(listed.map(local).filter(name => !name.endsWith(".d.ts")).sort(), expected);
    run(0, "-p", config);
    for (const file of ["root.ts", "src/main.ts", "src/a.test.ts", "src/nested/b.test.ts"]) {
      const output = "dist/" + file.replace(/\.ts$/, ".js");
      assert.equal(has(output), expected.includes(file), output);
    }
  });
}

test("#271 warm NodeNext output matches clean bytes after each package type change", t => {
  const files = {
    [config]: project({ module: "nodenext", incremental: true, outDir: "dist" }),
    "main.ts": main,
  };
  const warm = fixture(t, files);
  for (const type of ["commonjs", "module", "commonjs"]) {
    const cold = fixture(t, { ...files, "package.json": { type } });
    cold.run(0, "-p", config);
    const expected = cold.read("dist/main.js");
    assert.match(expected, type === "module" ? /export const a/ : /exports\.a/);
    warm.write("package.json", { type });
    warm.run(0, "-p", config);
    assert.equal(warm.read("dist/main.js"), expected, "package type " + type);
  }
});

const direct = ["--ignoreConfig", "a.ts", "missing.ts", "--declaration"];
for (const gate of ["--noEmitOnError", "--noEmit"]) {
  test("#272 missing roots leave existing output intact with " + gate, t => {
    const { run, read, has } = fixture(t, { "a.ts": main, "a.js": "old output\n" });
    assert.match(run(1, ...direct, gate), /TS6053.*missing\.ts/);
    assert.equal(read("a.js"), "old output\n");
    assert(!has("a.d.ts"));
  });
  test("#272 all roots missing returns skipped status with " + gate, t => {
    const { run, has } = fixture(t, {});
    const errors = run(1, ...direct, gate);
    assert.match(errors, /TS6053.*'a\.ts'/);
    assert.match(errors, /TS6053.*missing\.ts/);
    for (const file of ["a.js", "a.d.ts", "missing.js", "missing.d.ts"]) assert(!has(file), file);
  });
}

test("#272 ordinary mixed-root emit still writes the valid root", t => {
  const { run, has } = fixture(t, { "a.ts": main });
  assert.match(run(2, ...direct), /TS6053.*missing\.ts/);
  assert(has("a.js") && has("a.d.ts"));
});

for (const outDir of ["", "dist/"]) {
  test("#273 dotted configs have independent build state and clean in " + (outDir || "."), t => {
    const options = { composite: true, outDir: outDir || undefined };
    const { run, has, read } = fixture(t, {
      "tsconfig.app.json": project(options, "app.ts"),
      "tsconfig.lib.json": project(options, "lib.ts"),
      "app.ts": main,
      "lib.ts": main,
    });
    for (const target of ["app", "lib"]) {
      run(0, "--build", "tsconfig." + target + ".json");
      for (const file of [target + ".js", target + ".d.ts", "tsconfig." + target + ".tsbuildinfo"]) {
        assert(has(outDir + file), outDir + file);
      }
    }
    const lib = ["lib.js", "lib.d.ts", "tsconfig.lib.tsbuildinfo"].map(name => outDir + name);
    const before = lib.map(read);
    run(0, "--build", "--clean", "tsconfig.app.json");
    for (const name of ["app.js", "app.d.ts", "tsconfig.app.tsbuildinfo"]) assert(!has(outDir + name), name);
    assert.deepEqual(lib.map(read), before);
  });
}

test("#274 reference-only solutions build and clean their children", t => {
  const { run, has } = fixture(t, {
    [config]: { files: [], references: [{ path: "./lib" }] },
    "lib/tsconfig.json": project({ composite: true, outDir: "dist" }),
    "lib/main.ts": main,
  });
  run(0, "--build", "--dry");
  assert(!has("lib/dist/main.js"));
  run(0, "--build");
  assert(has("lib/dist/main.js") && has("lib/dist/main.d.ts"));
  assert(!has("main.js") && !has("lib/main.js"));
  run(0, "--build");
  run(0, "--build", "--clean");
  assert(!has("lib/dist/main.js") && !has("lib/dist/main.d.ts"));
});

test("#274 a bare empty project still reports TS18002", t => {
  const { run } = fixture(t, { [config]: { files: [] } });
  assert.match(run(1, "-p", config), /TS18002/);
});

test("#275 later bases override earlier bases and local options override both", t => {
  const { run, write } = fixture(t, {
    "a.json": { compilerOptions: { strict: false } },
    "b.json": { compilerOptions: { strict: true } },
    "main.ts": main,
  });
  for (const [bases, compilerOptions, expected] of [
    [["./a.json", "./b.json"], {}, true],
    [["./b.json", "./a.json"], {}, false],
    [["./a.json", "./b.json"], { strict: false }, false],
  ]) {
    write(config, { extends: bases, files: ["main.ts"], compilerOptions });
    const shown = JSON.parse(run(0, "-p", config, "--showConfig"));
    assert.equal(shown.compilerOptions.strict, expected);
  }
});

test("#275 only the derived project declares its references", t => {
  const { run, has } = fixture(t, {
    [config]: { extends: "./base.json", files: ["main.ts"], compilerOptions: { composite: true } },
    "base.json": { references: [{ path: "./missing" }] },
    "main.ts": main,
  });
  const shown = JSON.parse(run(0, "-p", config, "--showConfig"));
  assert.deepEqual(shown.references ?? [], []);
  run(0, "--build");
  assert(has("main.js"));
});

test("#276 a reference cycle returns status 4 before emit", t => {
  const { run, has } = fixture(t, {
    "a/tsconfig.json": { ...project({ composite: true }), references: [{ path: "../b" }] },
    "b/tsconfig.json": { ...project({ composite: true }), references: [{ path: "../a" }] },
    "a/main.ts": main,
    "b/main.ts": main,
  });
  const diagnostic = run(4, "--build", "a/tsconfig.json");
  assert.match(diagnostic, /cycle|circular/i);
  assert.doesNotMatch(diagnostic, /TS5083/);
  assert(!has("a/main.js") && !has("b/main.js"));
});

test("#276 a project output collision returns status 3 before emit", t => {
  const { run, has } = fixture(t, {
    [config]: { files: ["src/a.ts", "src/a.js"], compilerOptions: { allowJs: true, rootDir: "src", outDir: "dist" } },
    "src/a.ts": main,
    "src/a.js": "export const javascript = 1;\n",
  });
  const diagnostic = run(3, "-p", config);
  assert.match(diagnostic, /a\.js/);
  assert.doesNotMatch(diagnostic, /TS5083/);
  assert(!has("dist/a.js"));
});

test("#276 a missing config still reports TS5083 and status 1", t => {
  const { run } = fixture(t, {});
  assert.match(run(1, "-p", "missing.json"), /TS5083.*missing\.json/);
});
