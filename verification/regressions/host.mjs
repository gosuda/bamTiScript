import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { accessSync, constants, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { isAbsolute, join } from "node:path";
import test from "node:test";

const mode = process.argv[2];
if (process.argv.length !== 3 || !["node", "jit", "aot"].includes(mode)) {
  throw new Error("Usage: node verification/regressions/host.mjs node|jit|aot");
}
const executable = mode === "node" ? process.execPath : process.env.BAMTS;
if (!executable || !isAbsolute(executable)) {
  throw new Error("Set BAMTS to the absolute path of the built bamts executable");
}
accessSync(executable, constants.X_OK);

function check(name, source, { status = 0, stdout = "", stderr = "" }) {
  test(`${mode} / ${name}`, (t) => {
    const cwd = mkdtempSync(join(tmpdir(), "bamts-host-"));
    t.after(() => rmSync(cwd, { recursive: true, force: true }));
    const file = mode === "node" ? "main.cjs" : "main.ts";
    writeFileSync(join(cwd, file), source.trim() + "\n");
    const args = mode === "node" ? [file] : ["--run", `--${mode}`, file];
    const result = spawnSync(executable, args, {
      cwd,
      env: { ...process.env, BAMTS_HOST_FIXTURE_KEY: "initial" },
      timeout: 60_000,
      killSignal: "SIGKILL",
    });
    if (result.error) throw result.error;
    assert.equal(result.signal, null);
    assert.equal(result.status, status, `Unexpected status. stderr: ${result.stderr.toString()}`);
    assert.deepEqual(result.stderr, Buffer.from(stderr), "stderr bytes");
    assert.deepEqual(result.stdout, Buffer.from(stdout), "stdout bytes");
  });
}

check("#301 exit stops execution and cancels queued work", `
  setTimeout(() => process.stdout.write("timer"), 2);
  Promise.resolve().then(() => process.stdout.write("promise"));
  process.exit(23);
  process.stdout.write("after");
`, { status: 23 });

check("#301 nested exit with zero bypasses guest catch handlers", `
  function stop() { process.exit(0); }
  try {
    stop();
    process.stdout.write("returned");
  } catch (error) {
    process.stdout.write("caught");
  }
  process.stdout.write("continued");
`, { status: 0 });

check("#302 nextTick forwards arguments and returns undefined", `
  const result = process.nextTick(x => { process.stdout.write(x); return 7; }, "T");
  process.stdout.write(result === undefined ? "S" : "R");
`, { stdout: "ST" });

check("#302 nested ticks run in FIFO order before promise jobs after a timer", `
  setTimeout(() => {
    Promise.resolve().then(() => process.stdout.write("P"));
    process.nextTick(() => {
      process.stdout.write("A");
      process.nextTick(() => process.stdout.write("C"));
    });
    process.nextTick(() => process.stdout.write("B"));
    process.stdout.write("S");
  }, 1);
`, { stdout: "SABCP" });

check("#302 nextTick validates the callback immediately", `
  try { process.nextTick(); }
  catch (error) { process.stdout.write(error.name + " " + error.code); }
`, { stdout: "TypeError ERR_INVALID_ARG_TYPE" });

check("#303 stdout preserves bytes and stderr decodes hex", `
  process.stdout.write(new Uint8Array([65, 0, 255]));
  process.stderr.write("41", "hex");
`, { stdout: Buffer.from([65, 0, 255]), stderr: "A" });

check("#303 both streams respect view bounds, empty writes and UTF-8", `
  const bytes = new Uint8Array([9, 255, 0, 8]);
  const view = bytes.subarray(1, 3);
  process.stderr.write(view);
  process.stderr.write("");
  process.stderr.write("é");
  process.stdout.write(view);
  process.stdout.write(bytes.subarray(2, 2));
  process.stdout.write("é");
`, {
  stdout: Buffer.from([255, 0, 0xc3, 0xa9]),
  stderr: Buffer.from([255, 0, 0xc3, 0xa9]),
});

check("#303 reject invalid chunks and encodings before writing", `
  try { process.stdout.write(42); }
  catch (error) { process.stderr.write(error.code); }
  try { process.stderr.write("42", "x-bad-encoding"); }
  catch (error) { process.stdout.write(error.code); }
`, { stdout: "ERR_UNKNOWN_ENCODING", stderr: "ERR_INVALID_ARG_TYPE" });

check("#304 environment lookup and reflection follow the same mutations", `
  const env = process.env;
  const key = "BAMTS_HOST_FIXTURE_KEY";
  function inspect() {
    const d = Object.getOwnPropertyDescriptor(env, key);
    process.stdout.write([
      String(env[key]), key in env, Object.keys(env).includes(key), Object.hasOwn(env, key),
      d ? [d.value, d.writable, d.enumerable, d.configurable].join("/") : "absent"
    ].join(" ") + "\\n");
  }
  inspect();
  env[key] = "updated";
  inspect();
  delete env[key];
  inspect();
  env[key] = "restored";
  inspect();
`, {
  stdout: "initial true true true initial/true/true/true\n"
    + "updated true true true updated/true/true/true\n"
    + "undefined false false false absent\n"
    + "restored true true true restored/true/true/true\n",
});

check("#305 process.platform matches the local Node target", `
  process.stdout.write(process.platform);
`, { stdout: process.platform });

check("#308 process.exitCode getter and setter validate, coerce, clear and propagate", `
  const desc = Object.getOwnPropertyDescriptor(process, "exitCode");
  process.stdout.write([
    String(process.exitCode),
    typeof desc.get,
    typeof desc.set,
    desc.enumerable,
    desc.configurable,
  ].join(" ") + "\\n");

  process.exitCode = "23";
  process.stdout.write(process.exitCode + ":" + typeof process.exitCode + "\\n");

  for (const invalid of ["", "abc", true, 1.5, "1.5", NaN, Infinity, 2 ** 53]) {
    try {
      process.exitCode = invalid;
      process.stdout.write("unexpected\\n");
    } catch (error) {
      process.stdout.write(error.name + ":" + error.code + "\\n");
    }
  }
  process.stdout.write("preserved:" + process.exitCode + "\\n");

  process.exitCode = null;
  process.stdout.write("null:" + process.exitCode + "\\n");
  process.exitCode = 11;
  process.exitCode = undefined;
  process.stdout.write("undef:" + process.exitCode + "\\n");

  setTimeout(() => {
    Promise.resolve().then(() => {
      process.exitCode = 17;
    });
  }, 1);
`, {
  status: 17,
  stdout: "undefined function function true false\n"
    + "23:number\n"
    + "TypeError:ERR_INVALID_ARG_TYPE\n"
    + "TypeError:ERR_INVALID_ARG_TYPE\n"
    + "TypeError:ERR_INVALID_ARG_TYPE\n"
    + "RangeError:ERR_OUT_OF_RANGE\n"
    + "RangeError:ERR_OUT_OF_RANGE\n"
    + "RangeError:ERR_OUT_OF_RANGE\n"
    + "RangeError:ERR_OUT_OF_RANGE\n"
    + "RangeError:ERR_OUT_OF_RANGE\n"
    + "preserved:23\n"
    + "null:undefined\n"
    + "undef:undefined\n",
});

check("#308 process.exit without arguments honors process.exitCode", `
  process.exitCode = "19";
  process.exit();
  process.stdout.write("unreachable");
`, { status: 19 });

check("#309 Timeout.prototype ref, unref, and hasRef descriptors, chaining, and receiver checks", `
  const t = setTimeout(() => process.stdout.write("unreachable"), 60000);
  const proto = Object.getPrototypeOf(t);
  process.stdout.write(
    [
      proto !== Object.prototype,
      Object.getPrototypeOf(proto) === Object.prototype,
      t.hasRef(),
      t.unref() === t,
      t.hasRef(),
      t.unref() === t,
      t.ref() === t,
      t.hasRef(),
      t.ref().unref() === t,
      t.hasRef(),
    ].join(" ") + "\\n",
  );
  for (const name of ["ref", "unref", "hasRef"]) {
    const d = Object.getOwnPropertyDescriptor(proto, name);
    let constructThrew = false;
    try {
      const Ctor = d.value;
      new Ctor();
    } catch (error) {
      constructThrew = error instanceof TypeError;
    }
    process.stdout.write(
      [
        name,
        typeof d.value,
        d.value.name,
        d.value.length,
        d.writable,
        d.enumerable,
        d.configurable,
        constructThrew,
      ].join(":") + "\\n",
    );
  }
  clearTimeout(t);
  process.stdout.write("cleared:" + t.hasRef() + ":" + (t.ref() === t) + ":" + t.hasRef() + "\\n");

  for (const fn of [proto.ref, proto.unref, proto.hasRef]) {
    for (const recv of [undefined, null]) {
      let ok = false;
      try {
        fn.call(recv);
      } catch (error) {
        ok = error instanceof TypeError;
      }
      process.stdout.write(fn.name + ":" + String(recv) + ":" + ok + "\\n");
    }
  }
  const plain = {};
  process.stdout.write(
    "plain:" + (proto.unref.call(plain) === plain) + ":" + String(proto.hasRef.call(plain)) + "\\n",
  );
  process.nextTick(t.unref.bind({}));
`, {
  stdout: "true true true true false true true true true false\n"
    + "ref:function:ref:0:true:false:true:true\n"
    + "unref:function:unref:0:true:false:true:true\n"
    + "hasRef:function:hasRef:0:true:false:true:true\n"
    + "cleared:false:true:true\n"
    + "ref:undefined:true\n"
    + "ref:null:true\n"
    + "unref:undefined:true\n"
    + "unref:null:true\n"
    + "hasRef:undefined:true\n"
    + "hasRef:null:true\n"
    + "plain:true:undefined\n",
});

check("#309 unrefed setTimeout and setInterval do not keep the event loop alive", `
  const bgTimeout = setTimeout(() => process.stdout.write("bg-timeout"), 60000).unref();
  const bgInterval = setInterval(() => process.stdout.write("bg-interval"), 60000).unref();
  process.stdout.write("bg:" + bgTimeout.hasRef() + ":" + bgInterval.hasRef() + "\\n");

  const shortUnref = setTimeout(() => {
    process.stdout.write("short:" + shortUnref.hasRef() + "\\n");
  }, 1);
  shortUnref.unref();

  const keeper = setTimeout(() => {
    process.stdout.write("keeper:" + keeper.hasRef() + "\\n");
  }, 40);
`, {
  stdout: "bg:false:false\nshort:false\nkeeper:true\n",
});

check("#309 interval self-unref and dynamic unref release the event loop", `
  const longRefed = setTimeout(() => process.stdout.write("long"), 60000);
  const proto = Object.getPrototypeOf(longRefed);
  const selfIv = setInterval(proto.unref, 1);

  let ticks = 0;
  const iv = setInterval(() => {
    ticks += 1;
    process.stdout.write("tick" + ticks + ":" + iv.hasRef() + "\\n");
    if (ticks === 2) {
      iv.unref();
      longRefed.unref();
      process.stdout.write(
        "released:" + iv.hasRef() + ":" + longRefed.hasRef() + ":" + selfIv.hasRef() + "\\n",
      );
    }
  }, 25);
`, {
  stdout: "tick1:true\ntick2:true\nreleased:false:false:false\n",
});

check("#309 proxy-wrapped Timeout forwards ref, unref, hasRef, and clearTimeout", `
  const raw = setTimeout(() => process.stdout.write("unreachable-raw"), 60000);
  const proxied = new Proxy(raw, {});
  const nested = new Proxy(proxied, {});
  const unrefRet = nested.unref();
  process.stdout.write(
    "unref:" + (unrefRet === nested) + ":" + proxied.hasRef() + ":" + raw.hasRef() + "\\n",
  );
  const refRet = proxied.ref();
  process.stdout.write(
    "ref:" + (refRet === proxied) + ":" + proxied.hasRef() + ":" + raw.hasRef() + "\\n",
  );
  proxied.unref();

  const cancelledTarget = setTimeout(() => process.stdout.write("cancelled-fired"), 1);
  clearTimeout(new Proxy(cancelledTarget, {}));

  const proto = Object.getPrototypeOf(raw);
  const rev = Proxy.revocable(raw, {});
  rev.revoke();
  for (const name of ["ref", "unref", "hasRef"]) {
    let threw = false;
    try {
      proto[name].call(rev.proxy);
    } catch (e) {
      threw = e instanceof TypeError;
    }
    process.stdout.write("revoked-" + name + ":" + threw + "\\n");
  }
`, {
  stdout:
    "unref:true:false:false\n"
    + "ref:true:true:true\n"
    + "revoked-ref:true\n"
    + "revoked-unref:true\n"
    + "revoked-hasRef:true\n",
});
