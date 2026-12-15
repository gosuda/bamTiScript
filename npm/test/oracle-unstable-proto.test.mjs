import assert from "node:assert/strict";
import { EventEmitter } from "node:events";
import { PassThrough } from "node:stream";
import test from "node:test";
import { comparison } from "./oracle-support.mjs";

const proto = await import("../bamti/unstable/proto.js");
const pinnedProto = await import("typescript/unstable/proto");
const byName = (a, b) => (a < b ? -1 : a > b ? 1 : 0);

const ERROR_NAMES = [
  "BamtiError",
  "DisposedError",
  "ProtocolError",
  "RestartLimitError",
  "ServiceRequestError",
  "TransportBusyError",
  "TransportCrashError",
];

function expectedError(compare, kind, checkDetails) {
  return (error) => {
    compare({ [kind]: error instanceof proto[kind] }, { [kind]: true });
    checkDetails?.(error);
    return true;
  };
}

function fakeChild() {
  const child = new EventEmitter();
  child.stdin = new PassThrough();
  child.stdout = new PassThrough();
  child.stderr = new PassThrough();
  child.exitCode = null;
  child.signalCode = null;
  child.kill = () => true;
  return child;
}

test("package shape: ./unstable/proto declares the framing, transport, and error surface; the pinned typescript/unstable/proto exports only resolveFileName, resolveDocumentURI, and toUpdateSnapshotRequest, so these names have no pinned runtime counterpart (bamti package.json, not an oracle comparison)", (t) => {
  const compare = comparison(t, "exports");
  compare(Object.keys(proto).sort(byName), [
    "BamtiError", "DisposedError", "FrameDecoder", "MAX_FRAME_BYTES", "MAX_HEADER_BYTES",
    "ProtocolError", "RestartLimitError", "ServiceRequestError", "Transport",
    "TransportBusyError", "TransportCrashError", "encodeFrame",
  ]);
  assert.deepStrictEqual(Object.keys(pinnedProto).sort(byName), [
    "resolveDocumentURI",
    "resolveFileName",
    "toUpdateSnapshotRequest",
  ]);
});

test("proto error classes form the documented BamtiError hierarchy", (t) => {
  const compare = comparison(t, "errors");
  for (const name of ERROR_NAMES) {
    compare(typeof proto[name], "function", name);
    compare(proto[name].prototype instanceof Error, true, name);
  }
  for (const name of ERROR_NAMES.slice(1)) {
    compare(proto[name].prototype instanceof proto.BamtiError, true, `${name} extends BamtiError`);
  }
});

test("proto.MAX_HEADER_BYTES and proto.MAX_FRAME_BYTES carry the documented bounds", (t) => {
  const compare = comparison(t, "limits");
  compare(proto.MAX_HEADER_BYTES, 8 * 1024);
  compare(proto.MAX_FRAME_BYTES, 32 * 1024 * 1024);
});

test("proto.encodeFrame emits the documented Content-Length wire format and FrameDecoder round-trips it", (t) => {
  const compare = comparison(t, "frame");
  const message = { id: 3, method: "service/snapshot", params: { path: "a.ts" } };
  const body = JSON.stringify(message);
  const header = `Content-Length: ${Buffer.byteLength(body)}\r\n\r\n`;
  const bytes = Buffer.from(proto.encodeFrame(message));
  compare(bytes.subarray(0, header.length).toString("latin1"), header);
  compare(JSON.parse(bytes.subarray(header.length).toString("utf8")), message);

  const decoder = new proto.FrameDecoder();
  compare(decoder.push(bytes), [message]);
  compare(decoder.bufferedBytes, 0);
  decoder.end();
});

test("proto framing rejects oversized bodies, split-then-truncated streams, and malformed input", (t) => {
  const compare = comparison(t, "malformed");
  const protocolError = expectedError(compare, "ProtocolError");
  assert.throws(
    () => proto.encodeFrame({ data: "x".repeat(64) }, { maxFrameBytes: 16 }),
    protocolError,
  );
  const frame = proto.encodeFrame({ id: 1, method: "ping" });
  const decoder = new proto.FrameDecoder();
  compare(decoder.push(frame.subarray(0, 12)), []);
  compare(decoder.push(frame.subarray(12)), [{ id: 1, method: "ping" }]);

  const truncated = new proto.FrameDecoder();
  truncated.push(frame.subarray(0, 10));
  assert.throws(() => truncated.end(), protocolError);
  assert.throws(
    () => new proto.FrameDecoder().push(Buffer.from(`Content-Length: 5\r\n\r\n{"a":`)),
    protocolError,
  );
  assert.throws(
    () => new proto.FrameDecoder().push(Buffer.from(`X-Pad: ${"y".repeat(9 * 1024)}`)),
    protocolError,
  );
});

test("proto.Transport round-trips requests over the framed child protocol and enforces its bounds", async (t) => {
  const compare = comparison(t, "transport");
  const child = fakeChild();
  const serverDecoder = new proto.FrameDecoder();
  const requests = [];
  child.stdin.on("data", (chunk) => {
    for (const message of serverDecoder.push(chunk)) {
      requests.push(message);
      if (message.method === "service/four") continue;
      const reply =
        message.id === 2
          ? { id: message.id, error: { code: "E_SERVICE", message: "boom" } }
          : { id: message.id, result: { echo: message.method } };
      queueMicrotask(() => child.stdout.write(proto.encodeFrame(reply)));
    }
  });

  const transport = new proto.Transport({
    binary: "bamts-fake",
    spawnChild: () => child,
    maxInFlight: 1,
    maxRestarts: 0,
    disposeTimeoutMs: 50,
  });

  const first = transport.request("service/one");
  await assert.rejects(transport.request("service/two"), expectedError(compare, "TransportBusyError"));
  compare(await first, { echo: "service/one" });
  await assert.rejects(
    transport.request("service/three"),
    expectedError(compare, "ServiceRequestError", (error) => {
      compare(error.method, "service/three");
      compare(error.code, "E_SERVICE");
    }),
  );

  child.stderr.write("compiler stderr tail\n");
  const fourth = transport.request("service/four");
  child.signalCode = "SIGKILL";
  child.emit("exit", null, "SIGKILL");
  child.stdout.end();
  child.stderr.end();
  child.emit("close", null, "SIGKILL");
  await assert.rejects(
    fourth,
    expectedError(compare, "TransportCrashError", (error) => {
      compare(error.signal, "SIGKILL");
      compare(error.stderr.includes("compiler stderr tail"), true);
    }),
  );
  await assert.rejects(transport.request("service/five"), expectedError(compare, "RestartLimitError"));

  await transport.dispose();
  compare(transport.disposed, true);
  compare(transport.inFlight, 0);
  compare(
    requests.map(({ id, method }) => `${id}:${method}`),
    ["1:service/one", "2:service/three", "3:service/four"],
  );
});
