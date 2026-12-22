import { DisposedError, abortError } from "./errors.js";
import { Transport } from "./transport.js";

export const SERVICE_METHODS = [
  "open",
  "update",
  "close",
  "snapshot",
  "completions",
  "definition",
  "quickInfo",
  "references",
  "rename",
  "diagnostics",
];

export function waitForRequest(promise, signal) {
  if (!signal) return promise;
  if (signal.aborted) return Promise.reject(abortError(signal.reason));
  return new Promise((resolve, reject) => {
    const abort = () => reject(abortError(signal.reason));
    signal.addEventListener("abort", abort, { once: true });
    promise.then(resolve, reject).finally(() => signal.removeEventListener("abort", abort));
  });
}

export class Session {
  #disposing = null;
  #initializedGeneration = 0;
  #initializing = null;

  constructor({ root, filesystem, transport, transportOptions } = {}) {
    if (root !== undefined && filesystem !== undefined) {
      throw new TypeError("Session options must not specify both root and filesystem.");
    }
    if (
      filesystem !== undefined &&
      (filesystem === null || filesystem.kind !== "os" || typeof filesystem.root !== "string")
    ) {
      throw new TypeError("Session filesystem must be an OS filesystem descriptor.");
    }
    this.transport = transport ?? new Transport(transportOptions);
    this.initializeParams = { root: filesystem?.root ?? root ?? process.cwd() };

    for (const operation of SERVICE_METHODS) {
      this[operation] = (params = {}, options) =>
        this.request(`service/${operation}`, params, options);
    }
  }

  async #initialize(signal) {
    if (this.#disposing) throw new DisposedError("session");
    const generation = this.transport.ready();
    if (this.#initializedGeneration === generation) return;

    if (!this.#initializing || this.#initializing.generation !== generation) {
      const promise = this.transport
        .request("initialize", this.initializeParams)
        .then((result) => {
          if (this.transport.generation === generation) {
            this.#initializedGeneration = generation;
          }
          return result;
        })
        .finally(() => {
          if (this.#initializing?.promise === promise) this.#initializing = null;
        });
      this.#initializing = { generation, promise };
    }
    await waitForRequest(this.#initializing.promise, signal);
  }

  async request(method, params = {}, options) {
    for (;;) {
      if (options?.signal?.aborted) throw abortError(options.signal.reason);
      await this.#initialize(options?.signal);
      if (options?.signal?.aborted) throw abortError(options.signal.reason);
      if (this.#disposing) throw new DisposedError("session");
      if (this.transport.ready() === this.#initializedGeneration) {
        return this.transport.request(method, params, options);
      }
    }
  }

  dispose() {
    this.#disposing ??= this.transport.dispose();
    return this.#disposing;
  }

  async [Symbol.asyncDispose]() {
    await this.dispose();
  }
}

export function createSession(options) {
  return new Session(options);
}

export function serviceMethods(session) {
  return Object.fromEntries(
    SERVICE_METHODS.map((operation) => [
      operation,
      (params = {}, options) => session.request(`service/${operation}`, params, options),
    ]),
  );
}
