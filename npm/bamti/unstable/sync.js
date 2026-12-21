import { SERVICE_METHODS, createSession, waitForRequest } from "../internal/session.js";

export function createSerialService(options) {
  const session = createSession(options);
  let tail = Promise.resolve();
  const enqueue = (method, params = {}, requestOptions) => {
    const signal = requestOptions?.signal;
    const previous = tail;
    const result = waitForRequest(previous, signal)
      .then(() => session.request(method, params, requestOptions));
    // A cancelled waiter can settle before the active request releases its slot.
    const settled = result.catch(() => undefined);
    tail = signal ? Promise.all([previous, settled]).then(() => undefined) : settled;
    return result;
  };
  return Object.assign(
    Object.fromEntries(
      SERVICE_METHODS.map((operation) => [
        operation,
        (params = {}, requestOptions) =>
          enqueue(`service/${operation}`, params, requestOptions),
      ]),
    ),
    {
      request: enqueue,
      dispose: () => {
        const result = tail.then(() => session.dispose());
        tail = result.catch(() => undefined);
        return result;
      },
    },
  );
}
