// The options ReplacingWorker and WorkerPool share, and what they need of a
// worker.

/** What ReplacingWorker uses of a worker. */
export type ReplaceableWorker = {
  ready: Promise<void>;
  fetch: (input: RequestInfo | URL, init?: RequestInit) => Promise<Response>;
  close(): void;
};

export type ReplacingWorkerOptions<W extends ReplaceableWorker> = {
  /**
   * Starts a worker: at the first call, and at the first call after the
   * worker in use was replaced or failed to start. `signal` aborts when that
   * worker is closed, for anything the start itself reads.
   */
  start: (signal: AbortSignal) => W | Promise<W>;
  /**
   * How long a call may take once the worker is ready, to the end of its
   * response body. A call with no response by then fails with code `timeout`
   * and, without an isolation key, counts against the route, as a failed call
   * does; a body still being
   * read then errors with code `timeout`, and the route counts nothing more.
   * Allow for a cold route: the first call to each new host over Nym took 16
   * to 35 s on Android Chrome. Without it, only calls that fail count, and a
   * route that hangs after the worker's first answer is never replaced. A plain `AnonRpcWorker` has no call
   * deadline.
   */
  callTimeoutMs?: number;
  /**
   * How long `start` and the worker's `ready` together may take before the
   * worker is closed and the calls waiting on it fail; the next call starts
   * another. Without it, a start that never finishes holds every call until
   * the caller aborts it.
   */
  readyTimeoutMs?: number;
};
