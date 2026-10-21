// A fetch that keeps a worker whose route still carries calls, starting a new
// worker when the one in use stops answering.
//
// A worker keeps the route it picks when it starts. A Nym worker keeps its
// gateway and exit for its whole life, and 7 of 79 fresh boots on desktop
// Chromium and Android Chrome drew an exit that accepted the connection and
// then carried nothing; the worker never reported itself failed, so every
// call on it failed or timed out. A worker that has failed stays failed too
// (§5, §7). Either way the only recovery is a new worker, which picks its
// route again.
//
// An extension of this harness; SPEC.md does not define it. It uses nothing
// but a worker's `ready`, `fetch`, and `close`, so it serves the React Native
// package's workers as well, and it avoids AbortSignal.any, AbortSignal.timeout,
// and URL, which React Native lacks or only partly implements.

import { RpcError } from "../protocol-wire.js";

/** The class of this module's own `timeout` and `closed` failures. */
export { RpcError };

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
   * How long a call may wait for its response once the worker is ready. A
   * call still waiting then fails with code `timeout` and counts against the
   * route, as a failed call does. Allow for a cold route: the first call to
   * each new host over Nym took 16 to 35 s on Android Chrome. Without it,
   * only calls that fail count, and a route that hangs is never replaced.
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

type Outcome = "answered" | "failed" | "timeout" | "abandoned";

/**
 * Whether a worker's route has stopped carrying calls: a call has failed with
 * none answering since (the second such failure, for a worker that has
 * answered before), and either no call to another host is still waiting or
 * the failure is a timeout during which no call to any host answered. A host
 * that fails while another may still answer is that endpoint's problem, not
 * the route's, and replacing the worker would cut off the calls that work. A
 * route that answered nothing for a whole call deadline has shown that no
 * host still answers; waiting on calls to hosts first tried during it would
 * only put the replacement off by a deadline per new host.
 */
export function routeHealth() {
  const waiting = new Map<string, number>();
  const failedHosts = new Set<string>();
  let failures = 0;
  let answers = 0;
  return {
    /** One call has been sent; pass the result to `settled`. */
    sent(host: string): number {
      waiting.set(host, (waiting.get(host) ?? 0) + 1);
      return answers;
    },
    /** One call has finished; true when the route should be replaced. */
    settled(host: string, outcome: Outcome, answersAtSend: number): boolean {
      const left = (waiting.get(host) ?? 1) - 1;
      if (left > 0) waiting.set(host, left);
      else waiting.delete(host);
      if (outcome === "abandoned") return false;
      if (outcome === "answered") {
        answers++;
        failures = 0;
        failedHosts.clear();
        return false;
      }
      failures++;
      failedHosts.add(host);
      if (failures < (answers > 0 ? 2 : 1)) return false;
      if (outcome === "timeout" && answers === answersAtSend) return true;
      return [...waiting.keys()].every((other) => failedHosts.has(other));
    },
  };
}

type Slot<W> = {
  worker: Promise<W>;
  health: ReturnType<typeof routeHealth>;
  lifetime: AbortController;
};

/**
 * A `fetch` over a worker it starts on first use and replaces when the
 * worker's route stops carrying calls (see routeHealth). A call that answers
 * with any status shows the route works; one that fails, or outlasts
 * `callTimeoutMs`, counts against it; one its caller aborts counts for
 * nothing. Replacing closes the old worker, which ends the calls still on it.
 * A worker that fails to start is dropped, so a later call tries again rather
 * than every call failing for the rest of the session.
 */
export class ReplacingWorker<W extends ReplaceableWorker = ReplaceableWorker> {
  /** A standard `fetch`, bound so that it works as a free function. */
  readonly fetch: (input: RequestInfo | URL, init?: RequestInit) => Promise<Response>;

  #options: ReplacingWorkerOptions<W>;
  #current?: Slot<W>;
  #closed = false;

  constructor(options: ReplacingWorkerOptions<W>) {
    this.#options = options;
    this.fetch = this.#fetch.bind(this);
  }

  /** The worker in use, once a call has started one; it may not be ready yet. */
  get worker(): Promise<W> | undefined {
    return this.#current?.worker;
  }

  /** Close the worker in use; pending and later calls fail with code `closed`. */
  close(): void {
    this.#closed = true;
    this.#retire(this.#current);
  }

  async #fetch(input: RequestInfo | URL, init?: RequestInit): Promise<Response> {
    if (this.#closed) throw closedError();
    const signal = init?.signal ?? (typeof input === "object" && "signal" in input ? input.signal : undefined);
    const slot = (this.#current ??= this.#startSlot());
    const worker = await untilAborted(slot.worker, signal);
    // The deadline runs from here: waiting for a worker to start is not the
    // route's fault, and counting it would replace a worker still starting.
    // It ends at the response; the caller's signal still ends the body.
    const call = new AbortController();
    let timedOut = false;
    const onAbort = () => call.abort(signal?.reason);
    signal?.addEventListener("abort", onAbort, { once: true });
    if (signal?.aborted) onAbort();
    const timer =
      this.#options.callTimeoutMs === undefined
        ? undefined
        : setTimeout(() => {
            timedOut = true;
            call.abort();
          }, this.#options.callTimeoutMs);
    const host = hostOf(input);
    const answersAtSend = slot.health.sent(host);
    try {
      const response = await untilAborted(worker.fetch(input, { ...init, signal: call.signal }), call.signal);
      slot.health.settled(host, "answered", answersAtSend);
      return response;
    } catch (error) {
      signal?.removeEventListener("abort", onAbort);
      const outcome = timedOut ? "timeout" : signal?.aborted ? "abandoned" : "failed";
      if (slot.health.settled(host, outcome, answersAtSend)) this.#retire(slot);
      if (timedOut) {
        throw new RpcError({ name: "TimeoutError", message: "the worker did not answer in time", code: "timeout" });
      }
      throw error;
    } finally {
      clearTimeout(timer);
    }
  }

  #startSlot(): Slot<W> {
    const lifetime = new AbortController();
    const slot: Slot<W> = { lifetime, health: routeHealth(), worker: undefined as unknown as Promise<W> };
    slot.worker = (async () => {
      // Retiring the slot fails whatever it is still waiting for.
      const retired = new Promise<never>((_, reject) =>
        lifetime.signal.addEventListener("abort", () => reject(closedError()), { once: true }),
      );
      retired.catch(() => {});
      const started = Promise.resolve().then(() => this.#options.start(lifetime.signal));
      started.then(
        (worker) => {
          if (lifetime.signal.aborted) worker.close();
          else lifetime.signal.addEventListener("abort", () => worker.close(), { once: true });
        },
        () => {},
      );
      // The deadline covers `start` as well as `ready`: either may wait on I/O.
      const { readyTimeoutMs } = this.#options;
      let timer: ReturnType<typeof setTimeout> | undefined;
      const late = new Promise<never>((_, reject) => {
        if (readyTimeoutMs === undefined) return;
        timer = setTimeout(
          () => reject(new RpcError({ name: "TimeoutError", message: "the worker did not start in time", code: "timeout" })),
          readyTimeoutMs,
        );
      });
      try {
        const worker = await Promise.race([started, retired, late]);
        await Promise.race([worker.ready, retired, late]);
        return worker;
      } finally {
        clearTimeout(timer);
      }
    })();
    slot.worker.catch(() => this.#retire(slot));
    return slot;
  }

  #retire(slot: Slot<W> | undefined): void {
    if (!slot) return;
    if (this.#current === slot) this.#current = undefined;
    slot.lifetime.abort();
  }
}

function closedError(): RpcError {
  return new RpcError({ name: "Error", message: "worker closed", code: "closed" });
}

// The value, or the signal's reason as soon as it aborts, as AnonRpcWorker.fetch
// rejects: a call stops waiting for a worker or a response that other calls
// share. An AbortError stands in where the platform gives no reason (React
// Native's AbortController).
function untilAborted<T>(value: Promise<T>, signal?: AbortSignal | null): Promise<T> {
  if (!signal) return value;
  return new Promise<T>((resolve, reject) => {
    const onAbort = () => reject(signal.reason === undefined ? abortError() : signal.reason);
    signal.addEventListener("abort", onAbort);
    // Settling after an abort is a no-op, and handles a rejection nothing else awaits.
    value.then(resolve, reject).finally(() => signal.removeEventListener("abort", onAbort));
    if (signal.aborted) onAbort();
  });
}

function abortError(): Error {
  const error = new Error("The operation was aborted.");
  error.name = "AbortError";
  return error;
}

// The authority of an absolute URL, without its userinfo: what calls to one
// endpoint share. Parsed by hand, since React Native's URL lacks `host`.
function hostOf(input: RequestInfo | URL): string {
  const url = typeof input === "string" ? input : "href" in input ? input.href : input.url;
  const authority = /^[a-z][a-z0-9+.-]*:\/\/([^/?#]*)/i.exec(url)?.[1] ?? url;
  return authority.slice(authority.lastIndexOf("@") + 1).toLowerCase();
}
