// ReplacingWorker (SPEC.md §5.1): a fetch that replaces its worker when the
// worker's route stops carrying calls.

import type { ReplaceableWorker, ReplacingWorkerOptions } from "./types.js";
import { routeHealth } from "./route-health.js";
import { WorkerHashMismatchError } from "@0xbow/anon-rpc-rs-harness-core";
import { untilAborted } from "@0xbow/anon-rpc-rs-harness-core";
import {
  checkDeadline,
  closedError,
  hostOf,
  isWorkerFailure,
  isolationKeyOf,
  readTracked,
  timeoutError,
} from "./calls.js";
import { initNow } from "../request.js";

type Slot<W> = {
  worker: Promise<W>;
  health: ReturnType<typeof routeHealth>;
  lifetime: AbortController;
};

// Who to tell of a hash refusal before the calls waiting for the worker fail
// with it: a pool, of its groups' replacing workers.
const refusalListeners = new WeakMap<object, (error: WorkerHashMismatchError) => void>();

/** Call `listener` when `replacing` remembers a hash refusal. */
export function onRefusal(replacing: object, listener: (error: WorkerHashMismatchError) => void): void {
  refusalListeners.set(replacing, listener);
}

/**
 * A `fetch` over a worker it starts on first use and replaces when the
 * worker has failed, or the route of its calls without an isolation key stops
 * carrying them (see routeHealth). Among those calls, one that answers with
 * any status shows the route works; one that fails, or outlasts
 * `callTimeoutMs`, counts against it; one its caller aborts counts for nothing.
 * A call under a key counts for nothing unless the worker has failed.
 * Replacing closes the old worker, which ends the calls still on it.
 *
 * No call is sent twice. A host can send a call that failed with a Tor exit
 * failure again under a new random key (§9.3). A worker that fails to start
 * is dropped, so a later call tries again rather than every call failing for
 * the rest of the session, unless it refused a specifier that pins a bundle
 * other than `expectedWorkerHash`: that error then fails every later call,
 * and no worker starts again, until `close()`.
 */
export class ReplacingWorker<W extends ReplaceableWorker = ReplaceableWorker> {
  /** A standard `fetch`, bound so that it works as a free function. */
  readonly fetch: (input: RequestInfo | URL, init?: RequestInit) => Promise<Response>;

  #options: ReplacingWorkerOptions<W>;
  #current?: Slot<W>;
  #closed = false;
  #refused?: WorkerHashMismatchError;

  constructor(options: ReplacingWorkerOptions<W>) {
    checkDeadline("callTimeoutMs", options.callTimeoutMs);
    checkDeadline("readyTimeoutMs", options.readyTimeoutMs);
    this.#options = options;
    this.fetch = this.#fetch.bind(this);
  }

  /** The worker in use, once a call has started one; it may not be ready yet. */
  get worker(): Promise<W> | undefined {
    return this.#current?.worker;
  }

  /**
   * Start a worker if none is in use, without a call, and settle when it is
   * ready; it rejects as a call waiting for that worker would.
   */
  async ready(): Promise<void> {
    await this.#slot().worker;
  }

  /** Close the worker in use; pending and later calls fail with code `closed`. */
  close(): void {
    this.#closed = true;
    this.#retire(this.#current);
  }

  // The slot a call or ready() uses.
  #slot(): Slot<W> {
    if (this.#closed) throw closedError();
    if (this.#refused) throw this.#refused;
    return (this.#current ??= this.#startSlot());
  }

  async #fetch(input: RequestInfo | URL, init?: RequestInit): Promise<Response> {
    if (this.#closed) throw closedError();
    const signal = init?.signal ?? (typeof input === "object" && "signal" in input ? input.signal : undefined);
    // The worker takes the call only once it is ready, and a host may reuse
    // init meanwhile.
    init = init && initNow(init);
    const slot = this.#slot();
    const worker = await untilAborted(slot.worker, signal);
    return this.#send(slot, worker, input, init, signal);
  }

  // Send a call to the worker in use.
  async #send(
    slot: Slot<W>,
    worker: W,
    input: RequestInfo | URL,
    init: RequestInit | undefined,
    signal: AbortSignal | null | undefined,
  ): Promise<Response> {
    // The deadline runs from here to the end of the body: waiting for a worker
    // to start is not the route's fault, and counting it would replace a worker
    // still starting.
    const call = new AbortController();
    let timedOut = false;
    // Abandoned, as the crate counts it: the caller left before the call
    // settled, not merely a call that failed and was aborted after.
    let abandoned = false;
    const onAbort = () => {
      abandoned = true;
      call.abort(signal?.reason);
    };
    signal?.addEventListener("abort", onAbort, { once: true });
    if (signal?.aborted) onAbort();
    const { callTimeoutMs } = this.#options;
    const timer =
      callTimeoutMs === undefined
        ? undefined
        : setTimeout(() => {
            timedOut = true;
            call.abort(timeoutError("the response did not finish in time"));
          }, callTimeoutMs);
    const end = () => {
      clearTimeout(timer);
      signal?.removeEventListener("abort", onAbort);
    };
    const host = hostOf(input);
    // A worker that takes keys is a whole client, and builds its own routes
    // again: only its death replaces it.
    const counted = isolationKeyOf(init) === undefined;
    const answersAtSend = counted ? slot.health.sent(host) : 0;
    let response: Response;
    try {
      response = await untilAborted(worker.fetch(input, { ...init, signal: call.signal }), call.signal);
    } catch (error) {
      const outcome = timedOut ? "timeout" : abandoned ? "abandoned" : "failed";
      if (isWorkerFailure(error) || (counted && slot.health.settled(host, outcome, answersAtSend))) this.#retire(slot);
      end();
      if (timedOut) throw timeoutError("the worker did not answer in time");
      throw error;
    }
    if (counted) slot.health.settled(host, "answered", answersAtSend);
    return readTracked(response, end, call.signal);
  }

  #startSlot(): Slot<W> {
    const lifetime = new AbortController();
    const slot: Slot<W> = {
      lifetime,
      health: routeHealth(),
      worker: undefined as unknown as Promise<W>,
    };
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
          () => reject(timeoutError("the worker did not start in time")),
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
    slot.worker.catch((error) => {
      // A refused hash stays refused: the specifier is not read again until
      // close().
      if (error instanceof WorkerHashMismatchError && !this.#closed) {
        this.#refused ??= error;
        refusalListeners.get(this)?.(error);
      }
      this.#retire(slot);
    });
    return slot;
  }

  #retire(slot: Slot<W> | undefined): void {
    if (!slot) return;
    if (this.#current === slot) this.#current = undefined;
    slot.lifetime.abort();
  }
}
