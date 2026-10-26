// ReplacingWorker and WorkerPool (SPEC §5.1, §5.2), run by the anon-rpc crate.

import type * as Binding from "../native/binding.js";
import type { AnonFetch } from "./plain-values.js";
import { encodePoolGroup, encodePoolInit, encodeReplacingInit } from "./wire.g.js";
import { binding, fetchThrough, native, rpcError, startParts, type WorkerStart } from "./worker.js";

export type ReplacingWorkerOptions = {
  /** How each worker starts. */
  start: WorkerStart;
  /**
   * How long a call may wait for its response head once the worker is ready.
   * A call still waiting then fails with code `timeout` and counts against
   * the route. Without it, a route that hangs is never replaced.
   */
  callTimeoutMs?: number;
  /** How long starting a worker and its `ready` together may take. */
  readyTimeoutMs?: number;
};

/**
 * A `fetch` over a worker it starts on first use and replaces when the
 * worker's route stops carrying calls (SPEC §5.1). The anon-rpc crate runs
 * the replacement rule.
 */
export class ReplacingWorker {
  /** A standard `fetch`, bound so that it works as a free function. */
  readonly fetch: AnonFetch;

  #native: Binding.NativeWorker;

  constructor(options: ReplacingWorkerOptions) {
    const [start, bundle, provider] = startParts(options.start);
    const init = encodeReplacingInit({
      start,
      call_timeout_ms: options.callTimeoutMs,
      ready_timeout_ms: options.readyTimeoutMs,
    });
    this.#native = native(() => binding.NativeWorker.replacing(JSON.stringify(init), bundle, provider));
    this.fetch = (input, init) => fetchThrough(this.#native, input, init);
  }

  /** Start a worker if none is in use, without a call, and settle when it is ready. */
  async ready(): Promise<void> {
    await this.#native.ready().catch((error) => {
      throw rpcError(error);
    });
  }

  /** Close the worker in use; pending and later calls fail with code `closed`. */
  close(): void {
    this.#native.close();
  }
}

export type WorkerPoolOptions = ReplacingWorkerOptions & {
  /** The most workers alive at once, over every group and every spare. */
  maxWorkers: number;
  /** How many workers to keep started for groups that have none. Defaults to 0. */
  spare?: number;
  /** How long a group's worker may go with no call pending before it closes. */
  idleCloseMs?: number;
};

/** One isolation group of a WorkerPool: a `fetch` over a worker of its own. */
export type WorkerGroup = {
  /** A standard `fetch`, bound so that it works as a free function. */
  readonly fetch: AnonFetch;
  /** Start the group's worker without a call, and settle when it is ready. */
  ready(): Promise<void>;
  /** Close the group's worker and free its place; later calls fail with code `closed`. */
  close(): void;
};

/**
 * Workers for isolation groups under one budget (SPEC §5.2), run by the
 * anon-rpc crate. Each group is a replacing worker of its own, and the pool
 * counts every worker alive, spares included, against `maxWorkers`. Which
 * traffic shares a group is the host's policy.
 */
export class WorkerPool {
  #native: Binding.NativePool;
  #groups = new Map<string, WorkerGroup>();

  constructor(options: WorkerPoolOptions) {
    const [start, bundle, provider] = startParts(options.start);
    const init = encodePoolInit({
      start,
      max_workers: options.maxWorkers,
      spare: options.spare,
      idle_close_ms: options.idleCloseMs,
      call_timeout_ms: options.callTimeoutMs,
      ready_timeout_ms: options.readyTimeoutMs,
    });
    this.#native = native(() => binding.NativePool.create(JSON.stringify(init), bundle, provider));
  }

  /**
   * The group named `key`, made on first use; the same object until it is
   * closed. `idleCloseMs` replaces the pool's for a group this call makes.
   */
  group(key: string, options: { idleCloseMs?: number } = {}): WorkerGroup {
    let group = this.#groups.get(key);
    if (group) return group;
    const request = JSON.stringify(encodePoolGroup({ key, idle_close_ms: options.idleCloseMs }));
    const worker = native(() => this.#native.group(request));
    // Each group keeps its pool reachable, so a pool closes only once
    // neither it nor any of its groups is referenced.
    const pool = this;
    group = {
      fetch: (input, init) => fetchThrough(worker, input, init),
      ready: () =>
        worker.ready().catch((error) => {
          throw rpcError(error);
        }),
      close: () => {
        worker.close();
        if (pool.#groups.get(key) === group) pool.#groups.delete(key);
      },
    };
    this.#groups.set(key, group);
    return group;
  }

  /** Close every group and spare; waiting and later calls fail with code `closed`. */
  close(): void {
    this.#groups.clear();
    this.#native.close();
  }
}
