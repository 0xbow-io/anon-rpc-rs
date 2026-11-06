// ReplacingWorker and WorkerPool (SPEC §5.1, §5.2), run by the anon-rpc crate.

import type * as Binding from "../native/binding.js";
import type { AnonFetch } from "./plain-values.js";
import {
  poolInit,
  replacingInit,
  type ReplacingWorkerOptions,
  type WorkerGroup,
  type WorkerPoolOptions,
} from "./start.js";
import { encodePoolGroup, encodePoolInit, encodeReplacingInit } from "./wire.g.js";
import { binding, fetchThrough, native, nativeStart, rpcError } from "./worker.js";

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
    const [start, bundle, provider] = nativeStart(options.start);
    const init = encodeReplacingInit(replacingInit(start, options));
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
    const [start, bundle, provider] = nativeStart(options.start);
    const init = encodePoolInit(poolInit(start, options));
    this.#native = native(() => binding.NativePool.create(JSON.stringify(init), bundle, provider));
  }

  /**
   * The group named `key`, made on first use; the same object until it is
   * closed. `idleCloseMs` replaces the pool's for a group this call makes.
   */
  group(key: string, options: { idleCloseMs?: number } = {}): WorkerGroup {
    // Asked of the pool every time, so that a closed or refused pool throws.
    const request = JSON.stringify(encodePoolGroup({ key, idle_close_ms: options.idleCloseMs }));
    const worker = native(() => this.#native.group(request));
    let group = this.#groups.get(key);
    if (group) return group;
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
