// ReplacingWorker and WorkerPool over the Swift and Kotlin SDKs, whose
// anon-rpc crate runs the replacement rule and the budget (SPEC §5.1, §5.2).

import native from "./NativeAnonRpc";
import {
  fetchThrough,
  forgetProvider,
  nextNativeId,
  rpcError,
  serveProvider,
  type BundleInit,
  type RpcProvider,
  type TorConfig,
  type WorkerInit,
} from "./AnonRpcWorker";
import {
  encodeBase64,
  encodePoolGroup,
  encodePoolInit,
  encodeReplacingInit,
  type WorkerStart as WireWorkerStart,
} from "./wire.g";

/**
 * How a replacing worker or a pool starts each worker: the options of one of
 * `AnonRpcWorker`'s constructors.
 */
export type WorkerStart = { tor: TorConfig } | { specifier: WorkerInit } | { bundle: Uint8Array; init?: BundleInit };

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
  readonly fetch: typeof fetch;
  /** Start the group's worker without a call, and settle when it is ready. */
  ready(): Promise<void>;
  /** Close the group's worker and free its place; later calls fail with code `closed`. */
  close(): void;
};

/**
 * The wire form of `start`, its bundle as base64, and the provider a
 * specifier start reads through. Every form `start` names crosses, so the
 * crate refuses a start that names more than one.
 */
function startParts(start: WorkerStart): [WireWorkerStart, string | null, RpcProvider | undefined] {
  const wire: WireWorkerStart = {};
  let bundle: string | null = null;
  let provider: RpcProvider | undefined;
  if ("tor" in start) wire.tor = { state_dir: start.tor.stateDir, cache_dir: start.tor.cacheDir };
  if ("bundle" in start) {
    const init = start.init ?? {};
    wire.bundle = { config: init.config, storage_dir: init.storageDir, allow_private_networks: init.allowPrivateNetworks };
    bundle = encodeBase64(start.bundle);
  }
  if ("specifier" in start) {
    const init = start.specifier;
    provider = init.preExisting?.rpcProvider;
    if (!provider) throw new TypeError("preExisting.rpcProvider is required to read the specifier");
    wire.specifier = {
      address: init.address,
      config: init.config,
      specifier_chain_id: init.specifierChainId,
      expected_worker_hash: init.expectedWorkerHash,
      storage_dir: init.storageDir,
      allow_private_networks: init.allowPrivateNetworks,
    };
  }
  return [wire, bundle, provider];
}

/** `created`, its failure made this package's RpcError, with no unhandled rejection. */
function settled(created: Promise<void>): Promise<void> {
  const result = created.catch((error) => {
    throw rpcError(error);
  });
  result.catch(() => {});
  return result;
}

/** Wait for native worker `id`, created once `created` settles, to be ready. */
async function ready(id: number, created: Promise<void>): Promise<void> {
  await created;
  await native.ready(id).catch((error) => {
    throw rpcError(error);
  });
}

/** A `fetch` over a worker it starts on first use and replaces when the worker's route stops carrying calls. */
export class ReplacingWorker {
  /** A standard `fetch`, bound so that it works as a free function. */
  readonly fetch: typeof fetch;

  #id = nextNativeId();
  #created: Promise<void>;

  constructor(options: ReplacingWorkerOptions) {
    const [start, bundle, provider] = startParts(options.start);
    const init = JSON.stringify(
      encodeReplacingInit({ start, call_timeout_ms: options.callTimeoutMs, ready_timeout_ms: options.readyTimeoutMs }),
    );
    if (provider) serveProvider(this.#id, provider);
    this.#created = settled(native.createReplacing(this.#id, init, bundle));
    this.fetch = (input, init) => fetchThrough(this.#id, this.#created, input, init);
  }

  /** Start a worker if none is in use, without a call, and settle when it is ready. */
  ready(): Promise<void> {
    return ready(this.#id, this.#created);
  }

  /** Close the worker in use; pending and later calls fail with code `closed`. */
  close(): void {
    forgetProvider(this.#id);
    this.#created.then(
      () => native.close(this.#id),
      () => {},
    );
  }
}

/**
 * Workers for isolation groups under one budget. Each group is a replacing
 * worker of its own, and the pool counts every worker alive, spares
 * included, against `maxWorkers`. Which traffic shares a group is the host's
 * policy.
 */
export class WorkerPool {
  #id = nextNativeId();
  #created: Promise<void>;
  #groups = new Map<string, WorkerGroup>();

  constructor(options: WorkerPoolOptions) {
    const [start, bundle, provider] = startParts(options.start);
    const init = JSON.stringify(
      encodePoolInit({
        start,
        max_workers: options.maxWorkers,
        spare: options.spare,
        idle_close_ms: options.idleCloseMs,
        call_timeout_ms: options.callTimeoutMs,
        ready_timeout_ms: options.readyTimeoutMs,
      }),
    );
    if (provider) serveProvider(this.#id, provider);
    this.#created = settled(native.createPool(this.#id, init, bundle));
  }

  /**
   * The group named `key`, made on first use; the same object until it is
   * closed. `idleCloseMs` replaces the pool's for a group this call makes.
   */
  group(key: string, options: { idleCloseMs?: number } = {}): WorkerGroup {
    const existing = this.#groups.get(key);
    if (existing) return existing;
    const id = nextNativeId();
    const request = JSON.stringify(encodePoolGroup({ key, idle_close_ms: options.idleCloseMs }));
    const created = settled(this.#created.then(() => native.poolGroup(this.#id, id, request)));
    const groups = this.#groups;
    const group: WorkerGroup = {
      fetch: (input, init) => fetchThrough(id, created, input, init),
      ready: () => ready(id, created),
      close: () => {
        created.then(
          () => native.close(id),
          () => {},
        );
        if (groups.get(key) === group) groups.delete(key);
      },
    };
    groups.set(key, group);
    return group;
  }

  /** Close every group and spare; waiting and later calls fail with code `closed`. */
  close(): void {
    this.#groups.clear();
    forgetProvider(this.#id);
    this.#created.then(
      () => native.closePool(this.#id),
      () => {},
    );
  }
}
