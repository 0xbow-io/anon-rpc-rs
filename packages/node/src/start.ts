// The options that start a worker, a replacing worker or a pool, and their
// wire form, for a host whose workers start in the Rust crate. `cargo xtask
// generate` copies this file into the packages that have such a host.

import { copyPlainValue, type AnonFetch } from "./plain-values.js";
import type { AnonRpcValue, PoolInit, ReplacingInit, WorkerStart as WireWorkerStart } from "./wire.g.js";

/** Minimal EIP-1193 provider: enough to read a specifier contract. */
export type RpcProvider = {
  request(args: { method: string; params?: unknown[] }): Promise<unknown>;
};

/**
 * A plain value (SPEC §9.4), as a worker config and a forwarded fetch-init
 * entry take it: JSON, plus `undefined`, `Uint8Array` and `ArrayBuffer`.
 * Anything else makes the constructor, or the `fetch`, throw a `TypeError`.
 */
export type Value = AnonRpcValue;

/** Where a worker keeps its storage, and what its `fetch` may reach. */
export type HostOptions = {
  /**
   * The directory the worker's storage lives in, scoped within it to the
   * bundle's hash. Defaults to `anon-rpc/worker-storage` in the
   * platform's local data directory, or on a phone the app's.
   */
  storageDir?: string;
  /** Let the worker's `fetch` reach loopback and private networks. */
  allowPrivateNetworks?: boolean;
};

export type WorkerInit = HostOptions & {
  /** The specifier contract address. */
  address: string;
  /** Delivered to the worker as `anonRpcWorker.config`. */
  config?: Value;
  /**
   * The chain the specifier contract is published on, which is the chain
   * `rpcProvider` must answer for. When set, the worker asks the provider for
   * `eth_chainId` before reading the specifier, and `ready` fails with
   * `protocol-error` on any other chain. It does not limit the chains the
   * worker's fetches reach.
   */
  specifierChainId?: number;
  /**
   * The bundle hash this host requires, as `0x` and 64 hex digits. When set,
   * the worker compares it with the specifier's `workerHash()` before
   * fetching any bundle, and `ready` fails with `protocol-error` when they
   * differ.
   */
  expectedWorkerHash?: string;
  preExisting?: {
    /** Reads the specifier contract. */
    rpcProvider?: RpcProvider;
  };
};

export type BundleInit = HostOptions & {
  /** Delivered to the worker as `anonRpcWorker.config`. */
  config?: Value;
};

/**
 * Where the Tor client keeps its state and directory cache, by default
 * `anon-rpc/tor-state` in the platform's local data directory and
 * `anon-rpc/tor-cache` in its cache directory, or on a phone the app's.
 */
export type TorConfig = {
  stateDir?: string;
  cacheDir?: string;
};

/**
 * How a replacing worker or a pool starts each worker: the options of one of
 * `AnonRpcWorker`'s constructors. `{ direct: true }` starts each as
 * `AnonRpcWorker.direct()` does, for tests.
 */
export type WorkerStart =
  | { tor: TorConfig }
  | { direct: true }
  | { specifier: WorkerInit }
  | { bundle: Uint8Array; init?: BundleInit };

export type ReplacingWorkerOptions = {
  /** How each worker starts. */
  start: WorkerStart;
  /**
   * How long a call may take once the worker is ready, to the end of its
   * response body. A call with no response head by then fails with code
   * `timeout`, and without an isolation key it counts against the route; a
   * body still open then errors with code `timeout`. Without it, a route that
   * hangs after the worker's first answer is never replaced.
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
  readonly fetch: AnonFetch;
  /** Start the group's worker without a call, and settle when it is ready. */
  ready(): Promise<void>;
  /** Close the group's worker and free its place; later calls fail with code `closed`. */
  close(): void;
};

/**
 * The wire form of `start`, its bundle bytes, and the provider a specifier
 * start reads through. Every form `start` names crosses, so the crate refuses
 * a start that names more than one.
 */
export function startParts(start: WorkerStart): [WireWorkerStart, Uint8Array | undefined, RpcProvider | undefined] {
  const wire: WireWorkerStart = {};
  let bundle: Uint8Array | undefined;
  let provider: RpcProvider | undefined;
  if ("tor" in start) wire.tor = { state_dir: start.tor.stateDir, cache_dir: start.tor.cacheDir };
  if ("direct" in start) wire.direct = start.direct;
  if ("bundle" in start) {
    const init = start.init ?? {};
    wire.bundle = { config: copyPlainValue(init.config, "config"), storage_dir: init.storageDir, allow_private_networks: init.allowPrivateNetworks };
    bundle = start.bundle;
  }
  if ("specifier" in start) {
    const init = start.specifier;
    provider = init.preExisting?.rpcProvider;
    if (!provider) throw new TypeError("preExisting.rpcProvider is required to read the specifier");
    wire.specifier = {
      address: init.address,
      config: copyPlainValue(init.config, "config"),
      specifier_chain_id: init.specifierChainId,
      expected_worker_hash: init.expectedWorkerHash,
      storage_dir: init.storageDir,
      allow_private_networks: init.allowPrivateNetworks,
    };
  }
  return [wire, bundle, provider];
}

/** The wire form of a replacing worker's options, starting each worker as `start` says. */
export function replacingInit(start: WireWorkerStart, options: ReplacingWorkerOptions): ReplacingInit {
  return { start, call_timeout_ms: options.callTimeoutMs, ready_timeout_ms: options.readyTimeoutMs };
}

/** The wire form of a pool's options, starting each worker as `start` says. */
export function poolInit(start: WireWorkerStart, options: WorkerPoolOptions): PoolInit {
  return {
    ...replacingInit(start, options),
    max_workers: options.maxWorkers,
    spare: options.spare,
    idle_close_ms: options.idleCloseMs,
  };
}
