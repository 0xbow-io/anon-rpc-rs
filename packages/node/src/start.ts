// The options that start a worker, a replacing worker or a pool, and their
// wire form, for a host whose workers start in the Rust crate. `cargo xtask
// generate` copies this file into the packages that have such a host.

import type { AnonFetch } from "./plain-values.js";
import type { AnonRpcValue, NymCover, PoolGroup, PoolInit, ReplacingInit, WorkerStart as WireWorkerStart } from "./wire.g.js";

/**
 * A plain value (SPEC §9.4), as a forwarded fetch-init entry takes it: JSON,
 * plus `undefined`, `Uint8Array` and `ArrayBuffer`. Anything else makes the
 * `fetch` throw a `TypeError`.
 */
export type Value = AnonRpcValue;

/**
 * Where the Tor client keeps its state and directory cache, by default
 * `anon-rpc/tor-state` in the platform's local data directory and
 * `anon-rpc/tor-cache` in its cache directory, or on a phone the app's.
 */
export type TorConfig = {
  stateDir?: string;
  cacheDir?: string;
};

/** What a Nym and a Nox client both take. */
type MixnetConfig = {
  stateDir?: string;
  cacheDir?: string;
  /**
   * The most clients open at once, one for each isolation key. At the limit a
   * new key closes the client that has been idle longest, and waits when none
   * is idle. Defaults to the network's own limit.
   */
  maxClients?: number;
};

/**
 * Where the Nym client keeps its state and its verified directory, by
 * default `anon-rpc/nym-state` and `anon-rpc/nym-cache` beside the Tor
 * client's, and how it runs.
 */
export type NymConfig = MixnetConfig & {
  /**
   * How much cover traffic each open client sends. `full`, the default, is the
   * rate the network recommends. `reduced` saves battery and data, and hides
   * less about when calls run.
   */
  cover?: NymCover;
};

/**
 * Where the Nox client keeps its state and directory, by default
 * `anon-rpc/nox-state` and `anon-rpc/nox-cache` beside the Tor client's.
 * Nox is a demo network: a testnet of a few nodes that one team runs. Don't
 * rely on it for privacy.
 */
export type NoxConfig = MixnetConfig;

/**
 * How a replacing worker or a pool starts each worker: `{ tor: config }`,
 * `{ nym: config }` and `{ nox: config }` as the `AnonRpcWorker` function of
 * that name does, or `{ direct: true }` as `AnonRpcWorker.direct()` does, for
 * tests.
 */
export type WorkerStart = { tor: TorConfig } | { nym: NymConfig } | { nox: NoxConfig } | { direct: true };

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

/** What a group can set in place of its pool's options. */
export type WorkerGroupOptions = {
  /** How long the group's worker may go with no call pending before it closes. */
  idleCloseMs?: number;
  /** How long a call of the group may take once its worker is ready, to the end of its response body. */
  callTimeoutMs?: number;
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
 * The wire form of `start`. Every form `start` names crosses, so the crate
 * refuses a start that names more than one.
 */
export function wireStart(start: WorkerStart): WireWorkerStart {
  const wire: WireWorkerStart = {};
  if ("tor" in start) wire.tor = { state_dir: start.tor.stateDir, cache_dir: start.tor.cacheDir };
  if ("nym" in start) wire.nym = { ...wireMixnet(start.nym), cover: start.nym.cover };
  if ("nox" in start) wire.nox = wireMixnet(start.nox);
  if ("direct" in start) wire.direct = start.direct;
  return wire;
}

function wireMixnet(config: MixnetConfig) {
  return { state_dir: config.stateDir, cache_dir: config.cacheDir, max_clients: config.maxClients };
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

/** The wire form of the group `key` with `options`. */
export function poolGroup(key: string, options: WorkerGroupOptions): PoolGroup {
  return { key, idle_close_ms: options.idleCloseMs, call_timeout_ms: options.callTimeoutMs };
}
