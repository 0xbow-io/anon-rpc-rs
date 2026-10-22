// `@0xbow/anon-rpc-rs-node`: the browser harness's `AnonRpcWorker` API over the
// `anon-rpc` crate's embedded worker host and native Tor client.

import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import type * as Binding from "../native/binding.js";

import {
  NULL_BODY_STATUSES,
  decodeFailure,
  decodeLogEntry,
  decodeRpcCall,
  encodeAnonRpcValue,
  encodePoolGroup,
  encodePoolInit,
  encodeReplacingInit,
  encodeRequestHead,
  failureError,
  unsupported,
  type AnonRpcValue,
  type LogEntry,
  type WorkerStart as WireWorkerStart,
} from "./wire.g.js";

export { ErrorCode } from "./error-code.g.js";
export { RpcError, type AnonRpcValue, type LogArg, type LogEntry, type LogLevel } from "./wire.g.js";

/** The platforms with a native add-on, as napi-rs names them. */
const PLATFORMS = ["darwin-arm64", "darwin-x64", "linux-x64-gnu", "linux-arm64-gnu", "win32-x64-msvc"];

/** This process's platform, as napi-rs names it. */
function platform(): string {
  if (process.platform === "linux") {
    const report = process.report.getReport() as { header?: { glibcVersionRuntime?: string } };
    return `linux-${process.arch}-${report.header?.glibcVersionRuntime ? "gnu" : "musl"}`;
  }
  return process.platform === "win32" ? `win32-${process.arch}-msvc` : `${process.platform}-${process.arch}`;
}

/** The add-on: the in-repo build when present, else the platform package. */
function loadBinding(): typeof Binding {
  const name = platform();
  if (!PLATFORMS.includes(name)) {
    throw new Error(
      `@0xbow/anon-rpc-rs-node has no native add-on for ${name}; supported platforms: ${PLATFORMS.join(", ")}`,
    );
  }
  const require = createRequire(import.meta.url);
  const local = fileURLToPath(new URL(`../native/anon-rpc-node.${name}.node`, import.meta.url));
  return require(existsSync(local) ? local : `@0xbow/anon-rpc-rs-node-${name}`);
}

const binding = loadBinding();

/** A bundle hash as `WorkerInit.expectedWorkerHash` takes it. */
const WORKER_HASH = /^0x[0-9a-fA-F]{64}$/;

/** Minimal EIP-1193 provider: enough to read a specifier contract. */
export type RpcProvider = {
  request(args: { method: string; params?: unknown[] }): Promise<unknown>;
};

/**
 * A worker config: `null`, booleans, finite numbers, strings,
 * `Uint8Array`s, arrays, and plain objects of these.
 */
export type Value = AnonRpcValue;

/** Where a worker keeps its storage, and what its `fetch` may reach. */
export type HostOptions = {
  /**
   * The directory the worker's storage lives in, scoped within it to the
   * bundle's hash. Defaults to `<platform data dir>/anon-rpc/worker-storage`.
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

/** Where the Tor client keeps its state and directory cache. */
export type TorConfig = {
  /** Defaults to `<platform data dir>/anon-rpc/tor-state`. */
  stateDir?: string;
  /** Defaults to `<platform cache dir>/anon-rpc/tor-cache`. */
  cacheDir?: string;
};

/** The `RpcError` a native failure carries, or `error` itself. */
function rpcError(error: unknown): unknown {
  if (!(error instanceof Error)) return error;
  try {
    return failureError(decodeFailure(JSON.parse(error.message)));
  } catch {
    return error;
  }
}

function native<T>(f: () => T): T {
  try {
    return f();
  } catch (error) {
    throw rpcError(error);
  }
}

function configJson(config: Value | undefined): string | undefined {
  return config === undefined ? undefined : JSON.stringify(encodeAnonRpcValue(config));
}

/** A `Response` whose body reads from `response` as the caller pulls. */
function toResponse(response: Binding.NativeResponse, signal: AbortSignal): Response {
  const cancel = () => response.cancel();
  const done = () => signal.removeEventListener("abort", cancel);
  let body: ReadableStream<Uint8Array> | null = null;
  if (NULL_BODY_STATUSES.includes(response.status)) {
    response.cancel();
  } else {
    signal.addEventListener("abort", cancel, { once: true });
    body = new ReadableStream<Uint8Array>(
      {
        async pull(controller) {
          try {
            const chunk = await response.read();
            if (chunk === null) {
              done();
              controller.close();
            } else {
              controller.enqueue(new Uint8Array(chunk.buffer, chunk.byteOffset, chunk.byteLength));
            }
          } catch (error) {
            done();
            controller.error(signal.aborted ? signal.reason : rpcError(error));
          }
        },
        cancel() {
          done();
          response.cancel();
        },
      },
      { highWaterMark: 0 },
    );
  }
  const result = new Response(body, { status: response.status, headers: response.headers as [string, string][] });
  Object.defineProperty(result, "url", { value: response.url ?? "" });
  return result;
}

/** Feed `body` to the request as the request reads it. */
async function upload(body: ReadableStream<Uint8Array>, call: Binding.FetchCall): Promise<void> {
  const reader = body.getReader();
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) return call.finish();
      await call.write(Buffer.from(value.buffer, value.byteOffset, value.byteLength));
    }
  } catch (error) {
    call.abort();
    reader.cancel(error).catch(() => {});
  }
}

/** The add-on's form of `provider`: request JSON in, result JSON out. */
function providerFn(provider: RpcProvider): (json: string) => Promise<string> {
  return async (json) => {
    const { method, params } = decodeRpcCall(JSON.parse(json));
    return JSON.stringify((await provider.request({ method, params: params as unknown[] })) ?? null);
  };
}

/** Send a standard fetch through `worker`. */
async function fetchThrough(
  worker: Binding.NativeWorker,
  input: string | URL | Request,
  init?: RequestInit,
): Promise<Response> {
  // A stream body, or a `Request` input's body (which is only exposed as a
  // stream), streams; any other body is buffered so a redirect can resend it.
  const streamed =
    init?.body instanceof ReadableStream ||
    (init?.body === undefined && input instanceof Request && input.body !== null);
  const request = new Request(input, streamed ? ({ ...init, duplex: "half" } as RequestInit) : init);
  const signal = request.signal;
  signal.throwIfAborted();
  const bytes = streamed || request.body === null ? undefined : Buffer.from(await request.arrayBuffer());
  const head = JSON.stringify(
    encodeRequestHead({
      method: request.method,
      url: request.url,
      headers: [...request.headers],
      redirect: request.redirect,
    }),
  );
  const call = native(() => worker.fetch(head, bytes, streamed));
  const cancel = () => call.cancel();
  signal.addEventListener("abort", cancel, { once: true });
  if (streamed) void upload(request.body!, call);
  try {
    return toResponse(await call.response(), signal);
  } catch (error) {
    throw signal.aborted ? signal.reason : rpcError(error);
  } finally {
    signal.removeEventListener("abort", cancel);
  }
}

// The native worker a factory hands to the constructor.
let adopting: Binding.NativeWorker | undefined;

function adopt(worker: Binding.NativeWorker): AnonRpcWorker {
  adopting = worker;
  try {
    return new AnonRpcWorker(undefined as never);
  } finally {
    adopting = undefined;
  }
}

export class AnonRpcWorker {
  ready: Promise<void>;
  /** A standard `fetch`, bound so that it works as a free function. */
  fetch: typeof fetch;

  #native: Binding.NativeWorker;

  /** A worker that sends its traffic over the native Tor client. */
  static tor(config: TorConfig = {}): AnonRpcWorker {
    return adopt(binding.NativeWorker.tor(config.stateDir, config.cacheDir));
  }

  /** A worker from bundle bytes already in hand. */
  static bundle(bundle: Uint8Array, init: BundleInit = {}): AnonRpcWorker {
    return adopt(
      native(() =>
        binding.NativeWorker.fromBundle(
          Buffer.from(bundle),
          configJson(init.config),
          init.storageDir,
          init.allowPrivateNetworks ?? false,
        ),
      ),
    );
  }

  constructor(init: WorkerInit) {
    if (adopting) {
      this.#native = adopting;
    } else {
      const provider = init.preExisting?.rpcProvider;
      if (!provider) throw new TypeError("preExisting.rpcProvider is required to read the specifier");
      const chainId = init.specifierChainId;
      // As for a config the wire cannot carry: unsupported, before anything starts.
      if (chainId !== undefined && !(Number.isSafeInteger(chainId) && chainId > 0)) {
        throw unsupported(`specifierChainId must be a positive integer, got ${String(chainId)}`);
      }
      const expectedHash = init.expectedWorkerHash;
      if (expectedHash !== undefined && !(typeof expectedHash === "string" && WORKER_HASH.test(expectedHash))) {
        throw unsupported(`expectedWorkerHash must be 0x and 64 hex digits, got ${String(expectedHash)}`);
      }
      const request = providerFn(provider);
      this.#native = native(() =>
        binding.NativeWorker.fromAddress(
          init.address,
          configJson(init.config),
          init.storageDir,
          init.allowPrivateNetworks ?? false,
          chainId,
          expectedHash,
          request,
        ),
      );
    }
    this.ready = this.#native.ready().catch((error) => {
      throw rpcError(error);
    });
    // A caller need not await `ready`; awaiting callers still observe a
    // rejection.
    this.ready.catch(() => {});
    this.fetch = this.#fetch.bind(this);
  }

  #fetch(input: string | URL | Request, init?: RequestInit): Promise<Response> {
    return fetchThrough(this.#native, input, init);
  }

  /** The next log entry the worker produced, waiting for one if none is retained. */
  async acceptLog(opts?: { signal?: AbortSignal }): Promise<LogEntry> {
    const signal = opts?.signal;
    signal?.throwIfAborted();
    const call = this.#native.acceptLog();
    const cancel = () => call.cancel();
    signal?.addEventListener("abort", cancel, { once: true });
    try {
      return decodeLogEntry(JSON.parse(await call.entry()));
    } catch (error) {
      throw signal?.aborted ? signal.reason : rpcError(error);
    } finally {
      signal?.removeEventListener("abort", cancel);
    }
  }

  /** Stop the worker; pending and later calls fail with `closed`. */
  close(): void {
    this.#native.close();
  }
}

/**
 * How a replacing worker or a pool starts each worker: the options of one of
 * `AnonRpcWorker`'s constructors.
 */
export type WorkerStart = { tor: TorConfig } | { specifier: WorkerInit } | { bundle: Uint8Array; init?: BundleInit };

/**
 * The wire form of `start`, its bundle bytes, and the provider a specifier
 * start reads through. Every form `start` names crosses, so the crate refuses
 * a start that names more than one.
 */
function startParts(
  start: WorkerStart,
): [WireWorkerStart, Buffer | undefined, ((json: string) => Promise<string>) | undefined] {
  const wire: WireWorkerStart = {};
  let bundle: Buffer | undefined;
  let provider: ((json: string) => Promise<string>) | undefined;
  if ("tor" in start) wire.tor = { state_dir: start.tor.stateDir, cache_dir: start.tor.cacheDir };
  if ("bundle" in start) {
    const init = start.init ?? {};
    wire.bundle = { config: init.config, storage_dir: init.storageDir, allow_private_networks: init.allowPrivateNetworks };
    bundle = Buffer.from(start.bundle);
  }
  if ("specifier" in start) {
    const init = start.specifier;
    const rpcProvider = init.preExisting?.rpcProvider;
    if (!rpcProvider) throw new TypeError("preExisting.rpcProvider is required to read the specifier");
    wire.specifier = {
      address: init.address,
      config: init.config,
      specifier_chain_id: init.specifierChainId,
      expected_worker_hash: init.expectedWorkerHash,
      storage_dir: init.storageDir,
      allow_private_networks: init.allowPrivateNetworks,
    };
    provider = providerFn(rpcProvider);
  }
  return [wire, bundle, provider];
}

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
  readonly fetch: typeof fetch;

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
  readonly fetch: typeof fetch;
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
