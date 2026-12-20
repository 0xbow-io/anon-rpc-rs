// `AnonRpcWorker` over the `anon-rpc` crate's embedded worker host and native
// Tor client, and what the pools in pool.ts share with it.

import * as Binding from "./native.js";

import {
  NULL_BODY_STATUSES,
  decodeFailure,
  decodeLogEntry,
  decodeRpcCall,
  encodeRequestHead,
  encodeSpecifierInit,
  encodeTorInit,
  encodeWorkerSettings,
  failureError,
  type LogEntry,
  type WorkerStart as WireWorkerStart,
} from "./wire.g.js";
import { copyForwardedEntries, type AnonFetch } from "./plain-values.js";
import { startParts, type BundleInit, type RpcProvider, type TorConfig, type WorkerInit, type WorkerStart } from "./start.js";


export const binding = Binding;

/** The `RpcError` a native failure carries, or `error` itself. */
export function rpcError(error: unknown): unknown {
  if (!(error instanceof Error)) return error;
  try {
    return failureError(decodeFailure(JSON.parse(error.message)));
  } catch {
    return error;
  }
}

export function native<T>(f: () => T): T {
  try {
    return f();
  } catch (error) {
    throw rpcError(error);
  }
}

/** A `Response` whose body reads from `response` as the caller pulls. */
function toResponse(response: Binding.NativeResponse, signal: AbortSignal): Response {
  // An abort that landed as the head arrived fails the fetch, as fetch does.
  if (signal.aborted) {
    response.cancel();
    throw signal.reason;
  }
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
  Object.defineProperty(result, "url", { value: response.url });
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
    reader.cancel(rpcError(error)).catch(() => {});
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
export async function fetchThrough(
  worker: Binding.NativeWorker,
  input: string | URL | Request,
  init?: RequestInit,
): Promise<Response> {
  // Copied before anything is awaited (§9.1); a Request carries no forwarded
  // entries, only init does, and one that is not plain rejects the fetch.
  const fields = copyForwardedEntries(init);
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
      fields,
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
  fetch: AnonFetch;

  #native: Binding.NativeWorker;

  /** A worker that sends its traffic over the native Tor client. */
  static tor(config: TorConfig = {}): AnonRpcWorker {
    const [start] = nativeStart({ tor: config });
    const json = JSON.stringify(encodeTorInit(start.tor!));
    return adopt(native(() => binding.NativeWorker.tor(json)));
  }

  /**
   * A worker that sends every call straight from this device, without Tor,
   * as the Rust crate's `direct_for_tests` does. It is for tests: point your
   * code at local servers without bootstrapping Tor. Its `fetch` reaches
   * loopback and private networks, and it anonymizes nothing.
   */
  static direct(): AnonRpcWorker {
    return adopt(native(() => binding.NativeWorker.direct()));
  }

  /** A worker from bundle bytes already in hand. */
  static bundle(bundle: Uint8Array, init: BundleInit = {}): AnonRpcWorker {
    const [start, bytes] = nativeStart({ bundle, init });
    const json = JSON.stringify(encodeWorkerSettings(start.bundle!));
    return adopt(native(() => binding.NativeWorker.fromBundle(bytes!, json)));
  }

  constructor(init: WorkerInit) {
    if (adopting) {
      this.#native = adopting;
    } else {
      const [start, , provider] = nativeStart({ specifier: init });
      const json = JSON.stringify(encodeSpecifierInit(start.specifier!));
      this.#native = native(() => binding.NativeWorker.fromAddress(json, provider!));
    }
    this.ready = this.#native.ready().catch((error) => {
      throw rpcError(error);
    });
    // A caller need not await `ready`; awaiting callers still observe a
    // rejection.
    this.ready.catch(() => {});
    this.fetch = this.#fetch.bind(this);
  }

  #fetch(input: string | URL | Request, init?: Parameters<AnonFetch>[1]): Promise<Response> {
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
 * `start` as the add-on takes it: its wire form, its bundle bytes, and the
 * provider a specifier start reads through.
 */
export function nativeStart(
  start: WorkerStart,
): [WireWorkerStart, Buffer | undefined, ((json: string) => Promise<string>) | undefined] {
  const [wire, bundle, provider] = startParts(start);
  return [wire, bundle && Buffer.from(bundle), provider && providerFn(provider)];
}
