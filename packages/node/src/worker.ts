// `AnonRpcWorker` over the `anon-rpc` crate's native Tor client, and what the
// pools in pool.ts share with it.

import * as Binding from "./native.js";

import {
  NULL_BODY_STATUSES,
  decodeFailure,
  decodeLogEntry,
  encodeRequestHead,
  encodeNoxInit,
  encodeNymInit,
  encodeTorInit,
  failureError,
  type LogEntry,
} from "./wire.g.js";
import { copyForwardedEntries, type AnonFetch } from "./plain-values.js";
import { wireStart, type NoxConfig, type NymConfig, type TorConfig } from "./start.js";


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
function toResponse(response: Binding.NativeResponse, signal: AbortSignal | undefined): Response {
  // An abort that landed as the head arrived fails the fetch, as fetch does.
  if (signal?.aborted) {
    response.cancel();
    throw signal.reason;
  }
  const cancel = () => response.cancel();
  const done = () => signal?.removeEventListener("abort", cancel);
  let body: ReadableStream<Uint8Array> | null = null;
  if (NULL_BODY_STATUSES.includes(response.status)) {
    response.cancel();
  } else {
    signal?.addEventListener("abort", cancel, { once: true });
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
            controller.error(signal?.aborted ? signal.reason : rpcError(error));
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

/** The methods Fetch writes in uppercase from any letter case, and those it refuses. */
const NORMALIZED_METHODS: ReadonlySet<string> = new Set(["DELETE", "GET", "HEAD", "OPTIONS", "POST", "PUT"]);
const FORBIDDEN_METHODS: ReadonlySet<string> = new Set(["CONNECT", "TRACE", "TRACK"]);
const METHOD_TOKEN = /^[!#$%&'*+\-.^_`|~0-9A-Za-z]+$/;
const REDIRECTS: ReadonlySet<string> = new Set(["follow", "error", "manual"]);
/** The `RequestInit` members a `Request` reads that a plain request leaves unset. */
const REQUEST_ONLY_KEYS = [
  "referrer",
  "referrerPolicy",
  "mode",
  "credentials",
  "cache",
  "integrity",
  "keepalive",
  "window",
  "duplex",
  "priority",
  "dispatcher",
] as const;

/** A request as `new Request` would make it, made without one. */
interface PlainRequest {
  method: string;
  url: string;
  headers: [string, string][];
  redirect: NonNullable<RequestInit["redirect"]>;
  signal: AbortSignal | undefined;
  bytes: Buffer | undefined;
}

/**
 * The request `new Request(input, init)` makes, for a string or URL input
 * with no body or a string or byte body, and no member beyond method,
 * headers, body, redirect and signal. Undefined for any other request, and
 * for one that `new Request` refuses, so that it throws its own error.
 */
export function plainRequest(input: string | URL | Request, init: RequestInit | undefined): PlainRequest | undefined {
  if (typeof input !== "string" && !(input instanceof URL)) return undefined;
  const members = (init ?? {}) as Record<string, unknown>;
  if (REQUEST_ONLY_KEYS.some((key) => members[key] !== undefined)) return undefined;
  const body = init?.body;
  let bytes: Buffer | undefined;
  if (typeof body === "string") bytes = Buffer.from(body);
  else if (body instanceof ArrayBuffer) bytes = Buffer.from(new Uint8Array(body));
  else if (ArrayBuffer.isView(body)) bytes = Buffer.from(new Uint8Array(body.buffer, body.byteOffset, body.byteLength));
  else if (body != null) return undefined;
  let method = init?.method ?? "GET";
  if (typeof method !== "string") return undefined;
  const upper = method.toUpperCase();
  if (NORMALIZED_METHODS.has(upper)) method = upper;
  else if (!METHOD_TOKEN.test(method) || FORBIDDEN_METHODS.has(upper)) return undefined;
  if (body != null && (method === "GET" || method === "HEAD")) return undefined;
  const redirect = init?.redirect ?? "follow";
  if (!REDIRECTS.has(redirect)) return undefined;
  const signal = init?.signal ?? undefined;
  if (signal !== undefined && !(signal instanceof AbortSignal)) return undefined;
  let url: URL;
  try {
    url = new URL(input);
  } catch {
    return undefined;
  }
  if (url.username !== "" || url.password !== "") return undefined;
  const headers = new Headers(init?.headers);
  if (typeof body === "string" && !headers.has("content-type")) headers.set("content-type", "text/plain;charset=UTF-8");
  return { method, url: url.href, headers: [...headers], redirect, signal, bytes };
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
  const plain = plainRequest(input, init);
  if (plain) {
    plain.signal?.throwIfAborted();
    const head = JSON.stringify(
      encodeRequestHead({
        method: plain.method,
        url: plain.url,
        headers: plain.headers,
        redirect: plain.redirect,
        fields,
      }),
    );
    return send(worker, head, plain.bytes, undefined, plain.signal);
  }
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
  return send(worker, head, bytes, streamed ? request.body! : undefined, signal);
}

async function send(
  worker: Binding.NativeWorker,
  head: string,
  bytes: Buffer | undefined,
  stream: ReadableStream<Uint8Array> | undefined,
  signal: AbortSignal | undefined,
): Promise<Response> {
  const call = native(() => worker.fetch(head, bytes, stream !== undefined));
  const cancel = () => call.cancel();
  signal?.addEventListener("abort", cancel, { once: true });
  if (stream) void upload(stream, call);
  try {
    return toResponse(await call.response(), signal);
  } catch (error) {
    throw signal?.aborted ? signal.reason : rpcError(error);
  } finally {
    signal?.removeEventListener("abort", cancel);
  }
}

export class AnonRpcWorker {
  ready: Promise<void>;
  /** A standard `fetch`, bound so that it works as a free function. */
  fetch: AnonFetch;

  #native: Binding.NativeWorker;

  /** A worker that sends its traffic over the native Tor client. */
  static tor(config: TorConfig = {}): AnonRpcWorker {
    const json = JSON.stringify(encodeTorInit(wireStart({ tor: config }).tor!));
    return new AnonRpcWorker(native(() => binding.NativeWorker.tor(json)));
  }

  /** A worker that sends its traffic over the native Nym client. */
  static nym(config: NymConfig = {}): AnonRpcWorker {
    const json = JSON.stringify(encodeNymInit(wireStart({ nym: config }).nym!));
    return new AnonRpcWorker(native(() => binding.NativeWorker.nym(json)));
  }

  /**
   * A worker that sends its traffic over the native client of the Nox demo
   * network, a testnet of a few nodes that one team runs. Don't rely on it
   * for privacy.
   */
  static nox(config: NoxConfig = {}): AnonRpcWorker {
    const json = JSON.stringify(encodeNoxInit(wireStart({ nox: config }).nox!));
    return new AnonRpcWorker(native(() => binding.NativeWorker.nox(json)));
  }

  /**
   * A worker that sends every call straight from this device, without Tor,
   * as the Rust crate's `direct_for_tests` does. It is for tests: point your
   * code at local servers without bootstrapping Tor. Its `fetch` reaches
   * loopback and private networks, and it anonymizes nothing.
   */
  static direct(): AnonRpcWorker {
    return new AnonRpcWorker(native(() => binding.NativeWorker.direct()));
  }

  private constructor(worker: Binding.NativeWorker) {
    this.#native = worker;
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
