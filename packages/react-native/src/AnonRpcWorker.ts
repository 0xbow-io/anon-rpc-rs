// The browser harness's `AnonRpcWorker` API over the Swift and Kotlin SDKs.

import native from "./NativeAnonRpc";
import {
  NULL_BODY_STATUSES,
  decodeAnonRpcValue,
  decodeBase64,
  decodeBufferedResponse,
  decodeFailure,
  decodeLogEntry,
  encodeBase64,
  encodeBufferedRequest,
  encodeTorInit,
  failureError,
  type AnonRpcValue,
  type LogEntry,
} from "./wire.g";
import { abortReason, copyForwardedEntries, type AnonFetch } from "./plain-values";
import { wireStart, type TorConfig } from "./start";

export { RpcError, type AnonRpcValue, type LogArg, type LogEntry, type LogLevel } from "./wire.g";

/** Throw the failure a synchronous native call returned, if it returned one. */
export function created(failure: string | null): void {
  if (failure !== null) throw failureError(decodeFailure(JSON.parse(failure)));
}

/**
 * The `RpcError` of a native rejection: its code, and the failure's details
 * (§8), which the native module passes as JSON in `userInfo.details`.
 */
export function rpcError(error: unknown): unknown {
  const code = (error as { code?: unknown } | null)?.code;
  if (!(error instanceof Error) || typeof code !== "string") return error;
  return failureError({ code, message: error.message, details: rejectionDetails(error) });
}

/** The details a native rejection carries; none when they are malformed. */
function rejectionDetails(error: Error): AnonRpcValue | undefined {
  const json = (error as { userInfo?: { details?: unknown } | null }).userInfo?.details;
  if (typeof json !== "string") return undefined;
  try {
    return decodeAnonRpcValue(JSON.parse(json));
  } catch {
    return undefined;
  }
}

let nextId = 1;

/** A new number for a native worker, pool or call, within the Java `int` Android reads it as. */
export function nextNativeId(): number {
  if (nextId > 0x7fffffff) throw new RangeError("this runtime has used every native id");
  return nextId++;
}

/**
 * The bytes of a request's body, or `null` without one. React Native's
 * `Request` has no `body` stream, and reads every body, an empty one
 * included, through a native `Blob` whose data can be released before the
 * read completes, so string and byte bodies are copied directly.
 */
async function requestBody(
  input: RequestInfo | URL,
  init: RequestInit | undefined,
  request: Request,
): Promise<Uint8Array | null> {
  const body = init?.body;
  if (body == null) return input instanceof Request ? new Uint8Array(await request.arrayBuffer()) : null;
  if (typeof body === "string") return new TextEncoder().encode(body);
  if (body instanceof ArrayBuffer) return new Uint8Array(body.slice(0));
  if (ArrayBuffer.isView(body)) return new Uint8Array(body.buffer.slice(body.byteOffset, body.byteOffset + body.byteLength));
  return new Uint8Array(await request.arrayBuffer());
}

/**
 * Start the native call numbered `callId` unless `signal` has aborted. When
 * `signal` aborts, the call is cancelled and the promise rejects at once with
 * the abort reason.
 */
function cancellable<T>(callId: number, signal: AbortSignal | null | undefined, start: () => Promise<T>): Promise<T> {
  if (signal?.aborted) return Promise.reject(abortReason(signal));
  const call = start();
  return new Promise<T>((resolve, reject) => {
    const cancel = () => {
      native.cancel(callId);
      reject(abortReason(signal!));
    };
    signal?.addEventListener("abort", cancel);
    call
      .then(resolve, (error: unknown) => reject(rpcError(error)))
      .finally(() => signal?.removeEventListener("abort", cancel));
  });
}

/** Send a standard fetch through native worker `id`. */
export async function fetchThrough(
  id: number,
  input: RequestInfo | URL,
  init?: RequestInit,
): Promise<Response> {
  // Copied before anything is awaited (§9.1); a Request carries no forwarded
  // entries, only init does, and one that is not plain rejects the fetch.
  const fields = copyForwardedEntries(init);
  const request = new Request(input as RequestInfo, init);
  const signal = init?.signal ?? request.signal;
  if (signal?.aborted) throw abortReason(signal);
  const body = await requestBody(input, init, request);
  const buffered = JSON.stringify(
    encodeBufferedRequest({
      head: {
        method: request.method,
        url: request.url,
        headers: [...(request.headers as unknown as Iterable<[string, string]>)],
        redirect: init?.redirect ?? (input instanceof Request ? input.redirect : undefined),
        fields,
      },
      body: body ? encodeBase64(body) : undefined,
    }),
  );
  const callId = nextNativeId();
  const response = decodeBufferedResponse(
    JSON.parse(await cancellable(callId, signal, () => native.fetch(id, callId, buffered))),
  );
  const bytes = NULL_BODY_STATUSES.includes(response.status) ? null : decodeBase64(response.body);
  const { url } = response;
  // React Native's `Response` takes its `url` as an option.
  const result = new Response(bytes, { status: response.status, headers: response.headers, url } as ResponseInit);
  if (result.url !== url) Object.defineProperty(result, "url", { value: url });
  return result;
}

export class AnonRpcWorker {
  ready: Promise<void>;
  /** A standard `fetch`, bound so that it works as a free function. */
  fetch: AnonFetch;

  #id = nextNativeId();

  /** A worker that sends its traffic over the native Tor client. */
  static tor(config: TorConfig = {}): AnonRpcWorker {
    const json = JSON.stringify(encodeTorInit(wireStart({ tor: config }).tor!));
    return new AnonRpcWorker((id) => native.createTor(id, json));
  }

  /**
   * A worker that sends every request straight from this device, without
   * Tor, as the Rust crate's `AnonRpcWorker::direct_for_tests` does. It is
   * for tests: run your code against local servers without bootstrapping
   * Tor. Its requests reach loopback and private networks, and it
   * anonymizes nothing.
   */
  static direct(): AnonRpcWorker {
    return new AnonRpcWorker((id) => native.createDirect(id));
  }

  /** Create native worker `#id` with `create`, which returns its failure or `null`. */
  private constructor(create: (id: number) => string | null) {
    created(create(this.#id));
    this.ready = native.ready(this.#id, nextNativeId()).catch((error) => {
      throw rpcError(error);
    });
    // A caller need not await `ready`; awaiting callers still observe a
    // rejection.
    this.ready.catch(() => {});
    this.fetch = this.#fetch.bind(this);
  }

  #fetch(input: RequestInfo | URL, init?: Parameters<AnonFetch>[1]): Promise<Response> {
    return fetchThrough(this.#id, input, init);
  }

  /**
   * The next log entry the worker produced, waiting for one if none is
   * retained. An abort consumes no entry: it cancels the native take, and an
   * entry the take already had is returned rather than lost.
   */
  async acceptLog(opts?: { signal?: AbortSignal }): Promise<LogEntry> {
    const signal = opts?.signal;
    if (signal?.aborted) throw abortReason(signal);
    const callId = nextNativeId();
    const cancel = () => native.cancel(callId);
    signal?.addEventListener("abort", cancel);
    try {
      return decodeLogEntry(JSON.parse(await native.acceptLog(this.#id, callId)));
    } catch (error) {
      throw signal?.aborted ? abortReason(signal) : rpcError(error);
    } finally {
      signal?.removeEventListener("abort", cancel);
    }
  }

  /** Stop the worker; pending and later calls fail with `closed`. */
  close(): void {
    native.close(this.#id);
  }
}
