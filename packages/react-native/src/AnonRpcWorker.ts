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
  encodeNoxInit,
  encodeNymInit,
  encodeTorInit,
  failureError,
  type AnonRpcValue,
  type LogEntry,
} from "./wire.g";
import { abortReason, copyForwardedEntries, type AnonFetch } from "./plain-values";
import { wireStart, type NoxConfig, type NymConfig, type TorConfig } from "./start";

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

/** A request body as it crosses: text when it is a well-formed string, bytes otherwise. */
type RequestBody = { text: string } | { bytes: Uint8Array } | null;

/** A code unit of a surrogate pair without its partner, which UTF-8 cannot carry. */
const LONE_SURROGATE = /[\uD800-\uDBFF](?![\uDC00-\uDFFF])|(?:^|[^\uD800-\uDBFF])[\uDC00-\uDFFF]/;

let encoder: TextEncoder | undefined;

/** The UTF-8 bytes of `text`, which holds no lone surrogate. */
function utf8(text: string): Uint8Array {
  encoder ??= new TextEncoder();
  return encoder.encode(text);
}

/**
 * A request's body, or `null` without one. React Native's `Request` has no
 * `body` stream, and reads every body, an empty one included, through a
 * native `Blob` whose data can be released before the read completes, so
 * string and byte bodies are copied directly, without a promise. A string
 * crosses as text unless it holds a lone surrogate, which `TextEncoder`
 * replaces as before. Any other body is read from `request`.
 */
function requestBody(
  input: RequestInfo | URL,
  init: RequestInit | undefined,
  request: Request,
): RequestBody | Promise<RequestBody> {
  const body = init?.body;
  if (body == null) return input instanceof Request ? readBody(request) : null;
  if (typeof body === "string") return LONE_SURROGATE.test(body) ? { bytes: utf8(body) } : { text: body };
  if (body instanceof ArrayBuffer) return { bytes: new Uint8Array(body.slice(0)) };
  if (ArrayBuffer.isView(body)) {
    return { bytes: new Uint8Array(body.buffer.slice(body.byteOffset, body.byteOffset + body.byteLength)) };
  }
  return readBody(request);
}

async function readBody(request: Request): Promise<RequestBody> {
  return { bytes: new Uint8Array(await request.arrayBuffer()) };
}

/** Whether `headers` has a `Content-Type`; pairs are read without building a `Headers`. */
function typed(headers: HeadersInit | undefined): boolean {
  if (!Array.isArray(headers)) return new Headers(headers).has("content-type");
  for (const [name] of headers) if (name.toLowerCase() === "content-type") return true;
  return false;
}

/** The body text of a `TextResponse`, under a key that no listing shows. */
const TEXT = Symbol("text");

type TextResponseClass = new (text: string, init: ResponseInit & { url: string }) => Response;

let textBase: typeof Response | undefined;
let textClass: TextResponseClass | undefined;

/**
 * A `Response` over a body that arrived as text, as a subclass of the
 * platform's `Response`, made again when the platform's changes.
 * `text()` and `json()` read the string without a pass over its bytes, a
 * leading byte order mark dropped as UTF-8 decoding drops it;
 * `arrayBuffer()` encodes the string, so the bytes are the body's own. A
 * string body would add a `Content-Type` that the response lacked, so it is
 * removed, and `clone()` builds the same kind of response.
 */
function textResponse(text: string, init: ResponseInit & { url: string }): Response {
  if (textBase !== Response || textClass === undefined) {
    textBase = Response;
    textClass = class TextResponse extends Response {
      [TEXT]: string;
      constructor(body: string, options: ResponseInit & { url: string }) {
        super(body, options);
        this[TEXT] = body;
        if (!typed(options.headers)) this.headers.delete("content-type");
      }
      override text(): Promise<string> {
        const body = this[TEXT];
        return super.text().then(() => (body.charCodeAt(0) === 0xfeff ? body.slice(1) : body));
      }
      override json(): Promise<unknown> {
        return this.text().then((decoded) => JSON.parse(decoded) as unknown);
      }
      override arrayBuffer(): Promise<ArrayBuffer> {
        const body = this[TEXT];
        return super.text().then(() => {
          const bytes = utf8(body);
          return (bytes.buffer.byteLength === bytes.byteLength ? bytes.buffer : bytes.slice().buffer) as ArrayBuffer;
        });
      }
      override clone(): Response {
        super.clone();
        return textResponse(this[TEXT], { status: this.status, headers: this.headers, url: this.url });
      }
    } as unknown as TextResponseClass;
  }
  return new textClass(text, init);
}

/**
 * Start the native call numbered `callId` unless `signal` has aborted. When
 * `signal` aborts, the call is cancelled and the promise rejects at once with
 * the abort reason.
 */
function cancellable<T>(callId: number, signal: AbortSignal, start: () => Promise<T>): Promise<T> {
  if (signal.aborted) return Promise.reject(abortReason(signal));
  const call = start();
  return new Promise<T>((resolve, reject) => {
    const cancel = () => {
      native.cancel(callId);
      reject(abortReason(signal));
    };
    signal.addEventListener("abort", cancel);
    call
      .then(resolve, (error: unknown) => reject(rpcError(error)))
      .finally(() => signal.removeEventListener("abort", cancel));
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
  // A Request made from a string has a signal of its own that never aborts.
  const signal = init?.signal ?? (input instanceof Request ? input.signal : undefined);
  if (signal?.aborted) throw abortReason(signal);
  const pending = requestBody(input, init, request);
  const body = pending instanceof Promise ? await pending : pending;
  const sent: [string, string][] = [];
  request.headers.forEach((value, name) => sent.push([name, value]));
  const buffered = JSON.stringify(
    encodeBufferedRequest({
      head: {
        method: request.method,
        url: request.url,
        headers: sent,
        redirect: init?.redirect ?? (input instanceof Request ? input.redirect : undefined),
        fields,
      },
      body: body && "bytes" in body ? encodeBase64(body.bytes) : undefined,
      text: body && "text" in body ? body.text : undefined,
      text_response: true,
    }),
  );
  const callId = nextNativeId();
  let json: string;
  if (signal == null) {
    const call = native.fetch(id, callId, buffered);
    try {
      json = await call;
    } catch (error) {
      throw rpcError(error);
    }
  } else {
    json = await cancellable(callId, signal, () => native.fetch(id, callId, buffered));
  }
  const response = decodeBufferedResponse(JSON.parse(json));
  const { status, headers, url } = response;
  // React Native's `Response` takes its `url` as an option.
  const options = { status, headers, url } as ResponseInit & { url: string };
  const empty = NULL_BODY_STATUSES.includes(status);
  const result =
    !empty && response.text !== undefined
      ? textResponse(response.text, options)
      : new Response(empty ? null : decodeBase64(response.body), options);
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

  /** A worker that sends its traffic over the native Nym client. */
  static nym(config: NymConfig = {}): AnonRpcWorker {
    const json = JSON.stringify(encodeNymInit(wireStart({ nym: config }).nym!));
    return new AnonRpcWorker((id) => native.createNym(id, json));
  }

  /**
   * A worker that sends its traffic over the native client of the Nox demo
   * network, a testnet of a few nodes that one team runs. Don't rely on it
   * for privacy.
   */
  static nox(config: NoxConfig = {}): AnonRpcWorker {
    const json = JSON.stringify(encodeNoxInit(wireStart({ nox: config }).nox!));
    return new AnonRpcWorker((id) => native.createNox(id, json));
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
