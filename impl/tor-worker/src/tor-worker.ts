// The anon-rpc Tor worker (SPEC.md §3.2): the first-party Tor client in
// WebAssembly (crates/anon-rpc-tor-wasm), and this glue. The module is a
// state machine that does no I/O: it asks for streams, storage, timers and
// logs as actions, and this file carries each one out with the capability
// API and hands the module what happened. Each Tor channel and each gateway
// exchange is a KPS stream to a gateway that speaks tor-js-gateway's
// PROTOCOL.md, opened on one KPS connection per gateway, as tor-js does.
// Each fetch call goes to the module, which carries it as HTTP/1.1, over TLS
// for https, on a Tor stream, and answers with the response head, body
// pieces, and an end. A trap in the module fails the worker.

import type { AnonFetchResponse, AnonRpcWorkerApi, FetchCall, HeaderList, KpsConn, KpsStream } from "./spec-types.js";
import { steadyClock } from "./clock.js";
import { isolationKey } from "./isolation.js";
import { WasmAbi as Abi } from "../../../libs/host-glue/crates/wasm-abi/js/wasm_abi.js";
import packedModule from "../build/anon_rpc_tor_wasm.wasm.deflate";

declare const anonRpcWorker: AnonRpcWorkerApi;

// The seed the module's DRBG starts from: anon_rpc_tor::rng::SEED_LEN.
const SEED_LEN = 64;
// The actions one event can leave: crate::driver::ACTIONS_MAX.
const ACTIONS_MAX = 65_600;
const LOADED_ABSENT = 0;
const LOADED_PRESENT = 1;
const LOADED_FAILED = 2;
// The largest stored value the module takes: crate::driver::STORED_VALUE_LEN_MAX.
const STORED_VALUE_LEN_MAX = (64 << 20) + 28;
const TAG = {
  open: 1,
  write: 2,
  closeWrite: 3,
  close: 4,
  load: 5,
  store: 6,
  wakeAt: 7,
  log: 8,
  ready: 9,
  failed: 10,
  respond: 11,
  body: 12,
  finish: 13,
  callFailed: 14,
  remove: 15,
} as const;
// The request body the module takes: crate::http::REQUEST_BODY_LEN_MAX.
const REQUEST_BODY_LEN_MAX = 512 << 10;
// The body queue's mark, the module's unread cap on HTTP/1.1
// (crate::route::UNREAD_BYTES_MAX). On HTTP/2 the queue can grow to the
// stream window, which grows to http2::STREAM_WINDOW_BYTES_MAX (1 MiB).
const BODY_MARK_BYTES = 128 << 10;
// Reads go back to the module in batches of a quarter of that window.
const READ_BATCH_BYTES = BODY_MARK_BYTES / 4;
const SCHEMES: Record<string, number> = { "http:": 0, "https:": 1 };
const DEFAULT_PORTS: Record<string, number> = { "http:": 80, "https:": 443 };
const ISOLATION_ABSENT = 0;
const ISOLATION_PRESENT = 1;
// The calls the glue tracks at once: crate::client::CALLS_MAX.
const CALLS_MAX = 1_024;
const LEVELS = ["debug", "info", "warn", "error"] as const;
// A module turn at least this long is logged with its duration. The module
// reads no clock, so its own spans cannot see how long its compute runs.
const SLOW_TURN_MS = 5;
// The longest a stream takes to open on a gateway's connection: the harness's
// dial limit, which bounded the stream's own connection before.
const OPEN_STREAM_MS_MAX = 15_000;

const decoder = new TextDecoder();

// The crossing the module's exports use (libs/host-glue/crates/wasm-abi).
type Decoder = (view: Uint8Array, ptr: number, len: number) => unknown;
type WasmAbi = {
  init(source: Response): Promise<unknown>;
  call(name: string, build?: (h: Helpers) => unknown[], decode?: Decoder): unknown;
  u32: Decoder;
  bytes: Decoder;
};

type Held = { stream: KpsStream; writer: WritableStreamDefaultWriter<Uint8Array>; conn: Promise<KpsConn> };

// A fetch call the module carries: the response promise until the head
// arrives, then the body stream.
type Pending = {
  url: string;
  resolve(response: AnonFetchResponse): void;
  reject(error: Error): void;
  body?: ReadableStreamDefaultController<Uint8Array>;
  enqueued?: number;
  reported?: number;
};

class FetchRefused extends Error {
  readonly code: string;
  constructor(code: string, message: string, details: Record<string, string> = {}) {
    super(message);
    this.code = code;
    Object.assign(this, details);
  }
}

class Worker {
  readonly #abi: WasmAbi = new Abi({ label: "anon-rpc-tor", initialBytes: 0, maximumBytes: 0 }) as WasmAbi;
  readonly #gateways: string[];
  readonly #streams = new Map<number, Held>();
  // Bound: one connection per entry of #gateways.
  readonly #conns = new Map<number, Promise<KpsConn>>();
  readonly #pending = new Map<number, Pending>();
  #nextCall = 1;
  #driver = 0;
  #timer: ReturnType<typeof setTimeout> | undefined;
  #over = false;
  readonly #now = steadyClock(() => Date.now(), () => performance.now());
  // Read reports wait for a microtask: `enqueue` inside a pump runs `pull` at once, and the
  // module takes the next event only once the host has drained its actions.
  readonly #reads = new Map<number, number>();
  #readsQueued = false;

  constructor(gateways: string[]) {
    this.#gateways = gateways;
  }

  start(): void {
    const module = new Response(packedModule).body!.pipeThrough(new DecompressionStream("deflate-raw"));
    this.#abi.init(new Response(module, { headers: { "content-type": "application/wasm" } })).then(
      () => this.#boot(),
      (error: unknown) => this.#guard(() => {
        throw error;
      }),
    );
  }

  #boot(): void {
    this.#guard(() => {
      const seed = new Uint8Array(SEED_LEN);
      crypto.getRandomValues(seed);
      try {
        this.#driver = this.#abi.call(
          "tor_bundle_new",
          (h: Helpers) => [h.bytes(seed), h.string(this.#gateways.join("\n")), this.#now()],
          this.#abi.u32,
        ) as number;
      } finally {
        seed.fill(0);
      }
    });
    this.#pump();
  }

  // Hands the module one event, then carries out what it asks for.
  #event(name: string, build: (h: Helpers) => unknown[] = () => []): void {
    if (this.#over) return;
    const started = performance.now();
    this.#guard(() => this.#abi.call(name, (h: Helpers) => [this.#driver, this.#now(), ...build(h)]));
    const turnMs = performance.now() - started;
    if (turnMs >= SLOW_TURN_MS) anonRpcWorker.log.info(`tor module: ${name} ran for ${Math.round(turnMs)} ms`);
    this.#pump();
  }

  #pump(): void {
    for (let i = 0; i < ACTIONS_MAX && !this.#over; i += 1) {
      const action = this.#guard(() =>
        this.#abi.call("tor_bundle_poll", () => [this.#driver], this.#abi.bytes),
      ) as Uint8Array | undefined;
      if (action === undefined || action.length === 0) return;
      this.#act(action);
    }
  }

  #guard<T>(body: () => T): T | undefined {
    if (this.#over) return undefined;
    try {
      return body();
    } catch (error) {
      const message = (error as Error)?.message ?? String(error);
      this.#end({ code: "internal-error", message: `the Tor module stopped: ${message}` });
      return undefined;
    }
  }

  #end(reason: { code: string; message: string }): void {
    if (this.#over) return;
    this.#over = true;
    clearTimeout(this.#timer);
    for (const { stream } of this.#streams.values()) void stream.close().catch(() => {});
    this.#streams.clear();
    for (const conn of this.#conns.values()) void conn.then((c) => c.close()).catch(() => {});
    this.#conns.clear();
    for (const id of [...this.#pending.keys()]) this.#settle(id, new FetchRefused(reason.code, reason.message));
    anonRpcWorker.signalFailed(reason);
  }

  #act(action: Uint8Array): void {
    const view = new DataView(action.buffer, action.byteOffset, action.byteLength);
    const stream = action.length >= 5 ? view.getUint32(1, true) : 0;
    switch (action[0]) {
      case TAG.open:
        return this.#open(stream, view.getUint16(5, true));
      case TAG.write:
        return this.#write(stream, action.slice(5));
      case TAG.closeWrite:
        return void this.#streams.get(stream)?.writer.close().catch(() => {});
      case TAG.close:
        return this.#close(stream);
      case TAG.load:
        return this.#load(decoder.decode(action.subarray(1)));
      case TAG.store:
        return this.#store(action);
      case TAG.wakeAt:
        return this.#wakeAt(Number(view.getBigUint64(1, true)));
      case TAG.log:
        return this.#log(action);
      case TAG.ready:
        return this.#ready();
      case TAG.failed: {
        const [code, message] = short(action, 1);
        return this.#end({ code, message });
      }
      case TAG.respond:
        return this.#respond(stream, action, view);
      case TAG.body:
        return this.#body(stream, action);
      case TAG.finish:
        return this.#finish(stream);
      case TAG.callFailed:
        return this.#callFailed(stream, action);
      case TAG.remove:
        return this.#remove(decoder.decode(action.subarray(1)));
      default:
        return this.#end({ code: "internal-error", message: `unknown action ${action[0]}` });
    }
  }

  #open(id: number, gateway: number): void {
    const conn = this.#connection(gateway);
    conn.then((c) => c.openStream({ signal: AbortSignal.timeout(OPEN_STREAM_MS_MAX) })).then(
      (stream) => {
        if (this.#over) return void stream.close().catch(() => {});
        if (this.#conns.get(gateway) !== conn) {
          void stream.close().catch(() => {});
          return this.#event("tor_bundle_open_failed", () => [id]);
        }
        this.#streams.set(id, { stream, writer: stream.writable.getWriter(), conn });
        this.#event("tor_bundle_opened", () => [id]);
        void this.#read(id, stream);
      },
      () => this.#event("tor_bundle_open_failed", () => [id]),
    );
  }

  // The gateway's connection, dialed on its first stream and shared by the
  // rest, or dialed again once it has closed.
  #connection(gateway: number): Promise<KpsConn> {
    const known = this.#conns.get(gateway);
    if (known !== undefined) return known;
    const conn = anonRpcWorker.kps.dial(this.#gateways[gateway]);
    this.#conns.set(gateway, conn);
    const lost = () => this.#lost(gateway, conn);
    conn.then((c) => c.closed.then(lost, lost), lost);
    return conn;
  }

  // A closed connection may leave its streams unsettled, so each one still
  // held is reset here.
  #lost(gateway: number, conn: Promise<KpsConn>): void {
    if (this.#conns.get(gateway) === conn) this.#conns.delete(gateway);
    for (const [id, held] of [...this.#streams]) {
      if (held.conn !== conn) continue;
      this.#streams.delete(id);
      void held.stream.close().catch(() => {});
      this.#event("tor_bundle_reset", () => [id]);
    }
  }

  async #read(id: number, stream: KpsStream): Promise<void> {
    const reader = stream.readable.getReader();
    try {
      for (;;) {
        const { value, done } = await reader.read();
        if (!this.#streams.has(id)) return;
        if (done) return this.#event("tor_bundle_ended", () => [id]);
        this.#event("tor_bundle_received", (h) => [id, h.bytes(value)]);
      }
    } catch {
      if (this.#streams.has(id)) this.#event("tor_bundle_reset", () => [id]);
    }
  }

  #write(id: number, bytes: Uint8Array): void {
    const held = this.#streams.get(id);
    held?.writer.write(bytes).catch(() => {
      if (this.#streams.has(id)) this.#event("tor_bundle_reset", () => [id]);
    });
  }

  #close(id: number): void {
    const held = this.#streams.get(id);
    this.#streams.delete(id);
    void held?.stream.close().catch(() => {});
  }

  #load(key: string): void {
    anonRpcWorker.storage.get(key).then(
      (value) =>
        this.#event("tor_bundle_loaded", (h) =>
          value === undefined
            ? [h.string(key), LOADED_ABSENT, 0, 0]
            : value.length > STORED_VALUE_LEN_MAX
              ? [h.string(key), LOADED_FAILED, 0, 0]
              : [h.string(key), LOADED_PRESENT, h.bytes(value)],
        ),
      () => this.#event("tor_bundle_loaded", (h) => [h.string(key), LOADED_FAILED, 0, 0]),
    );
  }

  #store(action: Uint8Array): void {
    const [key, bytes] = [decoder.decode(action.subarray(2, 2 + action[1])), action.slice(2 + action[1])];
    anonRpcWorker.storage.set(key, bytes).then(
      () => this.#event("tor_bundle_stored", (h) => [h.string(key), 1]),
      () => this.#event("tor_bundle_stored", (h) => [h.string(key), 0]),
    );
  }

  #remove(key: string): void {
    anonRpcWorker.storage.delete(key).then(
      () => this.#event("tor_bundle_stored", (h) => [h.string(key), 1]),
      () => this.#event("tor_bundle_stored", (h) => [h.string(key), 0]),
    );
  }

  #wakeAt(atMs: number): void {
    clearTimeout(this.#timer);
    this.#timer = setTimeout(() => this.#event("tor_bundle_tick"), Math.max(0, atMs - this.#now()));
  }

  #log(action: Uint8Array): void {
    const [span, text] = short(action, 2);
    anonRpcWorker.log[LEVELS[action[1]] ?? "info"](`tor ${span}: ${text}`);
  }

  #ready(): void {
    anonRpcWorker.signalReady();
    void this.#calls();
  }

  async #calls(): Promise<void> {
    while (!this.#over) {
      const call = await anonRpcWorker.acceptCall();
      if (call.kind !== "fetch") continue;
      const response = new Promise<AnonFetchResponse>((resolve, reject) => {
        this.#fetch(call, { url: call.url, resolve, reject }).catch((error: Error) => reject(error));
      });
      call.respond(response);
    }
  }

  async #fetch(call: FetchCall, pending: Pending): Promise<void> {
    const init = call.requestInit ?? {};
    const isolation = isolationKey(init);
    if ("refused" in isolation) throw new FetchRefused("unsupported", isolation.refused);
    const { key } = isolation;
    const url = parseUrl(call.url);
    const body = await collect(init.body);
    if (this.#over) throw new FetchRefused("network-error", "the Tor worker stopped");
    if (this.#pending.size >= CALLS_MAX) throw new FetchRefused("queue-full", "too many calls are open");
    const id = this.#nextCall;
    this.#nextCall += 1;
    this.#pending.set(id, pending);
    const signal = init.signal;
    signal?.addEventListener("abort", () => this.#cancel(id, signal.reason), { once: true });
    if (signal?.aborted) return this.#cancel(id, signal.reason);
    const method = (init.method ?? "GET").toUpperCase();
    this.#event("tor_bundle_fetch", (h) => [
      id,
      ...h.string(method),
      SCHEMES[url.protocol],
      ...h.string(url.hostname.replace(/^\[|\]$/g, "")),
      url.port === "" ? DEFAULT_PORTS[url.protocol] : Number(url.port),
      ...h.string(url.host),
      ...h.string(`${url.pathname}${url.search}`),
      ...h.bytes(encodeHeaders(init.headers ?? [])),
      ...h.bytes(body),
      key === undefined ? ISOLATION_ABSENT : ISOLATION_PRESENT,
      ...h.string(key ?? ""),
    ]);
  }

  #cancel(id: number, reason: unknown): void {
    if (!this.#pending.has(id)) return;
    this.#settle(id, reason instanceof Error ? reason : new FetchRefused("cancelled", "the call was aborted"));
    this.#event("tor_bundle_cancel", () => [id]);
  }

  #respond(id: number, action: Uint8Array, view: DataView): void {
    const pending = this.#pending.get(id);
    if (pending === undefined || pending.body !== undefined) return;
    const status = view.getUint16(5, true);
    const count = view.getUint16(7, true);
    const headers: HeaderList = [];
    let at = 9;
    for (let i = 0; i < count; i += 1) {
      const nameLen = view.getUint16(at, true);
      const name = decoder.decode(action.subarray(at + 2, at + 2 + nameLen));
      const valueLen = view.getUint32(at + 2 + nameLen, true);
      const start = at + 6 + nameLen;
      headers.push([name, latin1(action.subarray(start, start + valueLen))]);
      at = start + valueLen;
    }
    const body = new ReadableStream<Uint8Array>(
      {
        start: (controller) => {
          pending.body = controller;
          pending.enqueued = 0;
          pending.reported = 0;
        },
        pull: (controller) => this.#pulled(id, pending, controller),
        cancel: (reason) => this.#cancel(id, reason),
      },
      new ByteLengthQueuingStrategy({ highWaterMark: BODY_MARK_BYTES }),
    );
    pending.resolve({ status, headers, body, url: pending.url });
  }

  #body(id: number, action: Uint8Array): void {
    const pending = this.#pending.get(id);
    if (pending?.body === undefined) return;
    const piece = action.slice(5);
    pending.enqueued = (pending.enqueued ?? 0) + piece.length;
    pending.body.enqueue(piece);
  }

  // Runs on each read while the queue is under the mark, so a batch the
  // module still waits for is always sent before its window closes.
  #pulled(id: number, pending: Pending, controller: ReadableStreamDefaultController<Uint8Array>): void {
    if (!this.#pending.has(id)) return;
    const queued = BODY_MARK_BYTES - (controller.desiredSize ?? BODY_MARK_BYTES);
    const taken = (pending.enqueued ?? 0) - queued;
    const bytes = taken - (pending.reported ?? 0);
    if (bytes < READ_BATCH_BYTES) return;
    pending.reported = taken;
    this.#reads.set(id, (this.#reads.get(id) ?? 0) + bytes);
    if (this.#readsQueued) return;
    this.#readsQueued = true;
    queueMicrotask(() => this.#sendReads());
  }

  #sendReads(): void {
    this.#readsQueued = false;
    const reads = [...this.#reads];
    this.#reads.clear();
    for (const [id, bytes] of reads) {
      if (this.#pending.has(id)) this.#event("tor_bundle_read", () => [id, bytes]);
    }
  }

  #finish(id: number): void {
    const pending = this.#pending.get(id);
    this.#pending.delete(id);
    pending?.body?.close();
  }

  #callFailed(id: number, action: Uint8Array): void {
    const codeLen = action[5];
    const code = decoder.decode(action.subarray(6, 6 + codeLen));
    const [kind, message] = short(action, 6 + codeLen);
    this.#settle(id, new FetchRefused(code, message, kind === "" ? {} : { torKind: kind }));
  }

  #settle(id: number, error: Error): void {
    const pending = this.#pending.get(id);
    this.#pending.delete(id);
    if (pending === undefined) return;
    if (pending.body === undefined) pending.reject(error);
    else pending.body.error(error);
  }
}

function parseUrl(text: string): URL {
  let url: URL;
  try {
    url = new URL(text);
  } catch {
    throw new FetchRefused("bad-request", "the URL does not parse");
  }
  if (!(url.protocol in SCHEMES)) throw new FetchRefused("bad-request", `the worker carries http and https, not ${url.protocol}`);
  if (url.username !== "" || url.password !== "") throw new FetchRefused("bad-request", "the URL carries credentials");
  return url;
}

async function collect(body: Uint8Array | ReadableStream<Uint8Array> | undefined): Promise<Uint8Array> {
  if (body === undefined) return new Uint8Array(0);
  if (body instanceof Uint8Array) {
    if (body.length > REQUEST_BODY_LEN_MAX) throw new FetchRefused("too-large", "the request body is too large");
    return body;
  }
  const parts: Uint8Array[] = [];
  let len = 0;
  const reader = body.getReader();
  for (;;) {
    const { value, done } = await reader.read();
    if (done) break;
    len += value.length;
    if (len > REQUEST_BODY_LEN_MAX) {
      void reader.cancel().catch(() => {});
      throw new FetchRefused("too-large", "the request body is too large");
    }
    parts.push(value);
  }
  const out = new Uint8Array(len);
  let at = 0;
  for (const part of parts) {
    out.set(part, at);
    at += part.length;
  }
  return out;
}

// Each header as a u16 name length, the name, a u32 value length and the
// value: crate::http::decode_headers.
function encodeHeaders(headers: HeaderList): Uint8Array {
  const encoder = new TextEncoder();
  const parts = headers.map(([name, value]) => [encoder.encode(name), encoder.encode(value)] as const);
  const out = new Uint8Array(parts.reduce((len, [name, value]) => len + 6 + name.length + value.length, 0));
  const view = new DataView(out.buffer);
  let at = 0;
  for (const [name, value] of parts) {
    view.setUint16(at, name.length, true);
    out.set(name, at + 2);
    view.setUint32(at + 2 + name.length, value.length, true);
    out.set(value, at + 6 + name.length);
    at += 6 + name.length + value.length;
  }
  return out;
}

function latin1(bytes: Uint8Array): string {
  let text = "";
  for (const byte of bytes) text += String.fromCharCode(byte);
  return text;
}

type Helpers = {
  bytes(bytes: Uint8Array): [number, number];
  string(value: string): [number, number];
};

// A one-byte-length field at `at`, then the rest of the action as text.
function short(action: Uint8Array, at: number): [string, string] {
  const len = action[at];
  return [decoder.decode(action.subarray(at + 1, at + 1 + len)), decoder.decode(action.subarray(at + 1 + len))];
}

function gatewaysOf(config: unknown): string[] | undefined {
  const gateways = (config as { gateways?: unknown } | undefined)?.gateways;
  if (!Array.isArray(gateways) || gateways.length === 0) return undefined;
  return gateways.every((g) => typeof g === "string") ? (gateways as string[]) : undefined;
}

const gateways = gatewaysOf(anonRpcWorker.config);
if (gateways === undefined) {
  anonRpcWorker.signalFailed({ code: "bad-config", message: "config.gateways must list KPS gateway addresses" });
} else {
  new Worker(gateways).start();
}
