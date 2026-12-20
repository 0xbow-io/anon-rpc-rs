// The anon-rpc Tor worker (SPEC.md §3.2): the first-party Tor client in
// WebAssembly (crates/anon-rpc-tor-wasm), and this glue. The module is a
// state machine that does no I/O: it asks for streams, storage, timers and
// logs as actions, and this file carries each one out with the capability
// API and hands the module what happened. Each Tor channel and each gateway
// exchange is a KPS stream to a gateway that speaks tor-js-gateway's
// PROTOCOL.md. A trap in the module fails the worker.

import type { AnonRpcWorkerApi, KpsStream } from "./spec-types.js";
import { WasmAbi as Abi } from "../../../libs/host-glue/crates/wasm-abi/js/wasm_abi.js";
import moduleBytes from "../build/anon_rpc_tor_wasm.wasm";

declare const anonRpcWorker: AnonRpcWorkerApi;

// The seed the module's DRBG starts from: anon_rpc_tor::rng::SEED_LEN.
const SEED_LEN = 64;
// The actions one event can leave: crate::driver::ACTIONS_MAX.
const ACTIONS_MAX = 65_600;
const LOADED_ABSENT = 0;
const LOADED_PRESENT = 1;
const LOADED_FAILED = 2;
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
} as const;
const LEVELS = ["debug", "info", "warn", "error"] as const;
// A module turn at least this long is logged with its duration. The module
// reads no clock, so its own spans cannot see how long its compute runs.
const SLOW_TURN_MS = 5;

const decoder = new TextDecoder();

// The crossing the module's exports use (libs/host-glue/crates/wasm-abi).
type Decoder = (view: Uint8Array, ptr: number, len: number) => unknown;
type WasmAbi = {
  initSync(bytes: Uint8Array): unknown;
  call(name: string, build?: (h: Helpers) => unknown[], decode?: Decoder): unknown;
  u32: Decoder;
  bytes: Decoder;
};

type Held = { stream: KpsStream; writer: WritableStreamDefaultWriter<Uint8Array> };

class Worker {
  readonly #abi: WasmAbi = new Abi({ label: "anon-rpc-tor", initialBytes: 0, maximumBytes: 0 }) as WasmAbi;
  readonly #gateways: string[];
  readonly #streams = new Map<number, Held>();
  #driver = 0;
  #timer: ReturnType<typeof setTimeout> | undefined;
  #over = false;

  constructor(gateways: string[]) {
    this.#gateways = gateways;
  }

  start(): void {
    this.#guard(() => {
      this.#abi.initSync(moduleBytes);
      const seed = new Uint8Array(SEED_LEN);
      crypto.getRandomValues(seed);
      try {
        this.#driver = this.#abi.call(
          "tor_bundle_new",
          (h: Helpers) => [h.bytes(seed), h.string(this.#gateways.join("\n")), Date.now()],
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
    this.#guard(() => this.#abi.call(name, (h: Helpers) => [this.#driver, Date.now(), ...build(h)]));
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
      default:
        return this.#end({ code: "internal-error", message: `unknown action ${action[0]}` });
    }
  }

  #open(id: number, gateway: number): void {
    const address = this.#gateways[gateway];
    anonRpcWorker.kps.openStream(address).then(
      (stream) => {
        if (this.#over) return void stream.close().catch(() => {});
        this.#streams.set(id, { stream, writer: stream.writable.getWriter() });
        this.#event("tor_bundle_opened", () => [id]);
        void this.#read(id, stream);
      },
      () => this.#event("tor_bundle_open_failed", () => [id]),
    );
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

  #wakeAt(atMs: number): void {
    clearTimeout(this.#timer);
    this.#timer = setTimeout(() => this.#event("tor_bundle_tick"), Math.max(0, atMs - Date.now()));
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
      const error = Object.assign(new Error("this build opens Tor circuits but carries no HTTP client over Tor yet"), {
        code: "unsupported",
      });
      call.respond(Promise.reject(error));
    }
  }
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
