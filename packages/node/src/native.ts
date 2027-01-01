// The add-on's exports, and the objects worker.ts and pool.ts call them
// through. The add-on hands out opaque handles; each class here holds one.

import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

declare const handle: unique symbol;
/** An add-on value of kind `K`, opaque to JavaScript. */
type Handle<K extends string> = { readonly [handle]: K };

/** A response head and its body's handle, as the add-on resolves it. */
interface Head {
  status: number;
  /** Header names and values, alternating, joined with line feeds. */
  headers: string;
  url: string;
  body: Handle<"body">;
  /** The body's bytes that arrived with the head, if any. */
  chunk: Buffer | undefined;
  /** Whether the whole body arrived with the head. */
  ended: boolean;
}

/** The add-on's exports. */
interface Exports {
  tor(initJson: string): Handle<"worker">;
  nym(initJson: string): Handle<"worker">;
  nox(initJson: string): Handle<"worker">;
  direct(): Handle<"worker">;
  replacing(initJson: string): Handle<"worker">;
  ready(worker: Handle<"worker">): Promise<void>;
  acceptLog(worker: Handle<"worker">): Handle<"log">;
  fetch(worker: Handle<"worker">, head: string, bytes: Buffer | undefined, streamed: boolean): Handle<"fetch">;
  close(worker: Handle<"worker">): void;
  createPool(initJson: string): Handle<"pool">;
  group(pool: Handle<"pool">, groupJson: string): Handle<"worker">;
  closePool(pool: Handle<"pool">): void;
  logEntry(call: Handle<"log">): Promise<string>;
  cancelLog(call: Handle<"log">): void;
  write(call: Handle<"fetch">, chunk: Buffer): Promise<void>;
  finish(call: Handle<"fetch">): void;
  abort(call: Handle<"fetch">): void;
  response(call: Handle<"fetch">): Promise<Head>;
  cancelFetch(call: Handle<"fetch">): void;
  read(body: Handle<"body">): Promise<Buffer | undefined>;
  cancelBody(body: Handle<"body">): void;
}

/** The platforms with a native add-on, as the platform packages name them. */
const PLATFORMS = ["darwin-arm64", "darwin-x64", "linux-x64-gnu", "linux-arm64-gnu", "win32-x64-msvc"];

/** This process's platform, as the platform packages name it. */
function platform(): string {
  if (process.platform === "linux") {
    const report = process.report.getReport() as { header?: { glibcVersionRuntime?: string } };
    return `linux-${process.arch}-${report.header?.glibcVersionRuntime ? "gnu" : "musl"}`;
  }
  return process.platform === "win32" ? `win32-${process.arch}-msvc` : `${process.platform}-${process.arch}`;
}

/** The add-on: the in-repo build when present, else the platform package. */
function load(): Exports {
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

const addon = load();

export class NativeResponse {
  readonly status: number;
  readonly headers: string[][];
  readonly url: string;
  #body: Handle<"body">;
  #chunk: Buffer | undefined;
  #ended: boolean;

  constructor(head: Head) {
    this.status = head.status;
    const parts = head.headers === "" ? [] : head.headers.split("\n");
    const headers: string[][] = [];
    for (let index = 0; index + 1 < parts.length; index += 2) headers.push([parts[index]!, parts[index + 1]!]);
    this.headers = headers;
    this.url = head.url;
    this.#body = head.body;
    this.#chunk = head.chunk;
    this.#ended = head.ended;
  }

  /** The next chunk, or null at the end; bytes that came with the head take no trip to the add-on. */
  async read(): Promise<Buffer | null> {
    const chunk = this.#chunk;
    if (chunk !== undefined) {
      this.#chunk = undefined;
      return chunk;
    }
    if (this.#ended) return null;
    return (await addon.read(this.#body)) ?? null;
  }

  cancel(): void {
    this.#chunk = undefined;
    this.#ended = false;
    addon.cancelBody(this.#body);
  }
}

export class FetchCall {
  #call: Handle<"fetch">;

  constructor(call: Handle<"fetch">) {
    this.#call = call;
  }

  write(chunk: Buffer): Promise<void> {
    return addon.write(this.#call, chunk);
  }

  finish(): void {
    addon.finish(this.#call);
  }

  abort(): void {
    addon.abort(this.#call);
  }

  async response(): Promise<NativeResponse> {
    return new NativeResponse(await addon.response(this.#call));
  }

  cancel(): void {
    addon.cancelFetch(this.#call);
  }
}

export class LogCall {
  #call: Handle<"log">;

  constructor(call: Handle<"log">) {
    this.#call = call;
  }

  entry(): Promise<string> {
    return addon.logEntry(this.#call);
  }

  cancel(): void {
    addon.cancelLog(this.#call);
  }
}

export class NativeWorker {
  #worker: Handle<"worker">;

  constructor(worker: Handle<"worker">) {
    this.#worker = worker;
  }

  static tor(initJson: string): NativeWorker {
    return new NativeWorker(addon.tor(initJson));
  }

  static nym(initJson: string): NativeWorker {
    return new NativeWorker(addon.nym(initJson));
  }

  static nox(initJson: string): NativeWorker {
    return new NativeWorker(addon.nox(initJson));
  }

  static direct(): NativeWorker {
    return new NativeWorker(addon.direct());
  }

  static replacing(initJson: string): NativeWorker {
    return new NativeWorker(addon.replacing(initJson));
  }

  ready(): Promise<void> {
    return addon.ready(this.#worker);
  }

  acceptLog(): LogCall {
    return new LogCall(addon.acceptLog(this.#worker));
  }

  fetch(head: string, bytes: Buffer | undefined, streamed: boolean): FetchCall {
    return new FetchCall(addon.fetch(this.#worker, head, bytes, streamed));
  }

  close(): void {
    addon.close(this.#worker);
  }
}

export class NativePool {
  #pool: Handle<"pool">;

  constructor(pool: Handle<"pool">) {
    this.#pool = pool;
  }

  static create(initJson: string): NativePool {
    return new NativePool(addon.createPool(initJson));
  }

  group(groupJson: string): NativeWorker {
    return new NativeWorker(addon.group(this.#pool, groupJson));
  }

  close(): void {
    addon.closePool(this.#pool);
  }
}
