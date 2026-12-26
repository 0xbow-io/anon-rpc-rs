import { mkdtempSync, readFileSync } from "node:fs";
import { createServer, type Socket } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";

import type { TestContext } from "node:test";

import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-node";

/** A fixture of the anon-rpc crate's tests. */
export function fixture(name: string): Buffer {
  return readFileSync(new URL(`../../../crates/anon-rpc/src/tests/fixtures/${name}`, import.meta.url));
}

/** One accepted connection of a local server. */
export class Connection {
  #buffer = Buffer.alloc(0);
  #ended = false;
  #wake: () => void = () => {};
  readonly socket: Socket;
  /** Settles once the peer closes the connection. */
  readonly closed: Promise<void>;

  constructor(socket: Socket) {
    this.socket = socket;
    socket.on("data", (data) => {
      this.#buffer = Buffer.concat([this.#buffer, data]);
      this.#wake();
    });
    socket.on("error", () => {});
    this.closed = new Promise((resolve) =>
      socket.on("close", () => {
        this.#ended = true;
        this.#wake();
        resolve();
      }),
    );
  }

  /** Wait until the bytes received so far contain `text`; false if the peer closed first. */
  async received(text: string): Promise<boolean> {
    while (!this.#buffer.includes(text)) {
      if (this.#ended) return false;
      await new Promise<void>((resolve) => (this.#wake = resolve));
    }
    return true;
  }

  /** The request head, through its blank line. */
  async readHead(): Promise<string> {
    await this.received("\r\n\r\n");
    const end = this.#buffer.indexOf("\r\n\r\n") + 4;
    const head = this.#buffer.subarray(0, end).toString();
    this.#buffer = this.#buffer.subarray(end);
    return head;
  }

  write(data: string | Uint8Array): void {
    this.socket.write(data);
  }
}

export type LocalServer = { url(path?: string): string; close(): void };

/** A server on 127.0.0.1 that hands each connection to `handle`, so a test controls exactly when bytes reach the client. */
export async function localServer(handle: (connection: Connection) => unknown): Promise<LocalServer> {
  const sockets = new Set<Socket>();
  const server = createServer((socket) => {
    sockets.add(socket);
    socket.on("close", () => sockets.delete(socket));
    void handle(new Connection(socket));
  });
  await new Promise<void>((resolve) => server.listen(0, "127.0.0.1", resolve));
  const { port } = server.address() as { port: number };
  return {
    url: (path = "/") => `http://127.0.0.1:${port}${path}`,
    close() {
      for (const socket of sockets) socket.destroy();
      server.close();
    },
  };
}

/** A fresh temporary directory, never the user's own. */
export function temporaryDir(): string {
  return mkdtempSync(join(tmpdir(), "anon-rpc-"));
}

/** A local server that closes when test `t` ends, however it ends. */
export async function served(t: TestContext, handle: (connection: Connection) => unknown): Promise<LocalServer> {
  const server = await localServer(handle);
  t.after(() => server.close());
  return server;
}

/** A direct worker that closes when test `t` ends, however it ends. */
export function directWorker(t: TestContext): AnonRpcWorker {
  const worker = AnonRpcWorker.direct();
  t.after(() => worker.close());
  return worker;
}

/** Resolves after `ms` milliseconds, or rejects with `message`. */
export function within<T>(promise: Promise<T>, ms = 10_000, message = "timed out"): Promise<T> {
  let timer: NodeJS.Timeout;
  return Promise.race([
    promise,
    new Promise<never>((_, reject) => (timer = setTimeout(() => reject(new Error(message)), ms))),
  ]).finally(() => clearTimeout(timer));
}
