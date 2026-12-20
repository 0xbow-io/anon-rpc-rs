// The worker's lifecycle: what close() and a fatal failure stop, and what may
// not happen after them, at every stage the boot awaits.
//
// Node has no DOM, so the iframe, the window and the capability channel are
// small fakes that record what the harness does to them. The browser-level
// half (real iframes, real workers, real fetch) is test/lifecycle.browser.mjs.

import { beforeEach, test as nodeTest } from "node:test";
import assert from "node:assert/strict";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { AnonRpcWorker } from "../src/host/AnonRpcWorker.js";
import { ReplacingWorker, WorkerPool } from "../src/host/replacing-worker.js";
import { clearBootCache } from "../src/host/boot-cache.js";
import { fetchAndVerifyBundle, toHex } from "@0xbow/anon-rpc-rs-harness-core";
import { fetchBundleOverKps } from "../src/host/kps-http.js";
import { registerKpsBridge, type KpsClient } from "../src/host/kps-bridge-host.js";
import { PortRpc } from "../src/protocol.js";
import type { RpcProvider } from "../src/spec-types.js";

// A lifecycle bug usually shows up as a hang, so every case has a deadline.
const test = (name: string, fn: () => Promise<void>) => nodeTest(name, { timeout: 5000 }, fn);

// Each case fetches its bundle afresh: a page keeps a verified one for good.
beforeEach(() => clearBootCache());

/* --- specifier fixtures --------------------------------------------------- */

const enc = new TextEncoder();
const BUNDLE = enc.encode("/* lifecycle fixture */");
const HASH = "0x" + toHex(keccak_256(BUNDLE));
const SEL_WORKER_HASH = "0x" + toHex(keccak_256(enc.encode("workerHash()"))).slice(0, 8);
const ADDRESS = "0x000000000000000000000000000000000000c105";

function word(n: number): string {
  return n.toString(16).padStart(64, "0");
}
function encodeStringArray(strings: string[]): string {
  let offsets = "";
  let bodies = "";
  let cursor = strings.length * 32;
  for (const s of strings) {
    const hex = toHex(enc.encode(s));
    const padded = Math.ceil(hex.length / 64) * 64;
    offsets += word(cursor);
    bodies += word(hex.length / 2) + hex.padEnd(padded, "0");
    cursor += 32 + padded / 2;
  }
  return "0x" + word(32) + word(strings.length) + offsets + bodies;
}

/** A provider answering the two §4 reads; `gate` can hold either one back. */
function specProvider(resolvers: string[], gate?: (data: string) => Promise<void>) {
  const reads: string[] = [];
  const provider: RpcProvider = {
    async request({ params }) {
      const data = (params as [{ data: string }])[0].data;
      reads.push(data);
      await gate?.(data);
      return data === SEL_WORKER_HASH ? HASH : encodeStringArray(resolvers);
    },
  };
  return { provider, reads };
}

function deferred<T = void>() {
  let resolve!: (v: T) => void;
  let reject!: (e: unknown) => void;
  const promise = new Promise<T>((res, rej) => {
    resolve = res;
    reject = rej;
  });
  return { promise, resolve, reject };
}

/** Lets every queued microtask and timer callback run. */
const settle = () => new Promise((r) => setTimeout(r, 10));

/** Rejects if `p` has not settled within `ms`: a hang is the failure here. */
function within<T>(p: Promise<T>, ms = 500): Promise<T> {
  return Promise.race([
    p,
    new Promise<T>((_, rej) => setTimeout(() => rej(new Error(`still pending after ${ms} ms`)), ms)),
  ]);
}

/* --- a fake DOM ----------------------------------------------------------- */

// build.mjs injects the iframe and worker sources; the test bundle does not.
Object.assign(globalThis, { __IFRAME_BOOT_SRC__: "/* iframe boot */", __WORKER_RUNTIME_SRC__: "/* runtime */" });

type FakePort = {
  onmessage: ((ev: { data: unknown }) => void) | null;
  peer?: FakePort;
  closed: boolean;
  start(): void;
  postMessage(data: unknown): void;
  close(): void;
};

function fakePort(): FakePort {
  const port: FakePort = {
    onmessage: null,
    closed: false,
    start() {},
    postMessage(data) {
      const peer = port.peer;
      if (port.closed || !peer || peer.closed) return;
      queueMicrotask(() => peer.closed || peer.onmessage?.({ data }));
    },
    close() {
      port.closed = true;
    },
  };
  return port;
}

type FakeFrame = {
  sandbox?: string;
  style: Record<string, string>;
  src?: string;
  srcdoc?: string;
  removed: boolean;
  /** What the harness posted into the frame, with its transfer list. */
  posted: { data: unknown; transfer: unknown[] }[];
  contentWindow: { postMessage(data: unknown, origin: string, transfer?: unknown[]): void };
  setAttribute(name: string, value: string): void;
  addEventListener(type: string, fn: () => void): void;
  /** Fires the frame's load listeners, as a loaded document does. */
  load(): void;
  remove(): void;
};

/**
 * Installs `document`, `window` and `MessageChannel` fakes. `appended` resolves
 * with each frame the harness puts in the document.
 */
function installDom() {
  const frames: FakeFrame[] = [];
  const ports: FakePort[] = [];
  const listeners = new Set<(ev: unknown) => void>();
  let appended = deferred<FakeFrame>();
  const saved = {
    document: Object.getOwnPropertyDescriptor(globalThis, "document"),
    window: Object.getOwnPropertyDescriptor(globalThis, "window"),
    MessageChannel: globalThis.MessageChannel,
  };

  const document = {
    createElement(tag: string) {
      assert.equal(tag, "iframe");
      const onLoad: (() => void)[] = [];
      const frame: FakeFrame = {
        style: {},
        removed: false,
        posted: [],
        contentWindow: {
          postMessage(data, _origin, transfer = []) {
            // As postMessage does: the frame gets a clone, and a transferred
            // buffer is detached on the sender's side.
            const buffers = transfer.filter((t) => t instanceof ArrayBuffer);
            frame.posted.push({ data: structuredClone(data, { transfer: buffers }), transfer });
          },
        },
        setAttribute(name, value) {
          if (name === "sandbox") frame.sandbox = value;
        },
        addEventListener(type, fn) {
          if (type === "load") onLoad.push(fn);
        },
        load() {
          for (const fn of onLoad) fn();
        },
        remove() {
          frame.removed = true;
        },
      };
      frames.push(frame);
      return frame;
    },
    body: {
      appendChild(frame: FakeFrame) {
        appended.resolve(frame);
        appended = deferred<FakeFrame>();
      },
    },
  };
  const window = {
    addEventListener: (type: string, fn: (ev: unknown) => void) => type === "message" && listeners.add(fn),
    removeEventListener: (type: string, fn: (ev: unknown) => void) => type === "message" && listeners.delete(fn),
  };
  class FakeChannel {
    port1 = fakePort();
    port2 = fakePort();
    constructor() {
      this.port1.peer = this.port2;
      this.port2.peer = this.port1;
      ports.push(this.port1, this.port2);
    }
  }
  Object.defineProperty(globalThis, "document", { configurable: true, value: document });
  Object.defineProperty(globalThis, "window", { configurable: true, value: window });
  globalThis.MessageChannel = FakeChannel as unknown as typeof MessageChannel;

  return {
    frames,
    ports,
    listeners,
    nextAppend: () => appended.promise,
    /** Whether the host closed its end of every channel (the other end is the worker's). */
    hostPortsClosed: () => ports.length > 0 && ports.every((p, i) => i % 2 === 1 || p.closed),
    /** Delivers a message to the window as if `frame` had posted it. */
    fromFrame(frame: FakeFrame, data: unknown) {
      for (const fn of [...listeners]) fn({ source: frame.contentWindow, data });
    },
    restore() {
      for (const key of ["document", "window"] as const) {
        const d = saved[key];
        if (d) Object.defineProperty(globalThis, key, d);
        else Reflect.deleteProperty(globalThis, key);
      }
      globalThis.MessageChannel = saved.MessageChannel;
    },
  };
}

/** Replaces global fetch for the duration of `body`. */
async function withFetch(impl: typeof fetch, body: () => Promise<void>): Promise<void> {
  const real = globalThis.fetch;
  globalThis.fetch = impl;
  try {
    await body();
  } finally {
    globalThis.fetch = real;
  }
}

/* --- closing during each boot stage ---------------------------------------- */

test("close during the specifier read stops the boot before the next read", async () => {
  const dom = installDom();
  const held = deferred();
  const { provider, reads } = specProvider(["https://a.example/w.js"], (data) =>
    data === SEL_WORKER_HASH ? held.promise : Promise.resolve(),
  );
  const fetched: string[] = [];
  try {
    await withFetch((async (url: string) => {
      fetched.push(url);
      return new Response(BUNDLE);
    }) as typeof fetch, async () => {
      const worker = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
      await settle();
      worker.close();
      await assert.rejects(worker.ready, /worker closed/);
      // The provider ignores cancellation; its late answer must not resume the boot.
      held.resolve();
      await settle();
      assert.deepEqual(reads, [SEL_WORKER_HASH], "no workerResolvers() read after close");
      assert.deepEqual(fetched, [], "no bundle fetch after close");
      assert.equal(dom.frames.length, 0, "no iframe after close");
    });
  } finally {
    dom.restore();
  }
});

test("a malformed specifier address fails ready before any provider request", async () => {
  const dom = installDom();
  const requests: string[] = [];
  const provider: RpcProvider = {
    request: async ({ method }) => {
      requests.push(method);
      return "0x1";
    },
  };
  try {
    const worker = new AnonRpcWorker({ address: "0x1234", specifierChainId: 1, preExisting: { rpcProvider: provider } });
    await assert.rejects(worker.ready, { name: "TypeError", code: "unsupported" });
    assert.deepEqual(requests, []);
  } finally {
    dom.restore();
  }
});

for (const phase of ["response", "body"] as const) {
  test(`close during the bundle ${phase} creates no iframe, even if the fetch ignores abort`, async () => {
    const dom = installDom();
    const { provider } = specProvider(["https://a.example/w.js", "https://b.example/w.js"]);
    const started = deferred();
    let finish!: () => void;
    let signal: AbortSignal | undefined;
    let bodyCancelled = false;
    const fetched: string[] = [];
    try {
      await withFetch((async (url: string, init?: RequestInit) => {
        fetched.push(url);
        signal = init?.signal ?? undefined;
        started.resolve();
        if (phase === "response") {
          // Ignores its signal and answers late with the right bytes.
          return new Promise<Response>((resolve) => (finish = () => resolve(new Response(BUNDLE))));
        }
        return new Response(
          new ReadableStream<Uint8Array>({
            start(c) {
              finish = () => {
                try {
                  c.enqueue(BUNDLE);
                  c.close();
                } catch {
                  /* cancelled meanwhile */
                }
              };
            },
            cancel() {
              bodyCancelled = true;
            },
          }),
        );
      }) as typeof fetch, async () => {
        const worker = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
        await started.promise;
        await settle();
        worker.close();
        await assert.rejects(worker.ready, /worker closed/);
        assert.equal(signal?.aborted, true, "the download's signal is aborted by close()");
        finish();
        await settle();
        assert.deepEqual(fetched, ["https://a.example/w.js"], "the next resolver is not tried");
        assert.equal(dom.frames.length, 0, "no iframe after close");
        if (phase === "body") assert.equal(bodyCancelled, true, "the body read is cancelled");
      });
    } finally {
      dom.restore();
    }
  });
}

test("a resolver failure caused by close is not retried on the next resolver", async () => {
  const ac = new AbortController();
  const fetched: string[] = [];
  await withFetch((async (url: string, init?: RequestInit) => {
    fetched.push(url);
    // Honours its signal, as a real fetch does.
    return new Promise<Response>((_, reject) => {
      init?.signal?.addEventListener("abort", () => reject(new DOMException("aborted", "AbortError")));
    });
  }) as typeof fetch, async () => {
    const run = fetchAndVerifyBundle(
      { workerHash: HASH, resolvers: ["https://a.example/w.js", "https://b.example/w.js"] },
      undefined,
      [],
      ac.signal,
    );
    await settle();
    ac.abort(new Error("worker closed"));
    await assert.rejects(within(run), /worker closed/);
    assert.deepEqual(fetched, ["https://a.example/w.js"]);
  });
});

test("close while waiting for iframe-ready releases the boot and tears the sandbox down", async () => {
  const dom = installDom();
  const { provider } = specProvider(["https://a.example/w.js"]);
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const worker = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
      const frame = await dom.nextAppend();
      // Captured while it is registered, to deliver a late iframe-ready below.
      const listeners = [...dom.listeners];
      assert.equal(listeners.length, 1);
      worker.close();
      await assert.rejects(worker.ready, /worker closed/);
      assert.equal(frame.removed, true, "the iframe is removed");
      assert.equal(dom.listeners.size, 0, "the window listener is removed");
      assert.ok(dom.hostPortsClosed(), "the capability channel is closed");
      // A late iframe-ready (a listener that fires during removal) must not
      // hand a dead worker its bundle and capability port.
      for (const fn of listeners) fn({ source: frame.contentWindow, data: { kind: "iframe-ready" } });
      await settle();
      assert.deepEqual(frame.posted, [], "init is never posted");
    });
  } finally {
    dom.restore();
  }
});

/** Boots a worker against the fakes up to the point the bundle is running. */
async function bootedWorker(dom: ReturnType<typeof installDom>) {
  const { provider } = specProvider(["https://a.example/w.js"]);
  const worker = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
  const frame = await dom.nextAppend();
  dom.fromFrame(frame, { kind: "iframe-ready" });
  await settle();
  const init = frame.posted[0];
  assert.equal((init?.data as { kind?: string })?.kind, "init");
  const workerSide = new PortRpc(init.transfer[0] as unknown as MessagePort);
  workerSide.emit("ready", {});
  await worker.ready;
  return { worker, frame, workerSide };
}

test("a ReplacingWorker replaces a real worker that failed, through a host's wrapper, at a call under a key", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, workerSide } = await bootedWorker(dom);
      const next = { ready: Promise.resolve(), fetch: async () => new Response("next"), close: () => {} };
      const starts = [{ ready: worker.ready, fetch: worker.fetch, close: () => worker.close() }, next];
      const replacing = new ReplacingWorker({ start: () => starts.shift()! });
      const init = { anonOptions: { isolationKey: "account:0" } } as RequestInit;
      const call = replacing.fetch("https://rpc.example/", init);
      await settle();
      workerSide.emit("failed", { reason: { code: "E_TEST", message: "gave up" } });
      await assert.rejects(within(call), /gave up/);
      assert.equal(await (await replacing.fetch("https://rpc.example/", init)).text(), "next");
    });
  } finally {
    dom.restore();
  }
});

for (const [label, fail] of [
  ["signalFailed", (side: PortRpc) => side.emit("failed", { reason: { code: "E_TEST", message: "gave up" } })],
  ["an uncaught worker error", undefined],
] as const) {
  test(`a fatal failure (${label}) tears the sandbox down like close()`, async () => {
    const dom = installDom();
    try {
      await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
        const { worker, frame, workerSide } = await bootedWorker(dom);
        const call = worker.fetch("https://rpc.example/");
        await settle(); // queued, so this is the in-flight case
        if (fail) fail(workerSide);
        else dom.fromFrame(frame, { kind: "worker-error", message: "boom" });
        await assert.rejects(within(call), label === "signalFailed" ? /gave up/ : /worker error: boom/);
        assert.equal(frame.removed, true, "untrusted code in an unknown state keeps no frame");
        assert.equal(dom.listeners.size, 0, "the window listener is removed");
        assert.ok(dom.hostPortsClosed(), "the capability channel is closed");
        await assert.rejects(worker.fetch("https://rpc.example/"), label === "signalFailed" ? /gave up/ : /boom/);
        worker.close(); // after a failure: a no-op, and still safe
      });
    } finally {
      dom.restore();
    }
  });
}

test("a fetch still normalizing its request when the worker closes settles with the failure", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker } = await bootedWorker(dom);
      // Normalization awaits even a plain GET; close() lands in that gap.
      const get = worker.fetch("https://rpc.example/");
      const post = worker.fetch("https://rpc.example/", { method: "POST", body: new Blob(["{}"]) });
      worker.close();
      await assert.rejects(within(get), /worker closed/);
      await assert.rejects(within(post), /worker closed/);
    });
  } finally {
    dom.restore();
  }
});

test("calls reach the worker in the order the host made them, whatever their bodies take to read (§8)", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, workerSide } = await bootedWorker(dom);
      const invalid = worker.fetch("not a url");
      const calls = [
        worker.fetch("https://rpc.example/a", { method: "POST", body: new Blob(["{}"]) }),
        worker.fetch("https://rpc.example/b"),
        worker.fetch("https://rpc.example/c", { method: "POST", body: "{}" }),
      ];
      for (const call of calls) call.catch(() => {}); // closed below, unanswered
      await assert.rejects(within(invalid), TypeError);
      for (const path of ["a", "b", "c"]) {
        const taken = await within(workerSide.call<{ url: string }>("acceptCall"));
        assert.equal(taken.url, `https://rpc.example/${path}`);
      }
      worker.close();
    });
  } finally {
    dom.restore();
  }
});

test("a call waiting behind a body still being read settles at once when aborted, invalid or closed", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, workerSide } = await bootedWorker(dom);
      const read = deferred<ArrayBuffer>();
      const slow = new Request("https://rpc.example/slow", { method: "POST", body: "{}" });
      Object.defineProperty(slow, "body", { value: undefined }); // read whole, as in Firefox
      slow.arrayBuffer = () => read.promise;
      const first = worker.fetch(slow);
      const ac = new AbortController();
      const aborted = worker.fetch("https://rpc.example/aborted", { signal: ac.signal });
      const next = worker.fetch("https://rpc.example/next");
      await assert.rejects(within(worker.fetch("not a url")), TypeError);
      await settle();
      ac.abort();
      await assert.rejects(within(aborted), { name: "AbortError" });
      read.resolve(new ArrayBuffer(2));
      for (const path of ["slow", "next"]) {
        const taken = await within(workerSide.call<{ url: string }>("acceptCall"));
        assert.equal(taken.url, `https://rpc.example/${path}`);
      }
      const slower = new Request(slow.url, { method: "POST", body: "{}" });
      Object.defineProperty(slower, "body", { value: undefined });
      slower.arrayBuffer = () => new Promise(() => {});
      worker.fetch(slower).catch(() => {});
      const waiting = worker.fetch("https://rpc.example/waiting");
      await settle();
      worker.close();
      for (const call of [first, next, waiting]) await assert.rejects(within(call), /worker closed/);
    });
  } finally {
    dom.restore();
  }
});

test("repeated close() is a no-op", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, frame } = await bootedWorker(dom);
      worker.close();
      worker.close();
      await assert.rejects(worker.fetch("https://rpc.example/"), { message: "worker closed", code: "closed" });
      assert.equal(frame.removed, true);
      assert.ok(dom.hostPortsClosed());
    });
  } finally {
    dom.restore();
  }
});

test("an iframe that loads without its bootstrap running fails ready", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { provider } = specProvider(["https://a.example/w.js"]);
      const worker = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
      const frame = await dom.nextAppend();
      frame.load(); // loaded, and silent: as under a CSP without 'unsafe-inline'
      await assert.rejects(within(worker.ready, 5_000), /bootstrap did not run/);
      assert.equal(frame.removed, true);
    });
  } finally {
    dom.restore();
  }
});

test("a body stream locked before the worker takes its call fails that call, not the next", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, workerSide } = await bootedWorker(dom);
      const body = new ReadableStream<Uint8Array>();
      const locked = worker.fetch("https://rpc.example/a", { method: "POST", body, duplex: "half" } as RequestInit);
      const next = worker.fetch("https://rpc.example/b");
      next.catch(() => {}); // closed below, unanswered
      await settle();
      body.getReader(); // after fetch(), before the worker takes it
      const taken = await within(workerSide.call<{ url: string }>("acceptCall"));
      assert.equal(taken.url, "https://rpc.example/b");
      await assert.rejects(within(locked), /locked before the worker took the call/);
      worker.close();
    });
  } finally {
    dom.restore();
  }
});

test("close() cancels a streamed body the worker has not finished reading", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, workerSide } = await bootedWorker(dom);
      const cancelled = deferred<void>();
      const body = new ReadableStream<Uint8Array>({ cancel: () => cancelled.resolve() });
      const call = worker.fetch("https://rpc.example/", { method: "POST", body, duplex: "half" } as RequestInit);
      call.catch(() => {}); // closed below, unanswered
      await within(workerSide.call("acceptCall"));
      worker.close();
      await within(cancelled.promise);
    });
  } finally {
    dom.restore();
  }
});

test("a failure whose reason is undefined still fails later calls", async () => {
  const dom = installDom();
  try {
    // A provider that rejects with no reason at all.
    const provider = { request: () => Promise.reject(undefined) };
    const worker = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
    await assert.rejects(worker.ready, (e: unknown) => e === undefined);
    await assert.rejects(within(worker.fetch("https://rpc.example/")), (e: unknown) => e === undefined);
  } finally {
    dom.restore();
  }
});

/* --- KPS bundle downloads --------------------------------------------------- */

type OpenStream = NonNullable<Parameters<typeof fetchBundleOverKps>[4]>;

function kpsStream() {
  let closes = 0;
  let readable!: ReadableStreamDefaultController<Uint8Array>;
  const stream = {
    readable: new ReadableStream<Uint8Array>({ start: (c) => void (readable = c) }),
    writable: new WritableStream<Uint8Array>(),
    close: async () => {
      closes++;
      try {
        readable.error(new Error("stream closed"));
      } catch {
        /* already done */
      }
    },
  };
  return { stream, closes: () => closes };
}

test("close during a KPS dial closes the stream the dial delivers late", async () => {
  const ac = new AbortController();
  const { stream, closes } = kpsStream();
  const dialed = deferred<typeof stream>();
  let dialSignal: AbortSignal | undefined;
  const open: OpenStream = async (_addr, opts) => {
    dialSignal = opts?.signal;
    return dialed.promise as never;
  };
  const run = fetchBundleOverKps("192.0.2.1:1:uEiB", "/w.js", 1024, ac.signal, open);
  await settle();
  ac.abort(new Error("worker closed"));
  await assert.rejects(within(run), /worker closed/);
  assert.equal(dialSignal?.aborted, true, "the dial sees the abort");
  // A dial that ignores its signal and connects anyway.
  dialed.resolve(stream);
  await settle();
  assert.equal(closes(), 1, "the late stream is closed");
});

test("close during a KPS body read closes the stream and ends the read", async () => {
  const ac = new AbortController();
  const { stream, closes } = kpsStream();
  const open: OpenStream = async () => stream as never;
  const run = fetchBundleOverKps("192.0.2.1:1:uEiB", "/w.js", 1024, ac.signal, open);
  await settle();
  ac.abort(new Error("worker closed"));
  await assert.rejects(within(run), /worker closed/);
  assert.ok(closes() >= 1, "the stream is closed");
});

test("the KPS bridge closes a connection or stream that arrives after it is disposed", async () => {
  const ch = new MessageChannel();
  const host = new PortRpc(ch.port1 as unknown as MessagePort);
  const worker = new PortRpc(ch.port2 as unknown as MessagePort);
  const conn = deferred<unknown>();
  const stream = deferred<unknown>();
  let connClosed = 0;
  let streamClosed = 0;
  const signals: AbortSignal[] = [];
  const client = {
    dial: async (_addr: string, opts?: { signal?: AbortSignal }) => {
      signals.push(opts!.signal!);
      return conn.promise;
    },
    openStream: async (_addr: string, opts?: { signal?: AbortSignal }) => {
      signals.push(opts!.signal!);
      return stream.promise;
    },
  } as unknown as KpsClient;
  const dispose = registerKpsBridge(host, client);
  try {
    const dial = worker.call("kps.dial", { addr: "192.0.2.1:1:uEiB" });
    const open = worker.call("kps.openStream", { addr: "192.0.2.1:1:uEiB" });
    await settle();
    dispose();
    assert.ok(signals.length === 2 && signals.every((s) => s.aborted), "in-flight dials are aborted");
    conn.resolve({
      remoteAddress: { ip: "192.0.2.1", port: 1 },
      closed: new Promise(() => {}),
      close: async () => void connClosed++,
    });
    stream.resolve({
      readable: new ReadableStream(),
      writable: new WritableStream(),
      closed: new Promise(() => {}),
      close: async () => void streamClosed++,
    });
    await assert.rejects(within(dial), /closed/);
    await assert.rejects(within(open), /closed/);
    assert.equal(connClosed, 1, "the late connection is closed");
    assert.equal(streamClosed, 1, "the late stream is closed");
  } finally {
    ch.port1.close();
    ch.port2.close();
  }
});

/* --- boot work shared between workers -------------------------------------- */

/** Resolves once the fake document holds `n` frames. */
async function framesReach(dom: ReturnType<typeof installDom>, n: number): Promise<void> {
  for (let i = 0; i < 50 && dom.frames.length < n; i++) await settle();
  assert.equal(dom.frames.length, n);
}

test("workers booting together share one specifier read; a later one reads again and reuses the bundle", async () => {
  const dom = installDom();
  const { provider, reads } = specProvider(["https://a.example/w.js"]);
  const fetched: string[] = [];
  try {
    await withFetch((async (url: string) => {
      fetched.push(url);
      return new Response(BUNDLE);
    }) as typeof fetch, async () => {
      const workers = [1, 2, 3].map(() => new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } }));
      await framesReach(dom, 3);
      assert.equal(reads.length, 2, "one workerHash() and one workerResolvers() read");
      assert.deepEqual(fetched, ["https://a.example/w.js"]);
      // A worker started after the read settled reads the specifier again,
      // which may have changed onchain since, and reuses the verified bundle.
      const late = new AnonRpcWorker({ address: ADDRESS.toUpperCase().replace("0X", "0x"), preExisting: { rpcProvider: provider } });
      await framesReach(dom, 4);
      assert.equal(reads.length, 4, "the late worker read workerHash() and workerResolvers() again");
      assert.equal(fetched.length, 1);
      for (const w of [...workers, late]) w.close();
    });
  } finally {
    dom.restore();
  }
});

test("each frame gets a transferred copy of the bundle, and the page keeps its own", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      // The second worker boots from the page's kept bundle.
      const booted = [await bootedWorker(dom), await bootedWorker(dom)];
      for (const { frame } of booted) {
        const init = frame.posted[0] as { data: { bundleBytes: Uint8Array }; transfer: unknown[] };
        assert.deepEqual(init.data.bundleBytes, BUNDLE, "every worker gets the whole bundle");
        assert.equal(init.transfer.filter((t) => t instanceof ArrayBuffer).length, 1, "the bundle's buffer is transferred");
      }
      for (const { worker } of booted) worker.close();
    });
  } finally {
    dom.restore();
  }
});

test("closing one of two booting workers leaves their shared read to the other", async () => {
  const dom = installDom();
  const held = deferred();
  const { provider, reads } = specProvider(["https://a.example/w.js"], (data) =>
    data === SEL_WORKER_HASH ? held.promise : Promise.resolve(),
  );
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const a = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
      const b = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
      await settle();
      a.close();
      await assert.rejects(a.ready, /worker closed/);
      held.resolve();
      await framesReach(dom, 1);
      assert.equal(reads.length, 2, "the read continued for the worker still booting");
      b.close();
    });
  } finally {
    dom.restore();
  }
});

test("closing every worker waiting on a shared read stops it before the next read", async () => {
  const dom = installDom();
  const held = deferred();
  const { provider, reads } = specProvider(["https://a.example/w.js"], (data) =>
    data === SEL_WORKER_HASH ? held.promise : Promise.resolve(),
  );
  try {
    const a = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
    const b = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
    await settle();
    a.close();
    b.close();
    held.resolve();
    await settle();
    assert.deepEqual(reads, [SEL_WORKER_HASH], "no workerResolvers() read once every waiter closed");
    assert.equal(dom.frames.length, 0);
  } finally {
    dom.restore();
  }
});

test("a failed boot read is not kept: the next worker reads again", async () => {
  const dom = installDom();
  let fail = true;
  const { provider, reads } = specProvider(["https://a.example/w.js"], async () => {
    if (fail) throw new Error("provider unavailable");
  });
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const first = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
      await assert.rejects(first.ready, /provider unavailable/);
      fail = false;
      const second = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: provider } });
      await framesReach(dom, 1);
      assert.equal(reads.length, 3, "the failed read, then both reads again");
      assert.deepEqual(reads.slice(0, 2), [SEL_WORKER_HASH, SEL_WORKER_HASH]);
      second.close();
    });
  } finally {
    dom.restore();
  }
});

test("another provider reads the specifier itself but reuses the verified bundle", async () => {
  const dom = installDom();
  const one = specProvider(["https://a.example/w.js"]);
  const two = specProvider(["https://b.example/w.js"]);
  const fetched: string[] = [];
  try {
    await withFetch((async (url: string) => {
      fetched.push(url);
      return new Response(BUNDLE);
    }) as typeof fetch, async () => {
      const a = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: one.provider } });
      await framesReach(dom, 1);
      const b = new AnonRpcWorker({ address: ADDRESS, preExisting: { rpcProvider: two.provider } });
      await framesReach(dom, 2);
      assert.equal(one.reads.length, 2);
      assert.equal(two.reads.length, 2);
      assert.deepEqual(fetched, ["https://a.example/w.js"], "bytes matching the hash are not fetched again");
      a.close();
      b.close();
    });
  } finally {
    dom.restore();
  }
});

test("a cached chain check never stands in for another value's validation", async () => {
  const methods: string[] = [];
  const provider: RpcProvider = {
    async request({ method }) {
      methods.push(method);
      if (method === "eth_chainId") return "0x1";
      throw new Error("stop after the chain check");
    },
  };
  const first = new AnonRpcWorker({ address: ADDRESS, specifierChainId: 1, preExisting: { rpcProvider: provider } });
  await assert.rejects(first.ready, /stop after the chain check/);
  const second = new AnonRpcWorker({
    address: ADDRESS,
    specifierChainId: "1" as unknown as number,
    preExisting: { rpcProvider: provider },
  });
  await assert.rejects(second.ready, { name: "TypeError", code: "unsupported" });
  const boxed = new AnonRpcWorker({
    address: ADDRESS,
    specifierChainId: new Number(1) as unknown as number,
    preExisting: { rpcProvider: provider },
  });
  await assert.rejects(boxed.ready, { name: "TypeError", code: "unsupported" });
  assert.deepEqual(methods, ["eth_chainId", "eth_call"], "the first worker's check was not repeated");
});

/* --- the host's storage boundary -------------------------------------------- */

test("the host refuses storage keys and prefixes that are not strings (§11)", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, workerSide } = await bootedWorker(dom);
      const value = new Uint8Array([1]);
      for (const [method, args] of [
        ["storage.set", { key: 1, value }],
        ["storage.set", { key: ["a"], value }],
        ["storage.get", { key: 1 }],
        ["storage.has", { key: null }],
        ["storage.delete", { key: 1 }],
        ["storage.list", { prefix: 1 }],
        ["storage.clear", { prefix: ["a"] }],
      ] as const) {
        await assert.rejects(within(workerSide.call(method, args)), /storage (keys are|prefix is a) string/, method);
      }
      await within(workerSide.call("storage.set", { key: "k", value }));
      assert.deepEqual(await within(workerSide.call("storage.list", {})), ["k"]);
      worker.close();
    });
  } finally {
    dom.restore();
  }
});

/* --- the host's pinned bundle hash ------------------------------------------ */

test("a worker boots when the specifier pins the expected hash, in either case", async () => {
  const dom = installDom();
  const { provider } = specProvider(["https://a.example/w.js"]);
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const worker = new AnonRpcWorker({
        address: ADDRESS,
        expectedWorkerHash: HASH.toUpperCase().replace("0X", "0x"),
        preExisting: { rpcProvider: provider },
      });
      await framesReach(dom, 1);
      worker.close();
    });
  } finally {
    dom.restore();
  }
});

test("a worker whose specifier pins another hash fails before any bundle is fetched", async () => {
  const dom = installDom();
  const { provider } = specProvider(["https://a.example/w.js"]);
  const fetched: string[] = [];
  const other = "0x" + "ab".repeat(32);
  try {
    await withFetch((async (url: string) => {
      fetched.push(url);
      return new Response(BUNDLE);
    }) as typeof fetch, async () => {
      const worker = new AnonRpcWorker({ address: ADDRESS, expectedWorkerHash: other, preExisting: { rpcProvider: provider } });
      await assert.rejects(worker.ready, {
        name: "WorkerHashMismatchError",
        code: "protocol-error",
        expectedWorkerHash: other,
        actualWorkerHash: HASH,
      });
      assert.deepEqual(fetched, []);
      assert.equal(dom.frames.length, 0);
    });
  } finally {
    dom.restore();
  }
});

test("an expected hash that is not 0x and 64 hex digits fails before anything is read", async () => {
  const dom = installDom();
  try {
    for (const expectedWorkerHash of ["", "0x1234", HASH.slice(2), "0x" + "zz".repeat(32), 7 as unknown as string]) {
      const { provider, reads } = specProvider(["https://a.example/w.js"]);
      const worker = new AnonRpcWorker({ address: ADDRESS, expectedWorkerHash, preExisting: { rpcProvider: provider } });
      await assert.rejects(worker.ready, { name: "TypeError", code: "unsupported" });
      assert.deepEqual(reads, [], String(expectedWorkerHash));
    }
  } finally {
    dom.restore();
  }
});

test("a host's user-agent becomes one empty user-agent, last, through a worker, a replacing worker and a group", async () => {
  const dom = installDom();
  try {
    await withFetch((async () => new Response(BUNDLE)) as typeof fetch, async () => {
      const { worker, workerSide } = await bootedWorker(dom);
      const replacing = new ReplacingWorker({ start: () => worker });
      const pool = new WorkerPool({ start: () => worker, maxWorkers: 1 });
      for (const fetch of [worker.fetch, replacing.fetch, pool.group("a").fetch]) {
        const call = fetch("https://rpc.example/", {
          headers: [
            ["x-first", "1"],
            ["User-Agent", "host/1.0"],
            ["x-last", "2"],
          ],
        });
        const taken = await within(
          workerSide.call<{ callId: number; requestInit?: { headers?: [string, string][] } }>("acceptCall"),
        );
        assert.deepEqual(taken.requestInit?.headers, [
          ["x-first", "1"],
          ["x-last", "2"],
          ["user-agent", ""],
        ]);
        await workerSide.call("respond", {
          callId: taken.callId,
          ok: true,
          response: { status: 200, headers: [], body: new Uint8Array() },
        });
        assert.equal((await within(call)).status, 200);
      }
      pool.close();
      replacing.close();
    });
  } finally {
    dom.restore();
  }
});
