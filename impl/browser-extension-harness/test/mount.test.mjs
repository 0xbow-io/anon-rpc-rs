// The offscreen document's side (src/offscreen/mount.ts) against a fake
// browser harness and fake service-worker ports: a call whose body fails
// partway is still answered, a worker that fails after `ready`, attached or
// not, is evicted, a connection that goes takes no log entry with it, and log
// args cross as plain values.

import { test } from "node:test";
import assert from "node:assert/strict";
import { build } from "esbuild";
import { writeFile } from "node:fs/promises";
import { rmSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const HERE = dirname(fileURLToPath(import.meta.url));

// The browser harness, replaced: each AnonRpcWorker is recorded on
// globalThis.harness and driven by the test.
const FAKE_HARNESS = `
export class SpecifierChainError extends Error {}
export class WorkerHashMismatchError extends Error {}
export function normalizeWorkerHash(hash) {
  if (typeof hash !== "string" || !/^0x[0-9a-fA-F]{64}$/.test(hash)) {
    throw Object.assign(new TypeError("expectedWorkerHash must be 0x and 64 hex digits"), { code: "unsupported" });
  }
  return hash.toLowerCase();
}
export class AnonRpcWorker {
  constructor(init) {
    this.init = init;
    this.closed = false;
    this.ready = new Promise((res, rej) => { this.readyResolve = res; this.readyReject = rej; });
    this.ready.catch(() => {});
    this.logWaiters = [];
    this.fetches = [];
    globalThis.harness.workers.push(this);
  }
  fetch(url, init) {
    return new Promise((resolve, reject) => this.fetches.push({ url, init, resolve, reject }));
  }
  acceptLog(opts) {
    return new Promise((resolve, reject) => {
      const waiter = { resolve, reject, signal: opts?.signal };
      this.logWaiters.push(waiter);
      opts?.signal?.addEventListener("abort", () => {
        this.logWaiters = this.logWaiters.filter((w) => w !== waiter);
        reject(opts.signal.reason);
      });
    });
  }
  fail(err) {
    for (const w of this.logWaiters.splice(0)) w.reject(err);
  }
  close() {
    this.closed = true;
    this.fail(new Error("worker closed"));
  }
}
`;

const out = await build({
  entryPoints: [resolve(HERE, "../src/offscreen/mount.ts")],
  bundle: true,
  format: "esm",
  platform: "browser",
  target: "es2022",
  write: false,
  logLevel: "warning",
  plugins: [
    {
      name: "fake-harness",
      setup(b) {
        b.onResolve({ filter: /^@0xbow\/anon-rpc-rs-browser-harness$/ }, () => ({ path: "harness", namespace: "fake" }));
        b.onLoad({ filter: /.*/, namespace: "fake" }, () => ({ contents: FAKE_HARNESS, loader: "js" }));
      },
    },
  ],
});
const tmp = resolve(HERE, ".mount.built.mjs");
await writeFile(tmp, out.outputFiles[0].text);
process.on("exit", () => rmSync(tmp, { force: true }));
const { mountOffscreenHost } = await import(tmp);

const settle = () => new Promise((r) => setTimeout(r, 10));

/** Mounts a host behind a fake runtime; `connect()` opens a service-worker port to it. */
function mount() {
  let onConnect;
  globalThis.chrome = { runtime: { getURL: (p) => `chrome-extension://x/${p}`, onConnect: { addListener: (fn) => (onConnect = fn) } } };
  globalThis.harness = { workers: [] };
  mountOffscreenHost({ idleMs: Infinity });
  return {
    workers: globalThis.harness.workers,
    connect() {
      const received = [];
      let deliver;
      let disconnect;
      onConnect({
        name: "anon-rpc.worker",
        postMessage: (m) => received.push(m),
        disconnect() {},
        onMessage: { addListener: (fn) => (deliver = fn) },
        onDisconnect: { addListener: (fn) => (disconnect = fn) },
      });
      return { received, send: (m) => deliver(m), disconnect: () => disconnect() };
    },
  };
}

const BOOT = { t: "boot", address: "0x" + "11".repeat(20), iframeUrl: "chrome-extension://x/sandbox.html", reuse: true };

test("a response whose body fails partway ends its stream with the failure", async () => {
  const host = mount();
  const sw = host.connect();
  sw.send(BOOT);
  const [worker] = host.workers;
  worker.readyResolve();
  sw.send({ t: "fetch", callId: 1, url: "https://rpc.example/", request: { method: "GET" } });
  await settle();
  const failing = new Response(new ReadableStream({ pull: (c) => c.error(new Error("circuit dropped")) }));
  worker.fetches[0].resolve(failing);
  await settle();
  const answer = sw.received.find((m) => m.t === "response");
  assert.equal(answer?.ok, true, "headers are answered before the body");
  sw.send({ t: "body.pull", ch: "response", callId: 1 });
  await settle();
  const ended = sw.received.find((m) => m.t === "body.error");
  assert.match(ended?.error.message, /circuit dropped/);
});

test("forwarded entries are decoded and passed to the worker beside the request members (§9.1)", async () => {
  const host = mount();
  const sw = host.connect();
  sw.send(BOOT);
  const [worker] = host.workers;
  worker.readyResolve();
  const forwarded = ["o", "anonOptions", ["o", "isolationKey", "account-1"], "bytes", ["b", "01"], "missing", ["u"]];
  sw.send({ t: "fetch", callId: 1, url: "https://rpc.example/", request: { method: "GET" }, forwarded });
  await settle();
  const init = worker.fetches[0].init;
  assert.deepEqual(init.anonOptions, { isolationKey: "account-1" });
  assert.deepEqual(init.bytes, new Uint8Array([1]));
  assert.ok(Object.hasOwn(init, "missing") && init.missing === undefined);
  assert.equal(init.method, "GET");
});

test("a worker that fails after ready is evicted and reported", async () => {
  const host = mount();
  const sw = host.connect();
  sw.send(BOOT);
  const [first] = host.workers;
  first.readyResolve();
  await settle();
  assert.ok(sw.received.some((m) => m.t === "ready"));
  first.fail(new Error("worker error: boom"));
  await settle();
  const failed = sw.received.find((m) => m.t === "failed");
  assert.match(failed?.error.message, /boom/);
  // A new service worker asking for the same worker gets a fresh boot.
  host.connect().send(BOOT);
  assert.equal(host.workers.length, 2);
});

test("a connection that goes withdraws its log wait, and the next one gets what the worker logged meanwhile", async () => {
  const host = mount();
  const sw = host.connect();
  sw.send(BOOT);
  const [worker] = host.workers;
  worker.readyResolve();
  await settle();
  const [connectionWait] = worker.logWaiters;
  sw.disconnect();
  await settle();
  assert.equal(worker.logWaiters.length, 1);
  assert.notEqual(worker.logWaiters[0], connectionWait, "the connection's acceptLog was withdrawn");
  assert.ok(!sw.received.some((m) => m.t === "failed"), "a connection going is not a worker failure");
  worker.logWaiters.shift().resolve({ level: "info", args: ["while away"] });
  await settle();
  const next = host.connect();
  next.send(BOOT);
  await settle();
  assert.equal(host.workers.length, 1, "the worker was reused");
  assert.deepEqual(next.received.find((m) => m.t === "log")?.args, ["while away"]);
});

test("a worker that fails while no connection is attached leaves the cache", async () => {
  const host = mount();
  const sw = host.connect();
  sw.send(BOOT);
  const [first] = host.workers;
  first.readyResolve();
  await settle();
  sw.disconnect();
  await settle();
  first.fail(new Error("worker error: boom"));
  await settle();
  assert.ok(first.closed);
  host.connect().send(BOOT);
  assert.equal(host.workers.length, 2, "the next boot is a fresh one");
});

test("log args cross as plain values, and one that is not plain as its string", async () => {
  const host = mount();
  const sw = host.connect();
  sw.send(BOOT);
  const [worker] = host.workers;
  worker.readyResolve();
  await settle();
  const cyclic = [new Uint8Array(3)];
  cyclic.push(cyclic);
  worker.logWaiters.shift().resolve({
    level: "info",
    args: [new Uint8Array(2), { key: new Uint8Array(4), n: 10n }, [new Uint8Array(2)], cyclic],
  });
  await settle();
  const log = sw.received.find((m) => m.t === "log");
  assert.deepEqual(log?.args, [["b", "0000"], "[object Object]", ["a", ["b", "0000"]], "[unserializable array]"]);
});

test("a config arrives decoded, and key order does not split the cache", async () => {
  const host = mount();
  host.connect().send({ ...BOOT, config: ["o", "a", 1, "key", ["b", "0102"]] });
  const [worker] = host.workers;
  assert.deepEqual(worker.init.config, { a: 1, key: new Uint8Array([1, 2]) });
  host.connect().send({ ...BOOT, config: ["o", "key", ["b", "0102"], "a", 1] });
  assert.equal(host.workers.length, 1, "the same config in another key order reuses the worker");
});

test("a malformed expected hash is refused before the cache, and a pin's case does not split it", async () => {
  const host = mount();
  const hash = "0x" + "ab".repeat(32);
  host.connect().send(BOOT);
  host.connect().send({ ...BOOT, expectedWorkerHash: hash });
  host.connect().send({ ...BOOT, expectedWorkerHash: hash.toUpperCase().replace("0X", "0x") });
  assert.equal(host.workers.length, 2, "a pin in another case reuses the pinned worker");
  assert.equal(host.workers[1].init.expectedWorkerHash, hash);
  for (const malformed of ["", null, hash.toUpperCase()]) {
    const sw = host.connect();
    sw.send({ ...BOOT, expectedWorkerHash: malformed });
    assert.equal(host.workers.length, 2, `${JSON.stringify(malformed)} reuses no worker and starts none`);
    assert.equal(sw.received.find((m) => m.t === "failed")?.error?.code, "unsupported");
  }
});
