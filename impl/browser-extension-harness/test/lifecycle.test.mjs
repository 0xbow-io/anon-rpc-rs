// The extension's AnonRpcWorker, in both modes, closed while its own part of
// the boot is still running: before the offscreen document exists, and before
// the in-page worker is constructed. Neither may go on to create anything, and
// a call caught in the gap must settle rather than hang.
//
// The browser harness's own lifecycle is tested in its package; this is the
// layer in front of it, against a fake `chrome` (the e2es cover the real one).

import { test } from "node:test";
import assert from "node:assert/strict";
import { build } from "esbuild";
import { writeFile } from "node:fs/promises";
import { rmSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const HERE = dirname(fileURLToPath(import.meta.url));

const out = await build({
  entryPoints: [resolve(HERE, "../src/background/index.ts")],
  bundle: true,
  format: "esm",
  platform: "browser",
  target: "es2022",
  write: false,
  logLevel: "warning",
});
const tmp = resolve(HERE, ".lifecycle.built.mjs");
await writeFile(tmp, out.outputFiles[0].text);
// rmSync for the reason wire.test.mjs gives: an exit handler cannot await.
process.on("exit", () => rmSync(tmp, { force: true }));
const { AnonRpcWorker, RpcError, SpecifierChainError, WorkerHashMismatchError } = await import(tmp);

const ORIGIN = "chrome-extension://abcdefghijklmnop/";

function deferred() {
  let resolve;
  const promise = new Promise((r) => (resolve = r));
  return { promise, resolve };
}
const settle = () => new Promise((r) => setTimeout(r, 10));
const within = (p, ms = 500) =>
  Promise.race([p, new Promise((_, rej) => setTimeout(() => rej(new Error(`still pending after ${ms} ms`)), ms))]);

/** A fake extension context; `assets` gates the packaged-asset checks. */
function installChrome({ offscreen, assets = Promise.resolve() }) {
  const record = { created: 0, connects: 0, sent: [] };
  const port = {
    name: "anon-rpc.worker",
    connected: true,
    postMessage(msg) {
      // As Chrome does: posting on a disconnected port throws.
      if (!port.connected) throw new Error("Attempting to use a disconnected port object");
      record.sent.push(msg);
    },
    disconnect() {
      port.connected = false;
    },
    onMessage: { addListener: (fn) => (record.deliver = fn) },
    onDisconnect: { addListener() {} },
  };
  globalThis.chrome = {
    runtime: {
      getURL: (p) => ORIGIN + p,
      getPlatformInfo: async () => ({ os: "test" }),
      connect() {
        record.connects++;
        return port;
      },
      onConnect: { addListener() {} },
    },
    ...(offscreen
      ? {
          offscreen: {
            hasDocument: async () => false,
            createDocument: async () => void record.created++,
          },
        }
      : {}),
  };
  const realFetch = globalThis.fetch;
  globalThis.fetch = async () => {
    await assets;
    return new Response("");
  };
  return {
    record,
    port,
    restore() {
      delete globalThis.chrome;
      globalThis.fetch = realFetch;
    },
  };
}

function countingProvider() {
  const calls = [];
  return { calls, rpcProvider: { request: async (args) => (calls.push(args), new Promise(() => {})) } };
}

test("offscreen mode: close during the asset check creates no document and opens no port", async () => {
  const gate = deferred();
  const env = installChrome({ offscreen: true, assets: gate.promise });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    worker.close();
    await assert.rejects(worker.ready, /worker closed/);
    gate.resolve();
    await settle();
    assert.equal(env.record.created, 0, "no offscreen document after close");
    assert.equal(env.record.connects, 0, "no port after close");
    assert.deepEqual(env.record.sent, []);
  } finally {
    env.restore();
  }
});

test("offscreen mode: a POST whose body is still being read when close() lands settles", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle(); // booted far enough to have its port
    assert.equal(env.record.connects, 1);
    const call = worker.fetch("https://rpc.example/", { method: "POST", body: '{"id":1}' });
    worker.close();
    await assert.rejects(within(call), /worker closed/);
  } finally {
    env.restore();
  }
});

test("page mode: close during the asset check never constructs the worker", async () => {
  const gate = deferred();
  const env = installChrome({ offscreen: false, assets: gate.promise });
  globalThis.document = {};
  try {
    const { rpcProvider, calls } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    worker.close();
    // Settled by the close itself, while the asset check is still pending.
    await assert.rejects(within(worker.ready), { message: "worker closed", code: "closed" });
    await assert.rejects(within(worker.fetch("https://rpc.example/")), { message: "worker closed", code: "closed" });
    gate.resolve();
    await settle();
    assert.deepEqual(calls, [], "no specifier read after close");
  } finally {
    delete globalThis.document;
    env.restore();
  }
});

test("offscreen mode: the specifier chain reaches the offscreen document's boot", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({
      address: "0x" + "11".repeat(20),
      specifierChainId: 11155111,
      preExisting: { rpcProvider },
    });
    await settle();
    const boot = env.record.sent.find((m) => m.t === "boot");
    assert.equal(boot?.specifierChainId, 11155111);
    worker.close();
  } finally {
    env.restore();
  }
});

test("offscreen mode: the expected worker hash reaches the offscreen document's boot", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const expectedWorkerHash = "0x" + "ab".repeat(32);
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), expectedWorkerHash, preExisting: { rpcProvider } });
    await settle();
    const boot = env.record.sent.find((m) => m.t === "boot");
    assert.equal(boot?.expectedWorkerHash, expectedWorkerHash);
    worker.close();
  } finally {
    env.restore();
  }
});

test("page mode: close() after the worker exists removes its iframe before returning", { timeout: 10_000 }, async () => {
  // Every fetch answers "", so the bundle is the empty file and the asset
  // check passes; the boot then waits on an iframe that never says ready.
  const env = installChrome({ offscreen: false });
  const word = (n) => n.toString(16).padStart(64, "0");
  const url = Buffer.from("https://b.example/w.js").toString("hex");
  const resolvers = "0x" + word(32) + word(1) + word(32) + word(url.length / 2) + url.padEnd(64, "0");
  const EMPTY_KECCAK = "0xc5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470";
  const frames = [];
  let appended;
  const append = new Promise((r) => (appended = r));
  globalThis.document = {
    createElement: () => {
      const frame = { removed: false, style: {}, setAttribute() {}, contentWindow: { postMessage() {} } };
      frame.remove = () => (frame.removed = true);
      frames.push(frame);
      return frame;
    },
    body: { appendChild: () => appended() },
  };
  globalThis.window = { addEventListener() {}, removeEventListener() {} };
  // The page the harness checks iframeUrl against (§6). Node gives a
  // chrome-extension: URL the opaque origin "null", so that is its origin here.
  globalThis.location = { href: ORIGIN, origin: new URL(ORIGIN).origin };
  let worker;
  try {
    const rpcProvider = {
      request: async ({ params }) => (params[0].data === "0x3898587d" ? EMPTY_KECCAK : resolvers),
    };
    worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await within(append, 2000);
    worker.close();
    assert.equal(frames.length, 1);
    assert.equal(frames[0].removed, true, "removed before close() returned");
    await assert.rejects(within(worker.ready), /worker closed/);
  } finally {
    // A close that has not finished by now (an assertion above failed) gets
    // to finish before the fakes it uses are removed, so it releases its port.
    worker?.close();
    await settle();
    delete globalThis.document;
    delete globalThis.window;
    delete globalThis.location;
    env.restore();
  }
});

test("offscreen mode: a Request input's signal, redirect and headers reach the offscreen document", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    const ac = new AbortController();
    const call = worker.fetch(new Request("https://rpc.example/a", { signal: ac.signal, redirect: "manual" }));
    void worker.fetch("https://rpc.example/b", { headers: { cookie: "c=1", "x-a": "1" } }).catch(() => {});
    await settle();
    const fetches = env.record.sent.filter((m) => m.t === "fetch");
    assert.equal(fetches[0].request.redirect, "manual");
    assert.deepEqual(Object.fromEntries(fetches[1].request.headers), { cookie: "c=1", "x-a": "1", "user-agent": "" });
    ac.abort();
    await assert.rejects(within(call), { name: "AbortError" });
    assert.ok(env.record.sent.some((m) => m.t === "abort" && m.callId === fetches[0].callId));
    worker.close();
  } finally {
    env.restore();
  }
});

test("offscreen mode: a failed call and a close reject with RpcError, an abort with its own reason", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    const failing = worker.fetch("https://rpc.example/a");
    const ac = new AbortController();
    const aborted = worker.fetch("https://rpc.example/b", { signal: ac.signal });
    const pending = worker.fetch("https://rpc.example/c");
    await settle();
    const [first] = env.record.sent.filter((m) => m.t === "fetch");
    env.record.deliver({
      t: "response",
      callId: first.callId,
      ok: false,
      error: { name: "TypeError", message: "fetch failed", code: "network-error" },
    });
    await assert.rejects(within(failing), (e) => e instanceof RpcError && e.code === "network-error");
    const reason = { mine: true };
    ac.abort(reason);
    await assert.rejects(within(aborted), (e) => e === reason);
    worker.close();
    await assert.rejects(within(pending), (e) => e instanceof RpcError && e.code === "closed");
  } finally {
    env.restore();
  }
});

test("offscreen mode: forwarded entries reach the offscreen document encoded, from init alone (§9.1)", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    void worker
      .fetch("https://rpc.example/a", { mode: "cors", anonOptions: { isolationKey: "account-1" }, bytes: new Uint8Array([1]) })
      .catch(() => {});
    void worker.fetch(new Request("https://rpc.example/b")).catch(() => {});
    await assert.rejects(worker.fetch("https://rpc.example/c", { fn: () => 1 }), TypeError);
    await settle();
    const fetches = env.record.sent.filter((m) => m.t === "fetch");
    assert.equal(fetches.length, 2, "a call whose entry is not plain is never sent");
    assert.deepEqual(fetches[0].forwarded, [
      "o",
      "mode",
      "cors",
      "anonOptions",
      ["o", "isolationKey", "account-1"],
      "bytes",
      ["b", "01"],
    ]);
    assert.equal(fetches[1].forwarded, undefined);
    worker.close();
  } finally {
    env.restore();
  }
});

test("offscreen mode: a forwarded getter is read once", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    let reads = 0;
    const init = {
      get anonOptions() {
        reads += 1;
        return { isolationKey: `account-${reads}` };
      },
    };
    void worker.fetch("https://rpc.example/a", init).catch(() => {});
    void worker
      .fetch("https://rpc.example/b", Object.create({ headers: { "x-auth": "token" } }))
      .catch(() => {});
    await settle();
    const [fetch, inherited] = env.record.sent.filter((m) => m.t === "fetch");
    assert.deepEqual(fetch.forwarded, ["o", "anonOptions", ["o", "isolationKey", "account-1"]]);
    assert.equal(reads, 1);
    assert.deepEqual(
      inherited.request.headers,
      [
        ["x-auth", "token"],
        ["user-agent", ""],
      ],
      "an inherited headers member still counts",
    );
    worker.close();
  } finally {
    env.restore();
  }
});

test("offscreen mode: a chain refusal arrives as a SpecifierChainError, and the port is released", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    const message = "the bootstrap RPC is on chain 1, but the specifier is published on chain 11155111";
    env.record.deliver({
      t: "failed",
      error: { name: "SpecifierChainError", message, code: "protocol-error" },
      chain: { expected: 11155111, actual: "1" },
    });
    await assert.rejects(worker.ready, (e) => {
      assert.ok(e instanceof SpecifierChainError && e instanceof RpcError);
      assert.equal(e.message, message);
      assert.equal(e.code, "protocol-error");
      assert.equal(e.expectedChainId, 11155111);
      assert.equal(e.actualChainId, "1");
      return true;
    });
    assert.equal(env.port.connected, false, "the failed instance disconnects its port");
  } finally {
    env.restore();
  }
});

test("offscreen mode: a hash refusal arrives as a WorkerHashMismatchError", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const expected = "0x" + "ab".repeat(32);
    const actual = "0x" + "cd".repeat(32);
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), expectedWorkerHash: expected, preExisting: { rpcProvider } });
    await settle();
    env.record.deliver({
      t: "failed",
      error: { name: "WorkerHashMismatchError", message: "pinned elsewhere", code: "protocol-error" },
      pin: { expected, actual },
    });
    await assert.rejects(worker.ready, (e) => {
      assert.ok(e instanceof WorkerHashMismatchError && e instanceof RpcError);
      assert.equal(e.code, "protocol-error");
      assert.equal(e.expectedWorkerHash, expected);
      assert.equal(e.actualWorkerHash, actual);
      assert.ok(Symbol.for("anon-rpc-rs.worker-failure") in e, "a ReplacingWorker reads the failure mark to replace the worker");
      return true;
    });
  } finally {
    env.restore();
  }
});

test("offscreen mode: a malformed hash or address fails ready with a TypeError, and a remote failure is an RpcError", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    for (const init of [
      { address: "0x" + "11".repeat(20), expectedWorkerHash: "0x12" },
      { address: "0x12", preExisting: { rpcProvider } },
    ]) {
      const refused = new AnonRpcWorker({ preExisting: { rpcProvider }, ...init });
      await assert.rejects(refused.ready, (e) => e instanceof TypeError && e.code === "unsupported");
    }
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    await settle();
    env.record.deliver({ t: "failed", error: { name: "TypeError", message: "refused", code: "unsupported" } });
    await assert.rejects(worker.ready, (e) => e instanceof RpcError && e.name === "TypeError" && e.code === "unsupported");
  } finally {
    env.restore();
  }
});

test("offscreen mode: close() fails calls with code closed", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({ address: "0x" + "11".repeat(20), preExisting: { rpcProvider } });
    worker.close();
    await assert.rejects(worker.ready, { message: "worker closed", code: "closed" });
  } finally {
    env.restore();
  }
});

test("offscreen mode: config crosses tagged, and one that is not plain is refused before anything is created", async () => {
  const env = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    const worker = new AnonRpcWorker({
      address: "0x" + "11".repeat(20),
      config: { key: new Uint8Array([1, 2]) },
      preExisting: { rpcProvider },
    });
    await settle();
    const boot = env.record.sent.find((m) => m.t === "boot");
    assert.deepEqual(boot.config, ["o", "key", ["b", "0102"]]);
    worker.close();
  } finally {
    env.restore();
  }
  const refusing = installChrome({ offscreen: true });
  try {
    const { rpcProvider } = countingProvider();
    assert.throws(
      () =>
        new AnonRpcWorker({
          address: "0x" + "11".repeat(20),
          config: { when: new Date(0) },
          preExisting: { rpcProvider },
        }),
      TypeError,
    );
    assert.equal(refusing.record.created, 0);
    assert.equal(refusing.record.connects, 0);
  } finally {
    refusing.restore();
  }
});
