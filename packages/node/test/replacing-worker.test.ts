import assert from "node:assert/strict";
import { test } from "node:test";

import { ErrorCode, ReplacingWorker, RpcError, WorkerPool, type WorkerStart } from "@0xbow/anon-rpc-rs-node";

import { abiStrings, fixture, localServer, temporaryDir } from "./support.ts";

// The behaviour is the anon-rpc crate's, tested there; these tests check that
// the add-on reaches it and that its failures are this package's RpcError.
const passthrough = fixture("passthrough-worker.js");
const start = (): WorkerStart => ({
  bundle: passthrough,
  init: { storageDir: temporaryDir(), allowPrivateNetworks: true },
});
const isCode = (code: string) => (error: unknown) => error instanceof RpcError && error.code === code;

/** A server that answers every request `ok`, one per connection. */
function okServer() {
  return localServer(async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\nconnection: close\r\n\r\nok");
  });
}

test("a replacing worker answers after a failed call", async (t) => {
  const server = await okServer();
  const worker = new ReplacingWorker({ start: start(), callTimeoutMs: 5_000 });
  t.after(() => {
    worker.close();
    server.close();
  });
  // Nothing listens on port 1, so the first call fails; the crate's tests cover replacement.
  await assert.rejects(worker.fetch("http://127.0.0.1:1/"), RpcError);
  assert.equal(await (await worker.fetch(server.url())).text(), "ok");
  worker.close();
  await assert.rejects(worker.fetch(server.url()), isCode(ErrorCode.closed));
});

test("a pool gives each key one group and closes them all", async (t) => {
  const server = await okServer();
  t.after(() => server.close());
  const pool = new WorkerPool({ start: start(), maxWorkers: 1 });
  const group = pool.group("a");
  assert.equal(pool.group("a"), group);
  await group.ready();
  assert.equal(await (await group.fetch(server.url())).text(), "ok");
  pool.close();
  await assert.rejects(group.fetch(server.url()), isCode(ErrorCode.closed));
  assert.throws(() => pool.group("b"), isCode(ErrorCode.closed));
});

test("a pool group passes forwarded entries to its worker", async (t) => {
  const echo = `(async () => {
    anonRpcWorker.signalReady();
    for (;;) {
      const call = await anonRpcWorker.acceptCall();
      call.respond({ status: 200, headers: [], body: new TextEncoder().encode(String(call.requestInit.anonOptions.isolationKey)) });
    }
  })();`;
  const pool = new WorkerPool({
    start: { bundle: new TextEncoder().encode(echo), init: { storageDir: temporaryDir() } },
    maxWorkers: 1,
  });
  t.after(() => pool.close());
  const response = await pool.group("a").fetch("http://x.invalid/", { anonOptions: { isolationKey: "account-1" } });
  assert.equal(await response.text(), "account-1");
});

test("a closed group's key names a new group", async (t) => {
  const server = await okServer();
  const pool = new WorkerPool({ start: start(), maxWorkers: 1 });
  t.after(() => {
    pool.close();
    server.close();
  });
  const first = pool.group("a");
  first.close();
  const second = pool.group("a");
  assert.notEqual(second, first);
  assert.equal(await (await second.fetch(server.url())).text(), "ok");
});

test("a pool that refused a bundle hash fails group() for a key it already has", async (t) => {
  // Pins bundle 0x01..01 (`workerHash()`) and names one resolver.
  const pinned = {
    request: async ({ params }: { params?: unknown }) =>
      (params as [{ data: string }])[0].data === "0x3898587d" ? `0x${"01".repeat(32)}` : abiStrings(["http://127.0.0.1:9/w.js"]),
  };
  const pool = new WorkerPool({
    start: {
      specifier: {
        address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
        preExisting: { rpcProvider: pinned },
        expectedWorkerHash: `0x${"ab".repeat(32)}`,
        storageDir: temporaryDir(),
      },
    },
    maxWorkers: 1,
  });
  t.after(() => pool.close());
  const group = pool.group("a");
  const refused = (error: unknown) => isCode(ErrorCode.protocolError)(error) && /pins bundle/.test((error as Error).message);
  await assert.rejects(group.ready(), refused);
  assert.throws(() => pool.group("a"), refused);
});

test("a pool refuses a budget it cannot keep", () => {
  for (const budget of [{ maxWorkers: 0 }, { maxWorkers: 1, spare: 2 }, { maxWorkers: 1, idleCloseMs: -1 }]) {
    assert.throws(() => new WorkerPool({ start: start(), ...budget }), isCode(ErrorCode.unsupported));
  }
});

test("a specifier start needs a provider", () => {
  assert.throws(
    () => new ReplacingWorker({ start: { specifier: { address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27" } } }),
    TypeError,
  );
});

test("a start or deadline JSON cannot carry is refused, not dropped", () => {
  const rpcProvider = { request: async () => null };
  const address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";
  const refused = [
    () => new ReplacingWorker({ start: start(), callTimeoutMs: Number.NaN }),
    () => new ReplacingWorker({ start: start(), readyTimeoutMs: Number.POSITIVE_INFINITY }),
    () => new WorkerPool({ start: start(), maxWorkers: 1, spare: Number.NaN }),
    () =>
      new ReplacingWorker({
        start: { specifier: { address, preExisting: { rpcProvider }, expectedWorkerHash: null as unknown as string } },
      }),
  ];
  for (const make of refused) assert.throws(make, isCode(ErrorCode.unsupported));
});

test("a start that names more than one form is refused", () => {
  const both = { ...start(), tor: {} } as unknown as WorkerStart;
  assert.throws(() => new ReplacingWorker({ start: both }), isCode(ErrorCode.unsupported));
});
