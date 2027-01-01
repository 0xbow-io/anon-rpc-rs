// The JavaScript facade over a fake native module.

import assert from "node:assert/strict";
import { beforeEach, mock, test } from "node:test";

import { AnonRpcWorker, ReplacingWorker, RpcError, WorkerPool } from "@0xbow/anon-rpc-rs-react-native";
import native from "../src/NativeAnonRpc";
import { nativeModule } from "./react-native";

type Pending = { resolve: (value: string) => void; reject: (error: unknown) => void };

const fake = {
  calls: [] as [string, ...unknown[]][],
  pending: new Map<number, Pending>(),
  /** Record a call; a synchronous create's `null` is its success. */
  record(name: string, ...args: unknown[]): null {
    fake.calls.push([name, ...args]);
    return null;
  },
  callsOf(name: string) {
    return fake.calls.filter(([called]) => called === name).map(([, ...args]) => args);
  },
  /** A promise the test settles through `pending`, keyed by call id. */
  hold(callId: number): Promise<string> {
    return new Promise((resolve, reject) => fake.pending.set(callId, { resolve, reject }));
  },
};

Object.assign(nativeModule, {
  createTor: (...args: unknown[]) => fake.record("createTor", ...args),
  createDirect: (...args: unknown[]) => fake.record("createDirect", ...args),
  createReplacing: (...args: unknown[]) => fake.record("createReplacing", ...args),
  createPool: (...args: unknown[]) => fake.record("createPool", ...args),
  poolGroup: (...args: unknown[]) => fake.record("poolGroup", ...args),
  closePool: (...args: unknown[]) => fake.record("closePool", ...args),
  ready: async (...args: unknown[]) => fake.record("ready", ...args),
  fetch: (workerId: number, callId: number, request: string) => {
    fake.record("fetch", workerId, callId, request);
    return fake.hold(callId);
  },
  acceptLog: (workerId: number, callId: number) => {
    fake.record("acceptLog", workerId, callId);
    return fake.hold(callId);
  },
  cancel: (callId: number) => {
    fake.record("cancel", callId);
    fake.pending.get(callId)?.reject(Object.assign(new Error("operation cancelled"), { code: "cancelled" }));
  },
  close: (...args: unknown[]) => fake.record("close", ...args),
});

const tick = () => new Promise((resolve) => setTimeout(resolve, 0));

/** The call id of the latest native call named `name`. */
function lastCallId(name: string): number {
  return fake.callsOf(name).at(-1)![1] as number;
}

/** Checks the properties of `error` that `expected` names. */
function fails(error: unknown, expected: Record<string, unknown>): void {
  assert.throws(() => {
    throw error;
  }, expected);
}

beforeEach(() => {
  fake.calls = [];
  fake.pending.clear();
});

test("fetch works as a free function and returns a WHATWG Response", async () => {
  const worker = AnonRpcWorker.direct();
  const { fetch } = worker;
  const response = fetch("https://rpc.example/", {
    method: "POST",
    headers: { "content-type": "application/json" },
    body: "hi",
  });
  await tick();
  const [workerId, callId, request] = fake.callsOf("fetch")[0]!;
  assert.deepEqual(JSON.parse(request as string), {
    head: {
      method: "POST",
      url: "https://rpc.example/",
      headers: [["content-type", "application/json"]],
    },
    text: "hi",
    text_response: true,
  });
  assert.deepEqual(fake.callsOf("createDirect")[0], [workerId]);
  fake.pending.get(callId as number)!.resolve(
    JSON.stringify({ status: 200, headers: [["x-a", "1"]], url: "https://rpc.example/final", body: "b2s=" }),
  );
  const result = await response;
  assert.equal(result.status, 200);
  assert.equal(result.headers.get("x-a"), "1");
  assert.equal(result.url, "https://rpc.example/final");
  assert.equal(await result.text(), "ok");
});

test("forwarded entries cross in the head, tagged, and one that is not plain rejects the fetch", async () => {
  const worker = AnonRpcWorker.direct();
  const init = {
    mode: "cors",
    anonOptions: { isolationKey: "account-1" },
    bytes: new Uint8Array([1]),
    missing: undefined,
    zero: -0,
  } as RequestInit;
  worker.fetch("https://rpc.example/", init);
  worker.fetch(new Request("https://rpc.example/"));
  await assert.rejects(worker.fetch("https://rpc.example/", { fn: () => 1 } as RequestInit), TypeError);
  await tick();
  const heads = fake.callsOf("fetch").map(([, , request]) => JSON.parse(request as string).head);
  assert.equal(heads.length, 2);
  assert.deepEqual(heads[0].fields, {
    map: [
      ["mode", "cors"],
      ["anonOptions", { map: [["isolationKey", "account-1"]] }],
      ["bytes", { bytes: "AQ==" }],
      ["missing", { undefined: true }],
      ["zero", { number: "-0" }],
    ],
  });
  assert.equal(heads[1].fields, undefined);
});

test("string and byte bodies cross without reading the Request", async () => {
  // React Native's Request reads its body through a native Blob.
  const read = mock.method(Request.prototype, "arrayBuffer");
  const worker = AnonRpcWorker.tor();
  worker.fetch("https://rpc.example/");
  worker.fetch("https://rpc.example/", { method: "POST", body: "hi" });
  // Byte bodies are copied when fetch is called.
  const bytes = new Uint8Array([0, 104, 105]);
  worker.fetch("https://rpc.example/", { method: "POST", body: bytes.subarray(1) });
  worker.fetch("https://rpc.example/", { method: "POST", body: bytes.buffer });
  bytes.fill(120);
  worker.fetch(new Request("https://rpc.example/", { method: "POST", body: "hi" }));
  await tick();
  const bodies = fake.callsOf("fetch").map(([, , request]) => {
    const { body, text } = JSON.parse(request as string);
    return text === undefined ? body : { text };
  });
  assert.deepEqual(bodies, [undefined, { text: "hi" }, "aGk=", "AGhp", "aGk="]);
  assert.equal(read.mock.callCount(), 1);
  read.mock.restore();
});

test("an AbortSignal cancels the native operation", async () => {
  const worker = AnonRpcWorker.tor();
  const controller = new AbortController();
  const response = worker.fetch("https://rpc.example/", { signal: controller.signal });
  await tick();
  controller.abort();
  await assert.rejects(response, { name: "AbortError" });
  assert.deepEqual(fake.callsOf("cancel"), [[lastCallId("fetch")]]);

  // An already aborted signal starts nothing.
  await assert.rejects(worker.fetch("https://rpc.example/", { signal: controller.signal }), { name: "AbortError" });
  assert.equal(fake.callsOf("fetch").length, 1);

  // Nor does a signal that aborts while the body is read.
  const reading = new AbortController();
  const posted = worker.fetch(new Request("https://rpc.example/", { method: "POST", body: "hi" }), {
    signal: reading.signal,
  });
  reading.abort();
  await assert.rejects(posted, { name: "AbortError" });
  assert.equal(fake.callsOf("fetch").length, 1);

  // A caller's reason, even null, is the rejection.
  const nulled = new AbortController();
  nulled.abort(null);
  const reason = await worker.fetch("https://rpc.example/", { signal: nulled.signal }).then(
    () => "fetched",
    (error: unknown) => error,
  );
  assert.equal(reason, null);
});

test("a worker-defined failure code reaches RpcError.code unchanged", async () => {
  const worker = AnonRpcWorker.tor();
  const response = worker.fetch("https://rpc.example/");
  await tick();
  fake.pending
    .get(lastCallId("fetch"))!
    .reject(Object.assign(new Error("chain 7"), { code: "unsupported-chain" }));
  const error = await response.catch((e: unknown) => e);
  assert.ok(error instanceof RpcError);
  fails(error, { name: "RpcError", code: "unsupported-chain", message: "chain 7" });
});

test("a rejection's details become own properties of the RpcError", async () => {
  const worker = AnonRpcWorker.tor();
  const reject = async (userInfo: unknown) => {
    const response = worker.fetch("https://rpc.example/");
    await tick();
    fake.pending
      .get(lastCallId("fetch"))!
      .reject(Object.assign(new Error("x"), { code: "network-error", userInfo }));
    return response.catch((e: unknown) => e);
  };

  const details = { map: [["torKind", "RemoteStreamError"], ["code", "shadowed"], ["n", { number: "NaN" }]] };
  const error = await reject({ details: JSON.stringify(details) });
  assert.ok(error instanceof RpcError);
  fails(error, { name: "RpcError", code: "network-error", message: "x", torKind: "RemoteStreamError" });
  assert.equal(Object.getOwnPropertyDescriptor(error, "torKind")?.enumerable, true);
  assert.ok(Number.isNaN((error as { n?: unknown }).n));

  for (const userInfo of [null, {}, { details: "{" }, { details: '{"map":7}' }, { details: '"text"' }]) {
    const plain = await reject(userInfo);
    assert.ok(plain instanceof RpcError);
    fails(plain, { name: "RpcError", code: "network-error", message: "x" });
    assert.ok(!("torKind" in (plain as RpcError)));
  }
});

test("acceptLog decodes tagged arguments and an abort cancels it", async () => {
  const worker = AnonRpcWorker.tor();
  const entry = worker.acceptLog();
  await tick();
  fake.pending.get(lastCallId("acceptLog"))!.resolve(
    JSON.stringify({
      level: "info",
      args: ["a", 1, { undefined: true }, { number: "NaN" }, { bytes: "Bw==" }, { object: [["k", [true]]] }],
    }),
  );
  assert.deepEqual(await entry, { level: "info", args: ["a", 1, undefined, NaN, new Uint8Array([7]), { k: [true] }] });

  const controller = new AbortController();
  const aborted = worker.acceptLog({ signal: controller.signal });
  await tick();
  controller.abort();
  await assert.rejects(aborted, { name: "AbortError" });
  assert.deepEqual(fake.callsOf("cancel"), [[lastCallId("acceptLog")]]);

  // An already aborted signal takes nothing.
  await assert.rejects(worker.acceptLog({ signal: controller.signal }), { name: "AbortError" });
  assert.equal(fake.callsOf("acceptLog").length, 2);
});

test("each plain create passes its wire document to the native module", async () => {
  const workers = [
    AnonRpcWorker.tor({ stateDir: "/state" }),
    AnonRpcWorker.tor({ stateDir: "/state", cacheDir: "/cache" }),
    AnonRpcWorker.direct(),
  ];
  await Promise.all(workers.map((worker) => worker.ready));
  const documents = (name: string) => fake.callsOf(name).map((args) => args.slice(1));
  assert.deepEqual(documents("createTor"), [['{"state_dir":"/state"}'], ['{"state_dir":"/state","cache_dir":"/cache"}']]);
  assert.deepEqual(documents("createDirect"), [[]]);
  for (const worker of workers) worker.close();
});

test("ReplacingWorker hands the native module its start and deadlines, and fetches through it", async () => {
  const replacing = new ReplacingWorker({ start: { direct: true }, callTimeoutMs: 90_000 });
  const response = replacing.fetch("https://rpc.example/");
  await tick();
  const [workerId, init, ...rest] = fake.callsOf("createReplacing")[0]!;
  assert.deepEqual(JSON.parse(init as string), { start: { direct: true }, call_timeout_ms: 90_000 });
  assert.deepEqual(rest, []);
  assert.equal(fake.callsOf("fetch")[0]![0], workerId);
  fake.pending.get(lastCallId("fetch"))!.resolve(JSON.stringify({ status: 200, headers: [], url: "", body: "" }));
  assert.equal((await response).status, 200);
  assert.equal(fake.callsOf("ready").length, 0);
  await replacing.ready();
  assert.deepEqual(fake.callsOf("ready").map(([id]) => id), [workerId]);
  replacing.close();
  await tick();
  assert.deepEqual(fake.callsOf("close"), [[workerId]]);
});

test("WorkerPool gives each key one group over the native pool", async () => {
  const pool = new WorkerPool({ start: { tor: {} }, maxWorkers: 2, spare: 1 });
  const group = pool.group("a", { idleCloseMs: 1_000, callTimeoutMs: 600_000 });
  assert.equal(pool.group("a"), group);
  await group.ready();
  const [poolId, init] = fake.callsOf("createPool")[0]!;
  assert.deepEqual(JSON.parse(init as string), { start: { tor: {} }, max_workers: 2, spare: 1 });
  const [groupPool, workerId, request] = fake.callsOf("poolGroup")[0]!;
  assert.deepEqual([groupPool, JSON.parse(request as string)], [poolId, { key: "a", idle_close_ms: 1_000, call_timeout_ms: 600_000 }]);
  assert.deepEqual(fake.callsOf("ready").map(([id]) => id), [workerId]);
  group.close();
  const again = pool.group("a");
  assert.notEqual(again, group);
  // The closed group's native worker closes before the key's next group is made.
  const order = fake.calls.filter(([name]) => name === "poolGroup" || name === "close");
  assert.deepEqual(order.map(([name, ...args]) => [name, name === "close" ? args[0] : args[1]]), [
    ["poolGroup", workerId],
    ["close", workerId],
    ["poolGroup", fake.callsOf("poolGroup")[1]![1]],
  ]);
  pool.close();
  assert.deepEqual(fake.callsOf("closePool"), [[poolId]]);
});

test("native refusals throw this package's RpcError from the constructor or group()", () => {
  const thrown = (make: () => unknown) => {
    try {
      make();
    } catch (error) {
      return error;
    }
    throw new Error("nothing thrown");
  };
  const pool = new WorkerPool({ start: { tor: {} }, maxWorkers: 1 });
  mock.method(native, "poolGroup", () => JSON.stringify({ code: "closed", message: "no such pool" }), { times: 1 });
  const closed = thrown(() => pool.group("a"));
  assert.ok(closed instanceof RpcError);
  fails(closed, { code: "closed" });

  mock.method(native, "createPool", () => JSON.stringify({ code: "unsupported", message: "max_workers must be at least 1" }), { times: 1 });
  fails(thrown(() => new WorkerPool({ start: { tor: {} }, maxWorkers: 0 })), { code: "unsupported" });

  mock.method(native, "createTor", () => JSON.stringify({ code: "permission-denied", message: "state dir" }), { times: 1 });
  const worker = thrown(() => AnonRpcWorker.tor({ stateDir: "/" }));
  assert.ok(worker instanceof RpcError);
  fails(worker, { code: "permission-denied" });
});

test("closing a pool releases every group's native handle, and each ready is its own call", async () => {
  const pool = new WorkerPool({ start: { tor: {} }, maxWorkers: 2 });
  const a = pool.group("a");
  const b = pool.group("b");
  await Promise.all([a.ready(), a.ready()]);
  const callIds = fake.callsOf("ready").map(([, callId]) => callId);
  assert.equal(new Set(callIds).size, 2);
  pool.close();
  const groups = fake.callsOf("poolGroup").map(([, workerId]) => workerId);
  assert.deepEqual(fake.callsOf("close").map(([id]) => id), groups);
  assert.notEqual(pool.group("a"), a);
  void b;
});
