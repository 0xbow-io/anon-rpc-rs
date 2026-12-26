// The JavaScript facade over a mockNative native module.

type Pending = { resolve: (value: string) => void; reject: (error: unknown) => void };

const mockNative = {
  calls: [] as [string, ...unknown[]][],
  pending: new Map<number, Pending>(),
  /** Record a call; a synchronous create's `null` is its success. */
  record(name: string, ...args: unknown[]): null {
    mockNative.calls.push([name, ...args]);
    return null;
  },
  callsOf(name: string) {
    return mockNative.calls.filter(([called]) => called === name).map(([, ...args]) => args);
  },
  /** A promise the test settles through `pending`, keyed by call id. */
  hold(callId: number): Promise<string> {
    return new Promise((resolve, reject) => mockNative.pending.set(callId, { resolve, reject }));
  },
};

jest.mock("../src/NativeAnonRpc", () => ({
  __esModule: true,
  default: {
    createTor: (...args: unknown[]) => mockNative.record("createTor", ...args),
    createDirect: (...args: unknown[]) => mockNative.record("createDirect", ...args),
    createReplacing: (...args: unknown[]) => mockNative.record("createReplacing", ...args),
    createPool: (...args: unknown[]) => mockNative.record("createPool", ...args),
    poolGroup: (...args: unknown[]) => mockNative.record("poolGroup", ...args),
    closePool: (...args: unknown[]) => mockNative.record("closePool", ...args),
    ready: async (...args: unknown[]) => mockNative.record("ready", ...args),
    fetch: (workerId: number, callId: number, request: string) => {
      mockNative.record("fetch", workerId, callId, request);
      return mockNative.hold(callId);
    },
    acceptLog: (workerId: number, callId: number) => {
      mockNative.record("acceptLog", workerId, callId);
      return mockNative.hold(callId);
    },
    cancel: (callId: number) => {
      mockNative.record("cancel", callId);
      mockNative.pending.get(callId)?.reject(Object.assign(new Error("operation cancelled"), { code: "cancelled" }));
    },
    close: (...args: unknown[]) => mockNative.record("close", ...args),
  },
}));

import { AnonRpcWorker, ReplacingWorker, RpcError, WorkerPool } from "@0xbow/anon-rpc-rs-react-native";
import native from "../src/NativeAnonRpc";

const tick = () => new Promise((resolve) => setTimeout(resolve, 0));

/** The call id of the latest native call named `name`. */
function lastCallId(name: string): number {
  return mockNative.callsOf(name).at(-1)![1] as number;
}

beforeEach(() => {
  mockNative.calls = [];
  mockNative.pending.clear();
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
  const [workerId, callId, request] = mockNative.callsOf("fetch")[0]!;
  expect(JSON.parse(request as string)).toEqual({
    head: {
      method: "POST",
      url: "https://rpc.example/",
      headers: [["content-type", "application/json"]],
    },
    text: "hi",
    text_response: true,
  });
  expect(mockNative.callsOf("createDirect")[0]).toEqual([workerId]);
  mockNative.pending.get(callId as number)!.resolve(
    JSON.stringify({ status: 200, headers: [["x-a", "1"]], url: "https://rpc.example/final", body: "b2s=" }),
  );
  const result = await response;
  expect(result.status).toBe(200);
  expect(result.headers.get("x-a")).toBe("1");
  expect(result.url).toBe("https://rpc.example/final");
  expect(await result.text()).toBe("ok");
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
  await expect(worker.fetch("https://rpc.example/", { fn: () => 1 } as RequestInit)).rejects.toBeInstanceOf(TypeError);
  await tick();
  const heads = mockNative.callsOf("fetch").map(([, , request]) => JSON.parse(request as string).head);
  expect(heads).toHaveLength(2);
  expect(heads[0].fields).toEqual({
    map: [
      ["mode", "cors"],
      ["anonOptions", { map: [["isolationKey", "account-1"]] }],
      ["bytes", { bytes: "AQ==" }],
      ["missing", { undefined: true }],
      ["zero", { number: "-0" }],
    ],
  });
  expect(heads[1].fields).toBeUndefined();
});

test("string and byte bodies cross without reading the Request", async () => {
  // React Native's Request reads its body through a native Blob.
  const read = jest.spyOn(Request.prototype, "arrayBuffer");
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
  const bodies = mockNative.callsOf("fetch").map(([, , request]) => {
    const { body, text } = JSON.parse(request as string);
    return text === undefined ? body : { text };
  });
  expect(bodies).toEqual([undefined, { text: "hi" }, "aGk=", "AGhp", "aGk="]);
  expect(read).toHaveBeenCalledTimes(1);
  read.mockRestore();
});

test("an AbortSignal cancels the native operation", async () => {
  const worker = AnonRpcWorker.tor();
  const controller = new AbortController();
  const response = worker.fetch("https://rpc.example/", { signal: controller.signal });
  await tick();
  controller.abort();
  await expect(response).rejects.toMatchObject({ name: "AbortError" });
  expect(mockNative.callsOf("cancel")).toEqual([[lastCallId("fetch")]]);

  // An already aborted signal starts nothing.
  await expect(worker.fetch("https://rpc.example/", { signal: controller.signal })).rejects.toMatchObject({
    name: "AbortError",
  });
  expect(mockNative.callsOf("fetch")).toHaveLength(1);

  // Nor does a signal that aborts while the body is read.
  const reading = new AbortController();
  const posted = worker.fetch(new Request("https://rpc.example/", { method: "POST", body: "hi" }), {
    signal: reading.signal,
  });
  reading.abort();
  await expect(posted).rejects.toMatchObject({ name: "AbortError" });
  expect(mockNative.callsOf("fetch")).toHaveLength(1);

  // A caller's reason, even null, is the rejection.
  const nulled = new AbortController();
  nulled.abort(null);
  await expect(worker.fetch("https://rpc.example/", { signal: nulled.signal })).rejects.toBeNull();
});

test("a worker-defined failure code reaches RpcError.code unchanged", async () => {
  const worker = AnonRpcWorker.tor();
  const response = worker.fetch("https://rpc.example/");
  await tick();
  mockNative.pending
    .get(lastCallId("fetch"))!
    .reject(Object.assign(new Error("chain 7"), { code: "unsupported-chain" }));
  const error = await response.catch((e: unknown) => e);
  expect(error).toBeInstanceOf(RpcError);
  expect(error).toMatchObject({ name: "RpcError", code: "unsupported-chain", message: "chain 7" });
});

test("a rejection's details become own properties of the RpcError", async () => {
  const worker = AnonRpcWorker.tor();
  const reject = async (userInfo: unknown) => {
    const response = worker.fetch("https://rpc.example/");
    await tick();
    mockNative.pending
      .get(lastCallId("fetch"))!
      .reject(Object.assign(new Error("x"), { code: "network-error", userInfo }));
    return response.catch((e: unknown) => e);
  };

  const details = { map: [["torKind", "RemoteStreamError"], ["code", "shadowed"], ["n", { number: "NaN" }]] };
  const error = await reject({ details: JSON.stringify(details) });
  expect(error).toBeInstanceOf(RpcError);
  expect(error).toMatchObject({ name: "RpcError", code: "network-error", message: "x", torKind: "RemoteStreamError" });
  expect(Object.getOwnPropertyDescriptor(error, "torKind")).toMatchObject({ enumerable: true });
  expect((error as { n?: unknown }).n).toBeNaN();

  for (const userInfo of [null, {}, { details: "{" }, { details: '{"map":7}' }, { details: '"text"' }]) {
    const plain = await reject(userInfo);
    expect(plain).toBeInstanceOf(RpcError);
    expect(plain).toMatchObject({ name: "RpcError", code: "network-error", message: "x" });
    expect(plain).not.toHaveProperty("torKind");
  }
});

test("acceptLog decodes tagged arguments and an abort cancels it", async () => {
  const worker = AnonRpcWorker.tor();
  const entry = worker.acceptLog();
  await tick();
  mockNative.pending.get(lastCallId("acceptLog"))!.resolve(
    JSON.stringify({
      level: "info",
      args: ["a", 1, { undefined: true }, { number: "NaN" }, { bytes: "Bw==" }, { object: [["k", [true]]] }],
    }),
  );
  expect(await entry).toEqual({ level: "info", args: ["a", 1, undefined, NaN, new Uint8Array([7]), { k: [true] }] });

  const controller = new AbortController();
  const aborted = worker.acceptLog({ signal: controller.signal });
  await tick();
  controller.abort();
  await expect(aborted).rejects.toMatchObject({ name: "AbortError" });
  expect(mockNative.callsOf("cancel")).toEqual([[lastCallId("acceptLog")]]);

  // An already aborted signal takes nothing.
  await expect(worker.acceptLog({ signal: controller.signal })).rejects.toMatchObject({ name: "AbortError" });
  expect(mockNative.callsOf("acceptLog")).toHaveLength(2);
});

test("each plain create passes its wire document to the native module", async () => {
  const workers = [
    AnonRpcWorker.tor({ stateDir: "/state" }),
    AnonRpcWorker.tor({ stateDir: "/state", cacheDir: "/cache" }),
    AnonRpcWorker.direct(),
  ];
  await Promise.all(workers.map((worker) => worker.ready));
  const documents = (name: string) => mockNative.callsOf(name).map((args) => args.slice(1));
  expect(documents("createTor")).toEqual([['{"state_dir":"/state"}'], ['{"state_dir":"/state","cache_dir":"/cache"}']]);
  expect(documents("createDirect")).toEqual([[]]);
  for (const worker of workers) worker.close();
});

test("ReplacingWorker hands the native module its start and deadlines, and fetches through it", async () => {
  const replacing = new ReplacingWorker({ start: { direct: true }, callTimeoutMs: 90_000 });
  const response = replacing.fetch("https://rpc.example/");
  await tick();
  const [workerId, init, ...rest] = mockNative.callsOf("createReplacing")[0]!;
  expect(JSON.parse(init as string)).toEqual({ start: { direct: true }, call_timeout_ms: 90_000 });
  expect(rest).toEqual([]);
  expect(mockNative.callsOf("fetch")[0]![0]).toBe(workerId);
  mockNative.pending.get(lastCallId("fetch"))!.resolve(JSON.stringify({ status: 200, headers: [], url: "", body: "" }));
  expect((await response).status).toBe(200);
  expect(mockNative.callsOf("ready")).toHaveLength(0);
  await replacing.ready();
  expect(mockNative.callsOf("ready").map(([id]) => id)).toEqual([workerId]);
  replacing.close();
  await tick();
  expect(mockNative.callsOf("close")).toEqual([[workerId]]);
});

test("WorkerPool gives each key one group over the native pool", async () => {
  const pool = new WorkerPool({ start: { tor: {} }, maxWorkers: 2, spare: 1 });
  const group = pool.group("a", { idleCloseMs: 1_000 });
  expect(pool.group("a")).toBe(group);
  await group.ready();
  const [poolId, init] = mockNative.callsOf("createPool")[0]!;
  expect(JSON.parse(init as string)).toEqual({ start: { tor: {} }, max_workers: 2, spare: 1 });
  const [groupPool, workerId, request] = mockNative.callsOf("poolGroup")[0]!;
  expect([groupPool, JSON.parse(request as string)]).toEqual([poolId, { key: "a", idle_close_ms: 1_000 }]);
  expect(mockNative.callsOf("ready").map(([id]) => id)).toEqual([workerId]);
  group.close();
  const again = pool.group("a");
  expect(again).not.toBe(group);
  // The closed group's native worker closes before the key's next group is made.
  const order = mockNative.calls.filter(([name]) => name === "poolGroup" || name === "close");
  expect(order.map(([name, ...args]) => [name, name === "close" ? args[0] : args[1]])).toEqual([
    ["poolGroup", workerId],
    ["close", workerId],
    ["poolGroup", mockNative.callsOf("poolGroup")[1]![1]],
  ]);
  pool.close();
  expect(mockNative.callsOf("closePool")).toEqual([[poolId]]);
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
  jest.spyOn(native, "poolGroup").mockReturnValueOnce(JSON.stringify({ code: "closed", message: "no such pool" }));
  const closed = thrown(() => pool.group("a"));
  expect(closed).toBeInstanceOf(RpcError);
  expect(closed).toMatchObject({ code: "closed" });

  jest.spyOn(native, "createPool").mockReturnValueOnce(JSON.stringify({ code: "unsupported", message: "max_workers must be at least 1" }));
  expect(thrown(() => new WorkerPool({ start: { tor: {} }, maxWorkers: 0 }))).toMatchObject({ code: "unsupported" });

  jest.spyOn(native, "createTor").mockReturnValueOnce(JSON.stringify({ code: "permission-denied", message: "state dir" }));
  const worker = thrown(() => AnonRpcWorker.tor({ stateDir: "/" }));
  expect(worker).toBeInstanceOf(RpcError);
  expect(worker).toMatchObject({ code: "permission-denied" });
});

test("closing a pool releases every group's native handle, and each ready is its own call", async () => {
  const pool = new WorkerPool({ start: { tor: {} }, maxWorkers: 2 });
  const a = pool.group("a");
  const b = pool.group("b");
  await Promise.all([a.ready(), a.ready()]);
  const callIds = mockNative.callsOf("ready").map(([, callId]) => callId);
  expect(new Set(callIds).size).toBe(2);
  pool.close();
  const groups = mockNative.callsOf("poolGroup").map(([, workerId]) => workerId);
  expect(mockNative.callsOf("close").map(([id]) => id)).toEqual(groups);
  expect(pool.group("a")).not.toBe(a);
  void b;
});
