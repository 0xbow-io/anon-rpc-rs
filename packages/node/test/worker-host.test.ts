// The embedded worker host against local servers: the streaming guest
// forwards each call with its own `fetch`.

import assert from "node:assert/strict";
import { test } from "node:test";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";

import { AnonRpcWorker, ErrorCode, RpcError, type RpcProvider } from "@0xbow/anon-rpc-rs-node";
import { createPublicClient, http } from "viem";

import { abiStrings, bundleWorker, fixture, localServer, temporaryDir, within, workerHash } from "./support.ts";

const streaming = fixture("streaming-worker.js");
const passthrough = fixture("passthrough-worker.js");
const passthroughHash = workerHash("passthrough-worker.js");
const address = "0x4fd77be300f31c5fe6ab266d35d27750a3478d27";

const isCode = (code: string) => (error: unknown) => error instanceof RpcError && error.code === code;

test("a body streams before the server ends it", async () => {
  let rest!: () => void;
  const released = new Promise<void>((resolve) => (rest = resolve));
  const server = await localServer(async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
    await released;
    connection.write("4\r\nrest\r\n0\r\n\r\n");
  });
  const worker = bundleWorker(streaming);
  try {
    const response = await worker.fetch(server.url());
    const reader = response.body!.getReader();
    const first = await within(reader.read());
    assert.equal(Buffer.from(first.value!).toString(), "first");
    rest();
    let tail = "";
    for (let chunk = await reader.read(); !chunk.done; chunk = await reader.read()) {
      tail += Buffer.from(chunk.value).toString();
    }
    assert.equal(tail, "rest");
  } finally {
    worker.close();
    server.close();
  }
});

/** Checks that an upload `send` makes reaches the server before its producer finishes. */
async function streamsAnUpload(
  send: (worker: AnonRpcWorker, url: string, body: ReadableStream<Uint8Array>) => Promise<Response>,
) {
  let arrived!: () => void;
  const hello = new Promise<void>((resolve) => (arrived = resolve));
  const server = await localServer(async (connection) => {
    await connection.readHead();
    if (await connection.received("hello")) arrived();
    if (await connection.received("0\r\n\r\n")) {
      connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok");
    }
  });
  const worker = bundleWorker(streaming);
  try {
    let producer!: ReadableStreamDefaultController<Uint8Array>;
    const body = new ReadableStream<Uint8Array>({ start: (controller) => void (producer = controller) });
    producer.enqueue(Buffer.from("hello"));
    const response = send(worker, server.url(), body);
    // The server has the first bytes while the producer is still open.
    await within(hello);
    producer.close();
    const result = await response;
    assert.equal(result.status, 200);
    assert.equal(await result.text(), "ok");
  } finally {
    worker.close();
    server.close();
  }
}

test("a streamed upload reaches the server before its producer finishes", () =>
  streamsAnUpload((worker, url, body) => worker.fetch(url, { method: "POST", body })));

test("a Request's body streams to the server before its producer finishes", () =>
  streamsAnUpload((worker, url, body) =>
    worker.fetch(new Request(url, { method: "POST", body, duplex: "half" } as RequestInit)),
  ));

test("an upload's producer learns why its fetch failed", async () => {
  const server = await localServer(async (connection) => {
    await connection.readHead();
    connection.socket.destroy();
  });
  const worker = bundleWorker(streaming);
  try {
    let producer!: ReadableStreamDefaultController<Uint8Array>;
    let cancelled!: (reason: unknown) => void;
    const reason = new Promise<unknown>((resolve) => (cancelled = resolve));
    const body = new ReadableStream<Uint8Array>({
      start: (controller) => void (producer = controller),
      cancel: cancelled,
    });
    producer.enqueue(Buffer.from("hello"));
    const failure = await worker.fetch(server.url(), { method: "POST", body }).then(
      () => assert.fail("the fetch succeeded"),
      (error: unknown) => error,
    );
    assert.ok(failure instanceof RpcError && failure.code !== ErrorCode.cancelled);
    producer.enqueue(Buffer.from("more"));
    const cause = await within(reason);
    assert.ok(cause instanceof RpcError);
    assert.equal(cause.code, failure.code);
  } finally {
    worker.close();
    server.close();
  }
});

test("a body outlives the last reference to its worker", async () => {
  setFlagsFromString("--expose-gc");
  const gc = runInNewContext("gc") as () => void;
  let rest!: () => void;
  const released = new Promise<void>((resolve) => (rest = resolve));
  const server = await localServer(async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
    await released;
    connection.write("4\r\nrest\r\n0\r\n\r\n");
  });
  try {
    const response = await bundleWorker(streaming).fetch(server.url());
    const reader = response.body!.getReader();
    assert.equal(Buffer.from((await within(reader.read())).value!).toString(), "first");
    // Collect the unreferenced worker and let its finalizer run.
    for (let i = 0; i < 3; i++) {
      gc();
      await new Promise((resolve) => setImmediate(resolve));
    }
    rest();
    let tail = "";
    for (let chunk = await reader.read(); !chunk.done; chunk = await reader.read()) {
      tail += Buffer.from(chunk.value).toString();
    }
    assert.equal(tail, "rest");
  } finally {
    server.close();
  }
});

test("cancelling a body ends the transfer at the server", async () => {
  let closed!: Promise<void>;
  const server = await localServer(async (connection) => {
    closed = connection.closed;
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
  });
  const worker = bundleWorker(streaming);
  try {
    const response = await worker.fetch(server.url());
    const reader = response.body!.getReader();
    await reader.read();
    await reader.cancel();
    await within(closed, 10_000, "the server's connection stayed open");
  } finally {
    worker.close();
    server.close();
  }
});

test("an AbortSignal aborts a fetch and its body", async () => {
  const connections: Promise<void>[] = [];
  const server = await localServer(async (connection) => {
    connections.push(connection.closed);
    const head = await connection.readHead();
    if (head.startsWith("GET /body")) {
      connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
    }
  });
  const worker = bundleWorker(streaming);
  try {
    // Before the headers arrive.
    const early = new AbortController();
    const pending = worker.fetch(server.url("/head"), { signal: early.signal });
    setTimeout(() => early.abort(), 100);
    await assert.rejects(pending, { name: "AbortError" });
    await within(connections[0]!, 10_000, "the aborted request's connection stayed open");

    // While the body streams.
    const late = new AbortController();
    const response = await worker.fetch(server.url("/body"), { signal: late.signal });
    const reader = response.body!.getReader();
    await reader.read();
    const read = reader.read();
    late.abort();
    await assert.rejects(read, { name: "AbortError" });
    await within(connections[1]!, 10_000, "the aborted body's connection stayed open");
  } finally {
    worker.close();
    server.close();
  }
});

test("close cancels a transfer", async () => {
  let closed!: Promise<void>;
  const server = await localServer(async (connection) => {
    closed = connection.closed;
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
  });
  const worker = bundleWorker(streaming);
  try {
    const response = await worker.fetch(server.url());
    const reader = response.body!.getReader();
    await reader.read();
    worker.close();
    await assert.rejects(reader.read(), isCode(ErrorCode.closed));
    await within(closed, 10_000, "the server's connection stayed open");
  } finally {
    server.close();
  }
});

test("a response reports its final URL after a redirect", async () => {
  const server = await localServer(async (connection) => {
    const head = await connection.readHead();
    connection.write(
      head.startsWith("GET /start")
        ? "HTTP/1.1 302 Found\r\nlocation: /final\r\ncontent-length: 0\r\n\r\n"
        : "HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\ndone",
    );
  });
  const worker = bundleWorker(streaming);
  try {
    const response = await worker.fetch(server.url("/start"));
    assert.equal(await response.text(), "done");
    assert.equal(response.url, server.url("/final"));
  } finally {
    worker.close();
    server.close();
  }
});

test("fetch works as a free function", async () => {
  const server = await localServer(async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok");
  });
  const worker = bundleWorker(streaming);
  try {
    const { fetch } = worker;
    assert.equal(await (await fetch(server.url())).text(), "ok");
  } finally {
    worker.close();
    server.close();
  }
});

test("viem's http transport reads eth_blockNumber through the worker", async () => {
  const server = await localServer(async (connection) => {
    await connection.readHead();
    await connection.received("}");
    const body = '{"jsonrpc":"2.0","id":0,"result":"0x18e30a2"}';
    connection.write(`HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: ${body.length}\r\n\r\n${body}`);
  });
  const worker = bundleWorker(passthrough);
  try {
    const client = createPublicClient({ transport: http(server.url(), { fetchFn: worker.fetch }) });
    assert.equal(await client.getBlockNumber(), 0x18e30a2n);
  } finally {
    worker.close();
    server.close();
  }
});

test("a worker receives its typed config", async () => {
  const echo = `(async () => {
    anonRpcWorker.signalReady();
    const call = await anonRpcWorker.acceptCall();
    const c = anonRpcWorker.config;
    const out = {
      bytes: [...c.bytes], list: c.list, map: c.map,
      exact: [Object.hasOwn(c, "u") && c.u === undefined, Number.isNaN(c.nan), c.inf, Object.is(c.zero, -0), c.buffer instanceof ArrayBuffer],
    };
    call.respond({ status: 200, headers: [], body: new TextEncoder().encode(JSON.stringify(out)) });
  })();`;
  const worker = bundleWorker(echo, {
    bytes: new Uint8Array([1, 2, 255]),
    list: [1.5, "two", null, true],
    map: { $bytes: "x" },
    u: undefined,
    nan: NaN,
    inf: -Infinity,
    zero: -0,
    buffer: new Uint8Array([9]).buffer,
  });
  try {
    const response = await worker.fetch("http://x.invalid/");
    assert.deepEqual(await response.json(), {
      bytes: [1, 2, 255],
      list: [1.5, "two", null, true],
      map: { $bytes: "x" },
      exact: [true, true, null, true, true],
    });
  } finally {
    worker.close();
  }
  // §7.1: a config that is not a §9.4 plain value throws a TypeError.
  assert.throws(() => bundleWorker(echo, { at: new Date() } as never), TypeError);
});

test("forwarded entries reach the worker, and one that is not plain rejects the fetch (§9.1)", async () => {
  const echo = `(async () => {
    anonRpcWorker.signalReady();
    const call = await anonRpcWorker.acceptCall();
    const init = call.requestInit;
    const named = ["method", "headers", "redirect", "signal", "body"];
    const own = Object.fromEntries(Object.entries(init).filter(([k]) => !named.includes(k))
      .map(([k, v]) => [k, v instanceof Uint8Array ? [...v] : v]));
    call.respond({ status: 200, headers: [], body: new TextEncoder().encode(JSON.stringify(own)) });
  })();`;
  const worker = bundleWorker(echo);
  try {
    await assert.rejects(worker.fetch("http://x.invalid/", { fn: () => 1 } as RequestInit), TypeError);
    const init = {
      mode: "cors",
      anonOptions: { isolationKey: "account-1" },
      bytes: Buffer.from([1, 2]),
      nested: { a: [null, true, 3] },
    } as RequestInit;
    const response = await worker.fetch("http://x.invalid/", init);
    assert.deepEqual(await response.json(), {
      mode: "cors",
      anonOptions: { isolationKey: "account-1" },
      bytes: [1, 2],
      nested: { a: [null, true, 3] },
    });
  } finally {
    worker.close();
  }
});

test("a guest-defined failure code reaches RpcError.code unchanged", async () => {
  const worker = bundleWorker(`(async () => {
    anonRpcWorker.signalReady();
    const call = await anonRpcWorker.acceptCall();
    call.respond(Promise.reject(Object.assign(new Error("chain 7"), { code: "unsupported-chain" })));
  })();`);
  try {
    await assert.rejects(worker.fetch("http://x.invalid/"), (error: unknown) => {
      assert.ok(error instanceof RpcError);
      assert.equal(error.code, "unsupported-chain");
      assert.equal(error.name, "RpcError");
      return true;
    });
  } finally {
    worker.close();
  }
});

test("a guest failure's details become own properties of the RpcError", async () => {
  const worker = bundleWorker(`(async () => {
    anonRpcWorker.signalReady();
    const call = await anonRpcWorker.acceptCall();
    call.respond(Promise.reject(
      Object.assign(new Error("x"), { code: "network-error", torKind: "RemoteStreamError" })
    ));
  })();`);
  try {
    await assert.rejects(worker.fetch("http://x.invalid/"), (error: unknown) => {
      assert.ok(error instanceof RpcError);
      assert.equal(error.code, "network-error");
      assert.equal(Object.getOwnPropertyDescriptor(error, "torKind")?.value, "RemoteStreamError");
      return true;
    });
  } finally {
    worker.close();
  }
});

test("a retained log entry is read after close, and an aborted acceptLog consumes nothing", async () => {
  const worker = bundleWorker(`anonRpcWorker.log.info("retained", undefined, NaN, new Uint8Array([7]), { k: [1] });
    anonRpcWorker.signalReady();`);
  await worker.ready;
  const aborted = new AbortController();
  aborted.abort();
  await assert.rejects(worker.acceptLog({ signal: aborted.signal }), { name: "AbortError" });
  worker.close();
  const entry = await worker.acceptLog();
  assert.equal(entry.level, "info");
  assert.deepEqual(entry.args, ["retained", undefined, NaN, new Uint8Array([7]), { k: [1] }]);
  assert.deepEqual((await worker.acceptLog()).args, ["worker closed"]);
  await assert.rejects(worker.acceptLog(), isCode(ErrorCode.closed));
});

test("an aborted pending acceptLog consumes nothing", async () => {
  const worker = bundleWorker(`(async () => {
    anonRpcWorker.signalReady();
    const call = await anonRpcWorker.acceptCall();
    anonRpcWorker.log.warn("after");
    call.respond({ status: 204, headers: [], body: new Uint8Array() });
  })();`);
  try {
    await worker.ready;
    const controller = new AbortController();
    const pending = worker.acceptLog({ signal: controller.signal });
    setTimeout(() => controller.abort(), 50);
    await assert.rejects(pending, { name: "AbortError" });
    assert.equal((await worker.fetch("http://x.invalid/")).status, 204);
    assert.deepEqual(await within(worker.acceptLog()), { level: "warn", args: ["after"] });
  } finally {
    worker.close();
  }
});

/** Serves `workerHash()` and `workerResolvers()` for the passthrough bundle. */
function specifier(resolver: string): RpcProvider {
  return {
    async request({ method, params }) {
      assert.equal(method, "eth_call");
      const [call] = params as [{ to: string; data: string }];
      assert.equal(call.to, address);
      return call.data === "0x3898587d" ? passthroughHash : abiStrings([resolver]);
    },
  };
}

test("a provider answers the address constructor's specifier read", async () => {
  const resolver = await localServer(async (connection) => {
    await connection.readHead();
    connection.write(`HTTP/1.1 200 OK\r\ncontent-length: ${passthrough.length}\r\n\r\n`);
    connection.write(passthrough);
  });
  const target = await localServer(async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok");
  });
  const worker = new AnonRpcWorker({
    address,
    preExisting: { rpcProvider: specifier(resolver.url("/w.js")) },
    storageDir: temporaryDir(),
    allowPrivateNetworks: true,
  });
  try {
    await worker.ready;
    assert.equal(await (await worker.fetch(target.url())).text(), "ok");
  } finally {
    worker.close();
    resolver.close();
    target.close();
  }
});

test("a provider failure fails ready", async () => {
  const worker = new AnonRpcWorker({
    address,
    preExisting: { rpcProvider: { request: async () => Promise.reject(new Error("rate limited")) } },
    storageDir: temporaryDir(),
  });
  await assert.rejects(worker.ready, (error: unknown) => {
    assert.ok(isCode(ErrorCode.networkError)(error));
    assert.match((error as Error).message, /rate limited/);
    return true;
  });
  assert.throws(
    () => new AnonRpcWorker({ address: "0x1234", preExisting: { rpcProvider: specifier("") } }),
    RpcError,
  );
});

test("specifierChainId refuses a provider on another chain before the specifier read", async () => {
  const methods: string[] = [];
  const worker = new AnonRpcWorker({
    address,
    specifierChainId: 11155111,
    preExisting: {
      rpcProvider: {
        async request({ method }) {
          methods.push(method);
          return "0x1";
        },
      },
    },
    storageDir: temporaryDir(),
  });
  await assert.rejects(worker.ready, (error: unknown) => {
    assert.ok(isCode(ErrorCode.protocolError)(error));
    assert.equal(
      (error as Error).message,
      "the bootstrap RPC is on chain 1, but the specifier is published on chain 11155111",
    );
    return true;
  });
  assert.deepEqual(methods, ["eth_chainId"]);
  for (const specifierChainId of [0, -1, 1.5, Number.MAX_SAFE_INTEGER + 1]) {
    assert.throws(
      () => new AnonRpcWorker({ address, specifierChainId, preExisting: { rpcProvider: specifier("") } }),
      isCode(ErrorCode.unsupported),
    );
  }
});

test("close during an outstanding provider request", async () => {
  const worker = new AnonRpcWorker({
    address,
    preExisting: { rpcProvider: { request: () => new Promise(() => {}) } },
    storageDir: temporaryDir(),
  });
  await new Promise((resolve) => setTimeout(resolve, 100));
  worker.close();
  await assert.rejects(worker.ready, isCode(ErrorCode.closed));
});

test("expectedWorkerHash refuses a specifier that pins another bundle before fetching it", async () => {
  const other = `0x${"ab".repeat(32)}`;
  const worker = new AnonRpcWorker({
    address,
    expectedWorkerHash: other,
    preExisting: { rpcProvider: specifier("http://127.0.0.1:9/never-fetched.js") },
    storageDir: temporaryDir(),
  });
  await assert.rejects(worker.ready, (error: unknown) => {
    assert.ok(isCode(ErrorCode.protocolError)(error));
    assert.equal((error as Error).message, `the specifier pins bundle ${passthroughHash}, but this host expects ${other}`);
    return true;
  });
  for (const expectedWorkerHash of ["", "0x1234", other.slice(2), null as unknown as string]) {
    assert.throws(
      () => new AnonRpcWorker({ address, expectedWorkerHash, preExisting: { rpcProvider: specifier("") } }),
      isCode(ErrorCode.unsupported),
    );
  }
});
