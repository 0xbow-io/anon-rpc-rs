// A direct worker against local servers: the add-on's fetch, bodies, aborts
// and logs, without Tor. Each test closes what it opened through `t.after`,
// registered as each opens, so a failing test cannot hold the runner open.

import assert from "node:assert/strict";
import { test, type TestContext } from "node:test";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";

import { AnonRpcWorker, ErrorCode, RpcError } from "@0xbow/anon-rpc-rs-node";
import { createPublicClient, http } from "viem";

import { directWorker, served, within } from "./support.ts";

const isCode = (code: string) => (error: unknown) => error instanceof RpcError && error.code === code;

test("a body streams before the server ends it", async (t) => {
  let rest!: () => void;
  const released = new Promise<void>((resolve) => (rest = resolve));
  const server = await served(t, async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
    await released;
    connection.write("4\r\nrest\r\n0\r\n\r\n");
  });
  const worker = directWorker(t);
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
});

/** Checks that an upload `send` makes reaches the server before its producer finishes. */
function streamsAnUpload(
  send: (worker: AnonRpcWorker, url: string, body: ReadableStream<Uint8Array>) => Promise<Response>,
) {
  return async (t: TestContext) => {
    let arrived!: () => void;
    const hello = new Promise<void>((resolve) => (arrived = resolve));
    const server = await served(t, async (connection) => {
      await connection.readHead();
      if (await connection.received("hello")) arrived();
      if (await connection.received("0\r\n\r\n")) {
        connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok");
      }
    });
    const worker = directWorker(t);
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
  };
}

test(
  "a streamed upload reaches the server before its producer finishes",
  streamsAnUpload((worker, url, body) => worker.fetch(url, { method: "POST", body })),
);

test(
  "a Request's body streams to the server before its producer finishes",
  streamsAnUpload((worker, url, body) =>
    worker.fetch(new Request(url, { method: "POST", body, duplex: "half" } as RequestInit)),
  ),
);

test("an upload's producer learns why its fetch failed", async (t) => {
  const server = await served(t, async (connection) => {
    await connection.readHead();
    connection.socket.destroy();
  });
  const worker = directWorker(t);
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
});

test("a body outlives the last reference to its worker", async (t) => {
  setFlagsFromString("--expose-gc");
  const gc = runInNewContext("gc") as () => void;
  let rest!: () => void;
  const released = new Promise<void>((resolve) => (rest = resolve));
  const server = await served(t, async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
    await released;
    connection.write("4\r\nrest\r\n0\r\n\r\n");
  });
  const response = await AnonRpcWorker.direct().fetch(server.url());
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
});

test("cancelling a body ends the transfer at the server", async (t) => {
  let closed!: Promise<void>;
  const server = await served(t, async (connection) => {
    closed = connection.closed;
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
  });
  const worker = directWorker(t);
  const response = await worker.fetch(server.url());
  const reader = response.body!.getReader();
  await reader.read();
  await reader.cancel();
  // Garbage collection closes it too, but only after several seconds.
  await within(closed, 2_000, "the server's connection stayed open");
});

test("an AbortSignal aborts a fetch and its body", async (t) => {
  const connections: Promise<void>[] = [];
  const server = await served(t, async (connection) => {
    connections.push(connection.closed);
    const head = await connection.readHead();
    if (head.startsWith("GET /body")) {
      connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
    }
  });
  const worker = directWorker(t);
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
});

test("close cancels a transfer", async (t) => {
  let closed!: Promise<void>;
  const server = await served(t, async (connection) => {
    closed = connection.closed;
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n5\r\nfirst\r\n");
  });
  const worker = directWorker(t);
  const response = await worker.fetch(server.url());
  const reader = response.body!.getReader();
  await reader.read();
  worker.close();
  await assert.rejects(reader.read(), isCode(ErrorCode.closed));
  await within(closed, 10_000, "the server's connection stayed open");
});

test("a response reports its final URL after a redirect", async (t) => {
  const server = await served(t, async (connection) => {
    const head = await connection.readHead();
    connection.write(
      head.startsWith("GET /start")
        ? "HTTP/1.1 302 Found\r\nlocation: /final\r\ncontent-length: 0\r\n\r\n"
        : "HTTP/1.1 200 OK\r\ncontent-length: 4\r\n\r\ndone",
    );
  });
  const worker = directWorker(t);
  const response = await worker.fetch(server.url("/start"));
  assert.equal(await response.text(), "done");
  assert.equal(response.url, server.url("/final"));
});

test("fetch works as a free function", async (t) => {
  const server = await served(t, async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok");
  });
  const { fetch } = directWorker(t);
  assert.equal(await (await fetch(server.url())).text(), "ok");
});

test("viem's http transport reads eth_blockNumber through the worker", async (t) => {
  const server = await served(t, async (connection) => {
    await connection.readHead();
    await connection.received("}");
    const body = '{"jsonrpc":"2.0","id":0,"result":"0x18e30a2"}';
    connection.write(`HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: ${body.length}\r\n\r\n${body}`);
  });
  const worker = directWorker(t);
  const client = createPublicClient({ transport: http(server.url(), { fetchFn: worker.fetch }) });
  assert.equal(await client.getBlockNumber(), 0x18e30a2n);
});

test("a forwarded entry that is not plain rejects the fetch, and a plain one crosses (§9.1)", async (t) => {
  const server = await served(t, async (connection) => {
    await connection.readHead();
    connection.write("HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nok");
  });
  const worker = directWorker(t);
  await assert.rejects(worker.fetch(server.url(), { fn: () => 1 } as RequestInit), TypeError);
  // The crate reads `anonOptions.isolationKey` from the entries that crossed.
  await assert.rejects(
    worker.fetch(server.url(), { anonOptions: { isolationKey: 7 } } as RequestInit),
    isCode(ErrorCode.unsupported),
  );
  const init = { anonOptions: { isolationKey: "account-1" }, bytes: Buffer.from([1, 2]) } as RequestInit;
  assert.equal(await (await worker.fetch(server.url(), init)).text(), "ok");
});

test("a retained log entry is read after close, and an aborted acceptLog consumes nothing", async () => {
  const worker = AnonRpcWorker.direct();
  await worker.ready;
  const aborted = new AbortController();
  aborted.abort();
  await assert.rejects(worker.acceptLog({ signal: aborted.signal }), { name: "AbortError" });
  worker.close();
  assert.deepEqual(await worker.acceptLog(), { level: "info", args: ["Tor is ready"] });
  assert.deepEqual(await worker.acceptLog(), { level: "info", args: ["worker closed"] });
  await assert.rejects(worker.acceptLog(), isCode(ErrorCode.closed));
});

test("an aborted pending acceptLog consumes nothing", async (t) => {
  const worker = directWorker(t);
  await worker.ready;
  assert.deepEqual(await worker.acceptLog(), { level: "info", args: ["Tor is ready"] });
  const controller = new AbortController();
  const pending = worker.acceptLog({ signal: controller.signal });
  setTimeout(() => controller.abort(), 50);
  await assert.rejects(pending, { name: "AbortError" });
  worker.close();
  assert.deepEqual(await within(worker.acceptLog()), { level: "info", args: ["worker closed"] });
});
