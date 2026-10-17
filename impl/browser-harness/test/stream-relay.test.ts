// The stream relay over a real MessageChannel: bytes, end of stream,
// cancellation, errors and backpressure cross as the platform's own streams
// would carry them.

import { test } from "node:test";
import assert from "node:assert/strict";
import { PortRpc } from "../src/protocol.js";
import { streamRelay } from "../src/stream-relay.js";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";

setFlagsFromString("--expose-gc");
const gc = runInNewContext("gc") as () => void;

function pair() {
  const ch = new MessageChannel();
  const a = new PortRpc(ch.port1 as unknown as MessagePort);
  const b = new PortRpc(ch.port2 as unknown as MessagePort);
  return { a: streamRelay(a), b: streamRelay(b), peer: b, close: () => (ch.port1.close(), ch.port2.close()) };
}

async function drain(rs: ReadableStream<Uint8Array>): Promise<string> {
  return new TextDecoder().decode(new Uint8Array(await new Response(rs).arrayBuffer()));
}

test("a relayed readable delivers every chunk in order, then ends", async () => {
  const { a, b, close } = pair();
  try {
    const enc = new TextEncoder();
    const source = new ReadableStream<Uint8Array>({
      start(c) {
        for (const s of ["one ", "two ", "three"]) c.enqueue(enc.encode(s));
        c.close();
      },
    });
    assert.equal(await drain(b.readable(a.sendReadable(source))), "one two three");
  } finally {
    close();
  }
});

test("a chunk that views a larger buffer leaves the holder's buffer intact", async () => {
  const { a, b, close } = pair();
  try {
    const backing = new Uint8Array([1, 2, 3, 4, 5, 6]);
    const source = new ReadableStream<Uint8Array>({
      start(c) {
        c.enqueue(backing.subarray(2, 4));
        c.close();
      },
    });
    const reader = b.readable(a.sendReadable(source)).getReader();
    assert.deepEqual([...(await reader.read()).value!], [3, 4]);
    assert.equal(backing.byteLength, 6, "not detached");
  } finally {
    close();
  }
});

test("cancelling the stand-in cancels the source with the reason's code and message", async () => {
  const { a, b, close } = pair();
  try {
    let cancelled: unknown;
    const source = new ReadableStream<Uint8Array>({ pull() {}, cancel: (r) => void (cancelled = r) });
    await b.readable(a.sendReadable(source)).cancel(Object.assign(new Error("stop"), { code: "cancelled" }));
    assert.deepEqual(cancelled, { code: "cancelled", message: "stop" });
  } finally {
    close();
  }
});

test("a source error reaches the reader with its name and code", async () => {
  const { a, b, close } = pair();
  try {
    const source = new ReadableStream<Uint8Array>({
      pull(c) {
        c.error(Object.assign(new Error("kps: stream closed"), { name: "KpsError", code: "network-error" }));
      },
    });
    await assert.rejects(b.readable(a.sendReadable(source)).getReader().read(), {
      name: "KpsError",
      code: "network-error",
    });
  } finally {
    close();
  }
});

test("the source is pulled only a few chunks ahead of the reader", async () => {
  const { a, b, close } = pair();
  try {
    let pulls = 0;
    const source = new ReadableStream<Uint8Array>(
      { pull: (c) => c.enqueue(new Uint8Array([pulls++])) },
      { highWaterMark: 0 },
    );
    const settle = () => new Promise((r) => setTimeout(r, 20));
    const reader = b.readable(a.sendReadable(source)).getReader();
    await settle();
    assert.equal(pulls, 0, "nothing is read before the reader asks");
    for (let i = 0; i < 3; i++) assert.deepEqual([...(await reader.read()).value!], [i]);
    await settle();
    const ahead = pulls;
    assert.ok(ahead > 3 && ahead <= 3 + 16, `pulled ${ahead} times for 3 reads`);
    await settle();
    assert.equal(pulls, ahead, "the reads ahead stop until the reader asks again");
  } finally {
    close();
  }
});

test("large chunks are read ahead by about a mebibyte", async () => {
  const { a, b, close } = pair();
  try {
    let pulls = 0;
    const source = new ReadableStream<Uint8Array>(
      { pull: (c) => void (pulls++, c.enqueue(new Uint8Array(512 * 1024))) },
      { highWaterMark: 0 },
    );
    const reader = b.readable(a.sendReadable(source)).getReader();
    await reader.read();
    await reader.read();
    await new Promise((r) => setTimeout(r, 20));
    assert.ok(pulls <= 2 + 3, `pulled ${pulls} chunks of 512 KiB for 2 reads`);
  } finally {
    close();
  }
});

test("chunks read ahead of a source error arrive first, in order", async () => {
  const { a, b, close } = pair();
  try {
    let n = 0;
    const source = new ReadableStream<Uint8Array>(
      {
        pull(c) {
          if (n === 2) c.error(Object.assign(new Error("gone"), { code: "reset" }));
          else c.enqueue(new Uint8Array([n++]));
        },
      },
      { highWaterMark: 0 },
    );
    const reader = b.readable(a.sendReadable(source)).getReader();
    assert.deepEqual([...(await reader.read()).value!], [0]);
    assert.deepEqual([...(await reader.read()).value!], [1]);
    await assert.rejects(reader.read(), { code: "reset", message: "gone" });
  } finally {
    close();
  }
});

test("cancelling the stand-in with reads in flight cancels the source", async () => {
  const { a, b, close } = pair();
  try {
    let cancelled: unknown;
    let release!: () => void;
    const source = new ReadableStream<Uint8Array>(
      {
        pull: (c) =>
          new Promise<void>((r) => {
            c.enqueue(new Uint8Array([1]));
            release = r;
          }),
        cancel: (r) => void (cancelled = r),
      },
      { highWaterMark: 0 },
    );
    const reader = b.readable(a.sendReadable(source)).getReader();
    await reader.read();
    await reader.cancel({ code: "cancelled", message: "enough" });
    release();
    assert.deepEqual(cancelled, { code: "cancelled", message: "enough" });
  } finally {
    close();
  }
});

test("a relayed writable applies writes in order, waits for each, and closes", async () => {
  const { a, b, close } = pair();
  try {
    const got: number[][] = [];
    let release!: () => void;
    let closed = false;
    const sink = new WritableStream<Uint8Array>(
      {
        write: (chunk) => {
          got.push([...chunk]);
          if (got.length === 1) return new Promise<void>((r) => (release = r));
        },
        close: () => void (closed = true),
      },
      { highWaterMark: 1 },
    );
    const writer = b.writable(a.sendWritable(sink)).getWriter();
    const first = writer.write(new Uint8Array([1]));
    let firstDone = false;
    void first.then(() => (firstDone = true));
    await new Promise((r) => setTimeout(r, 20));
    assert.equal(firstDone, false, "a write waits for the holder to accept it");
    release();
    await first;
    await writer.write(new Uint8Array([2, 3]));
    await writer.close();
    assert.deepEqual(got, [[1], [2, 3]]);
    assert.equal(closed, true);
  } finally {
    close();
  }
});

test("aborting the stand-in aborts the sink with the reason's code", async () => {
  const { a, b, close } = pair();
  try {
    let aborted: unknown;
    const sink = new WritableStream<Uint8Array>({ abort: (r) => void (aborted = r) });
    await b.writable(a.sendWritable(sink)).abort({ code: "reset", message: "gave up" });
    assert.deepEqual(aborted, { code: "reset", message: "gave up" });
  } finally {
    close();
  }
});

test("the holder forgets a stream once the other side's stand-in is collected", async () => {
  const { a, b, peer, close } = pair();
  try {
    let cancelled = 0;
    let aborted = false;
    const endless = () =>
      new ReadableStream<Uint8Array>({ pull: (c) => c.enqueue(new Uint8Array([1])), cancel: () => void cancelled++ });
    const read = a.sendReadable(endless());
    const write = a.sendWritable(new WritableStream<Uint8Array>({ abort: () => void (aborted = true) }));
    const keptRef = a.sendReadable(endless());
    const kept = b.readable(keptRef);
    b.readable(read);
    b.writable(write);
    const chunk = () => new Uint8Array([1]);
    for (let i = 0; i < 50; i++) {
      gc();
      await new Promise((r) => setTimeout(r, 10));
      if (await peer.call("relay.write", { id: write.relay, chunk: chunk() }).then(() => false, () => true)) break;
    }
    await assert.rejects(peer.call("relay.read", { id: read.relay }), /unknown stream/);
    await assert.rejects(peer.call("relay.write", { id: write.relay, chunk: chunk() }), /unknown stream/);
    assert.equal(cancelled, 1, "the abandoned source is cancelled");
    assert.equal(aborted, true, "the abandoned sink is aborted");
    // A stand-in still in use keeps its stream.
    await peer.call("relay.read", { id: keptRef.relay });
    assert.equal(kept.locked, false);
  } finally {
    close();
  }
});
