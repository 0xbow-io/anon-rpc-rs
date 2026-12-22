// The host side of the KPS bridge over a real MessageChannel, with a scripted
// KPS client in place of WebRTC.

import { test } from "node:test";
import assert from "node:assert/strict";
import type { Stream, StreamCloseInfo } from "../src/host/kps-core/types.js";
import { PortRpc } from "../src/protocol.js";
import { registerKpsBridge, type KpsClient } from "../src/host/kps-bridge-host.js";
import { makeWorkerApi } from "../src/worker/anon-rpc-worker-api.js";

/** A stream that has already settled, as one does once both halves are done. */
function settledStream(): Stream {
  const info = { reason: undefined } as unknown as StreamCloseInfo;
  return {
    readable: new ReadableStream(),
    writable: new WritableStream(),
    closeWrite: async () => {},
    cancelRead: async () => {},
    resetWrite: async () => {},
    close: async () => {},
    closed: Promise.resolve(info),
  } as unknown as Stream;
}

test("lifecycle calls on a stream that settled before they arrived succeed", async () => {
  const ch = new MessageChannel();
  const host = new PortRpc(ch.port1 as unknown as MessagePort);
  const worker = new PortRpc(ch.port2 as unknown as MessagePort);
  const client = { openStream: async () => settledStream() } as unknown as KpsClient;
  const dispose = registerKpsBridge(host, client);
  try {
    const settled = new Promise((resolve) => worker.onEvent("stream.closed", resolve));
    const { streamId } = await worker.call<{ streamId: number }>("kps.openStream", { addr: "kps:test" });
    // The host has pruned the stream by the time it reports it closed.
    await settled;
    for (const method of ["stream.closeWrite", "stream.cancelRead", "stream.resetWrite", "stream.close"]) {
      await worker.call(method, { streamId });
    }
    await assert.rejects(worker.call("stream.close", { streamId: streamId + 1 }), /unknown streamId/);
  } finally {
    dispose();
    ch.port1.close();
    ch.port2.close();
  }
});

test("a worker dial without a signal keeps the kps client's default deadline", async (t) => {
  const ch = new MessageChannel();
  const host = new PortRpc(ch.port1 as unknown as MessagePort);
  const api = makeWorkerApi(new PortRpc(ch.port2 as unknown as MessagePort));
  const seen: AbortSignal[] = [];
  const hang = (_addr: string, opts?: { signal?: AbortSignal }) => {
    seen.push(opts!.signal!);
    return new Promise<never>((_, reject) =>
      opts!.signal!.addEventListener("abort", () => reject(new Error("kps: dial timed out"))),
    );
  };
  const dispose = registerKpsBridge(host, { dial: hang, openStream: hang } as unknown as KpsClient);
  // The port's messages are delivered on the real event loop; only the
  // deadline's timer is faked.
  const crossings = async () => {
    for (let i = 0; i < 20; i++) await new Promise((r) => setImmediate(r));
  };
  t.mock.timers.enable({ apis: ["setTimeout"] });
  try {
    // No signal from the worker: the bridge restores the 15 s default.
    const dial = api.kps.dial("192.0.2.1:1:uEiB");
    const open = api.kps.openStream("192.0.2.1:1:uEiB");
    await crossings();
    assert.equal(seen.length, 2);
    t.mock.timers.tick(14_999);
    assert.ok(seen.every((s) => !s.aborted), "not before 15 s");
    t.mock.timers.tick(1);
    assert.ok(seen.every((s) => s.aborted && (s.reason as DOMException).name === "TimeoutError"));
    await assert.rejects(dial, /timed out/);
    await assert.rejects(open, /timed out/);

    // A worker signal owns the deadline: none is added, and aborting it aborts the dial.
    const ac = new AbortController();
    const owned = api.kps.dial("192.0.2.1:1:uEiB", { signal: ac.signal });
    await crossings();
    t.mock.timers.tick(60_000);
    assert.equal(seen.at(-1)?.aborted, false);
    ac.abort();
    await assert.rejects(owned);
    await crossings();
    assert.equal(seen.at(-1)?.aborted, true);
  } finally {
    dispose();
    ch.port1.close();
    ch.port2.close();
  }
});

test("a stream that settled before its open was answered still reports closed", async () => {
  const ch = new MessageChannel();
  const host = new PortRpc(ch.port1 as unknown as MessagePort);
  const api = makeWorkerApi(new PortRpc(ch.port2 as unknown as MessagePort));
  const dispose = registerKpsBridge(host, { openStream: async () => settledStream() } as unknown as KpsClient);
  try {
    const stream = await api.kps.openStream("192.0.2.1:1:uEiB");
    let timer: ReturnType<typeof setTimeout> | undefined;
    const stuck = new Promise((_, reject) => (timer = setTimeout(() => reject(new Error("closed never settled")), 1000)));
    await Promise.race([stream.closed, stuck]).finally(() => clearTimeout(timer));
  } finally {
    dispose();
    ch.port1.close();
    ch.port2.close();
  }
});

test("a connection the worker gave up on as it was dialled is closed", async () => {
  const ch = new MessageChannel();
  const host = new PortRpc(ch.port1 as unknown as MessagePort);
  const api = makeWorkerApi(new PortRpc(ch.port2 as unknown as MessagePort));
  let closes = 0;
  const conn = {
    remoteAddress: { ip: "192.0.2.1", port: 1 },
    closed: new Promise(() => {}),
    close: async () => void closes++,
  };
  const dispose = registerKpsBridge(host, { dial: async () => conn } as unknown as KpsClient);
  try {
    const ac = new AbortController();
    const dial = api.kps.dial("192.0.2.1:1:uEiB", { signal: ac.signal });
    ac.abort();
    await assert.rejects(dial);
    for (let i = 0; i < 20; i++) await new Promise((r) => setImmediate(r));
    assert.equal(closes, 1);
  } finally {
    dispose();
    ch.port1.close();
    ch.port2.close();
  }
});
