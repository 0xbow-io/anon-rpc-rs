// The host side of the KPS bridge over a real MessageChannel, with a scripted
// KPS client in place of WebRTC.

import { test } from "node:test";
import assert from "node:assert/strict";
import type { Stream, StreamCloseInfo } from "@kpstreams/webrtc-client";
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

test("a worker dial without a signal keeps the kps client's default deadline", async () => {
  const ch = new MessageChannel();
  const host = new PortRpc(ch.port1 as unknown as MessagePort);
  const api = makeWorkerApi(new PortRpc(ch.port2 as unknown as MessagePort));
  // Each AbortSignal.timeout the bridge asks for, as a signal the test fires.
  const realTimeout = AbortSignal.timeout;
  const deadlines: { ms: number; fire: () => void }[] = [];
  AbortSignal.timeout = (ms: number) => {
    const ac = new AbortController();
    deadlines.push({ ms, fire: () => ac.abort(new DOMException("signal timed out", "TimeoutError")) });
    return ac.signal;
  };
  const seen: AbortSignal[] = [];
  const hang = (_addr: string, opts?: { signal?: AbortSignal }) => {
    seen.push(opts!.signal!);
    return new Promise<never>((_, reject) =>
      opts!.signal!.addEventListener("abort", () => reject(new Error("kps: dial timed out"))),
    );
  };
  const dispose = registerKpsBridge(host, { dial: hang, openStream: hang } as unknown as KpsClient);
  try {
    // No signal from the worker: the bridge restores the 15 s default.
    const dial = api.kps.dial("192.0.2.1:1:uEiB");
    const open = api.kps.openStream("192.0.2.1:1:uEiB");
    await new Promise((r) => setTimeout(r, 10));
    assert.deepEqual(deadlines.map((d) => d.ms), [15_000, 15_000]);
    for (const d of deadlines) d.fire();
    await assert.rejects(dial, /timed out/);
    await assert.rejects(open, /timed out/);

    // A worker signal owns the deadline: none is added, and aborting it aborts the dial.
    deadlines.length = 0;
    const ac = new AbortController();
    const owned = api.kps.dial("192.0.2.1:1:uEiB", { signal: ac.signal });
    await new Promise((r) => setTimeout(r, 10));
    assert.equal(deadlines.length, 0);
    ac.abort();
    await assert.rejects(owned);
    await new Promise((r) => setTimeout(r, 10));
    assert.equal(seen.at(-1)?.aborted, true);
  } finally {
    AbortSignal.timeout = realTimeout;
    dispose();
    ch.port1.close();
    ch.port2.close();
  }
});
