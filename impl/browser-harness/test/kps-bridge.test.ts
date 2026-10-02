// The host side of the KPS bridge over a real MessageChannel, with a scripted
// KPS client in place of WebRTC.

import { test } from "node:test";
import assert from "node:assert/strict";
import type { Stream, StreamCloseInfo } from "@kpstreams/webrtc-client";
import { PortRpc } from "../src/protocol.js";
import { registerKpsBridge, type KpsClient } from "../src/host/kps-bridge-host.js";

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
