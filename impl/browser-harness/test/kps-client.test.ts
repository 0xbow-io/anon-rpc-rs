// The harness's copy of @kpstreams/webrtc-client's dial (src/host/kps-client)
// against a fake RTCPeerConnection: an abort that lands while the offer and
// answer are being set up ends the dial at once and closes the peer
// connection, as does a failure at any step.

import { test } from "node:test";
import assert from "node:assert/strict";
import { dial } from "../src/host/kps-client/index.js";

function deferred<T>() {
  let resolve!: (v: T) => void;
  let reject!: (e: unknown) => void;
  const promise = new Promise<T>((res, rej) => {
    resolve = res;
    reject = rej;
  });
  return { promise, resolve, reject };
}

// A syntactically valid KPS address: ip:port:certhash, the certhash a base64url
// multihash (sha2-256, 32 bytes).
const certhash = Buffer.from([0x12, 0x20, ...new Array(32).fill(7)]).toString("base64url");
const ADDR = `192.0.2.1:9:u${certhash}`;

type Step = "createOffer" | "setLocalDescription" | "setRemoteDescription";

/** Installs a fake RTCPeerConnection whose `held` step waits on the returned gate. */
function fakePeerConnection(held: Step, fail = false) {
  const gate = deferred<void>();
  const state = { closed: 0 };
  const wait = async <T>(step: Step, value: T): Promise<T> => {
    if (step === held) {
      await gate.promise;
      if (fail) throw new Error(`${step} failed`);
    }
    return value;
  };
  class FakePc {
    createDataChannel() {
      return { addEventListener() {}, readyState: "connecting", binaryType: "" };
    }
    createOffer() {
      return wait("createOffer", { type: "offer", sdp: "v=0\r\na=ice-ufrag:x\r\na=ice-pwd:y\r\n" });
    }
    setLocalDescription() {
      return wait("setLocalDescription", undefined);
    }
    setRemoteDescription() {
      return wait("setRemoteDescription", undefined);
    }
    addEventListener() {}
    close() {
      state.closed++;
    }
  }
  const saved = (globalThis as { RTCPeerConnection?: unknown }).RTCPeerConnection;
  (globalThis as { RTCPeerConnection?: unknown }).RTCPeerConnection = FakePc;
  return {
    gate,
    state,
    restore: () => ((globalThis as { RTCPeerConnection?: unknown }).RTCPeerConnection = saved),
  };
}

for (const step of ["createOffer", "setLocalDescription", "setRemoteDescription"] as const) {
  test(`an abort during ${step} ends the dial and closes the peer connection`, { timeout: 5_000 }, async () => {
    const pc = fakePeerConnection(step);
    try {
      const ac = new AbortController();
      const dialing = dial(ADDR, { signal: ac.signal });
      await new Promise((r) => setTimeout(r, 10));
      ac.abort();
      // Settled by the abort alone: a step in flight on a closed peer
      // connection need never settle.
      await assert.rejects(dialing, /kps: dial aborted/);
      assert.ok(pc.state.closed >= 1, "the peer connection is closed");
      pc.gate.resolve();
    } finally {
      pc.restore();
    }
  });
}

test("a dial whose setup fails closes its peer connection", async () => {
  const pc = fakePeerConnection("setRemoteDescription", true);
  try {
    const dialing = dial(ADDR, { signal: new AbortController().signal });
    pc.gate.resolve();
    await assert.rejects(dialing, /setRemoteDescription failed/);
    assert.equal(pc.state.closed, 1);
  } finally {
    pc.restore();
  }
});
