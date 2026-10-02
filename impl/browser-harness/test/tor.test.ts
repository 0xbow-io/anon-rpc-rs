// AnonRpcWorker.tor: the tor-js worker, read through the supplied provider.

import { test } from "node:test";
import assert from "node:assert/strict";
import { AnonRpcWorker } from "../src/host/AnonRpcWorker.js";
import type { RpcProvider } from "../src/spec-types.js";
import type { TorInit } from "../src/host/index.js";

test("AnonRpcWorker.tor reads the tor-js specifier through the supplied provider", async () => {
  const calls: unknown[] = [];
  const rpcProvider: RpcProvider = {
    async request(args) {
      calls.push(args);
      throw new Error("provider unavailable");
    },
  };
  const worker = AnonRpcWorker.tor({ gateways: ["192.0.2.1:443:uEiB"], rpcProvider });
  await assert.rejects(worker.ready, /provider unavailable/);
  assert.deepEqual(calls, [
    {
      method: "eth_call",
      params: [{ to: "0x700dA3193D35fA54Cd3fBf29B66f2a2A0385659e", data: "0x3898587d" }, "latest"],
    },
  ]);
  worker.close();
});

// Type-level: `gateways` is required; there is no default gateway.
export function torRequiresGateways(rpcProvider: RpcProvider): AnonRpcWorker {
  // @ts-expect-error gateways is required
  return AnonRpcWorker.tor({ rpcProvider });
}

// The options type is part of the package's public entry.
export function torInit(rpcProvider: RpcProvider): TorInit {
  return { gateways: ["192.0.2.1:443:uEiB"], rpcProvider };
}
