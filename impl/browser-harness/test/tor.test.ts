// AnonRpcWorker.tor: the Tor worker, read through the supplied provider.

import { test } from "node:test";
import assert from "node:assert/strict";
import { AnonRpcWorker } from "../src/host/AnonRpcWorker.js";
import type { RpcProvider } from "../src/spec-types.js";
import type { TorInit } from "../src/host/index.js";

test("AnonRpcWorker.tor checks the chain, then reads the Tor specifier through the supplied provider", async () => {
  const calls: unknown[] = [];
  const rpcProvider: RpcProvider = {
    async request(args) {
      calls.push(args);
      if (args.method === "eth_chainId") return "0x1";
      throw new Error("provider unavailable");
    },
  };
  const worker = AnonRpcWorker.tor({ gateways: ["192.0.2.1:443:uEiB"], rpcProvider });
  await assert.rejects(worker.ready, /provider unavailable/);
  assert.deepEqual(calls, [
    { method: "eth_chainId", params: [] },
    {
      method: "eth_call",
      params: [{ to: "0x46c385EC40C59E97F52F9D9DC192A4d7fb392c7d", data: "0x3898587d" }, "latest"],
    },
  ]);
  worker.close();
});

test("AnonRpcWorker.tor refuses a bootstrap provider on another chain", async () => {
  const calls: string[] = [];
  const rpcProvider: RpcProvider = {
    async request({ method }) {
      calls.push(method);
      return method === "eth_chainId" ? "0xaa36a7" : "0x";
    },
  };
  const worker = AnonRpcWorker.tor({ gateways: ["192.0.2.1:443:uEiB"], rpcProvider });
  await assert.rejects(worker.ready, { name: "SpecifierChainError", expectedChainId: 1, actualChainId: "11155111" });
  assert.deepEqual(calls, ["eth_chainId"], "no specifier read on the wrong chain");
  worker.close();
});

test("AnonRpcWorker.tor runs no bundle but the one the host expects", async () => {
  const pinned = `0x${"ab".repeat(32)}`;
  const expected = `0x${"cd".repeat(32)}`;
  const reads: string[] = [];
  const rpcProvider: RpcProvider = {
    async request({ method, params }) {
      if (method === "eth_chainId") return "0x1";
      const { data } = (params as [{ data: string }])[0];
      reads.push(data);
      return data === "0x3898587d" ? pinned : `0x${"20".padStart(64, "0")}${"0".repeat(64)}`;
    },
  };
  const worker = AnonRpcWorker.tor({ gateways: ["192.0.2.1:443:uEiB"], rpcProvider, expectedWorkerHash: expected });
  await assert.rejects(worker.ready, { name: "WorkerHashMismatchError" });
  worker.close();
});

test("AnonRpcWorker.tor has no default gateway", () => {
  const rpcProvider: RpcProvider = { request: async () => "0x1" };
  assert.throws(() => AnonRpcWorker.tor({ gateways: [], rpcProvider }), /needs config.gateways/);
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
