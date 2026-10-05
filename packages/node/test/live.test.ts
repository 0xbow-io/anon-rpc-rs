// Checks against the live Tor network and mainnet. Run with `ANON_RPC_LIVE=1`.

import assert from "node:assert/strict";
import { join } from "node:path";
import { suite, test } from "node:test";

import { AnonRpcWorker, type RpcProvider } from "@0xbow-io/anon-rpc-rs-node";

import { temporaryDir, within } from "./support.ts";

const rpc = "https://ethereum-rpc.publicnode.com";
const check = "https://check.torproject.org/api/ip";

const publicNode: RpcProvider = {
  async request({ method, params }) {
    const response = await fetch(rpc, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
    });
    return ((await response.json()) as { result: unknown }).result;
  },
};

suite("live", { skip: process.env.ANON_RPC_LIVE !== "1" }, () => {
  test("the Tor constructor answers IsTor", async () => {
    const dir = temporaryDir();
    const worker = AnonRpcWorker.tor({ stateDir: join(dir, "state"), cacheDir: join(dir, "cache") });
    try {
      await within(worker.ready, 300_000, "Tor did not bootstrap within five minutes");
      const response = await worker.fetch(check);
      assert.equal(response.status, 200);
      assert.equal(response.url, check);
      assert.equal(((await response.json()) as { IsTor: boolean }).IsTor, true);
    } finally {
      worker.close();
    }
  });

  test("the address constructor serves the passthrough worker", async () => {
    const worker = new AnonRpcWorker({
      address: "0x4fd77be300f31c5fe6ab266d35d27750a3478d27",
      preExisting: { rpcProvider: publicNode },
      storageDir: temporaryDir(),
    });
    try {
      await worker.ready;
      const response = await worker.fetch(rpc, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }),
      });
      assert.equal(response.status, 200);
      assert.equal(((await response.json()) as { result: string }).result, "0x1");
    } finally {
      worker.close();
    }
  });
});
