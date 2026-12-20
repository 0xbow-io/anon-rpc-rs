// Checks against the live Tor network and mainnet. Run with `ANON_RPC_LIVE=1`.

import assert from "node:assert/strict";
import { join } from "node:path";
import { after, before, suite, test } from "node:test";

import { AnonRpcWorker } from "@0xbow/anon-rpc-rs-node";

import { temporaryDir, within } from "./support.ts";

const rpc = "https://ethereum-rpc.publicnode.com";
const check = "https://check.torproject.org/api/ip";

/**
 * Fetch `url`. After a network failure, such as an exit ending the stream,
 * it tries again under a new isolation key, on a new circuit, as a host
 * does: up to three attempts.
 */
async function fetchOverTor(worker: AnonRpcWorker, url: string, init: RequestInit = {}): Promise<Response> {
  for (let attempt = 1; ; attempt++) {
    try {
      const key = attempt === 1 ? {} : { anonOptions: { isolationKey: `attempt-${attempt}` } };
      return await worker.fetch(url, { ...init, ...key } as RequestInit);
    } catch (error) {
      if (attempt === 3 || (error as { code?: string }).code !== "network-error") throw error;
      console.error(`attempt ${attempt}: ${(error as Error).message}`);
    }
  }
}

suite("live", { skip: process.env.ANON_RPC_LIVE !== "1" }, () => {
  let worker: AnonRpcWorker;

  before(async () => {
    const dir = temporaryDir();
    worker = AnonRpcWorker.tor({ stateDir: join(dir, "state"), cacheDir: join(dir, "cache") });
    await within(worker.ready, 300_000, "Tor did not bootstrap within five minutes");
  });

  after(() => worker.close());

  test("the Tor constructor answers IsTor", async () => {
    const response = await fetchOverTor(worker, check);
    assert.equal(response.status, 200);
    assert.equal(response.url, check);
    assert.equal(((await response.json()) as { IsTor: boolean }).IsTor, true);
  });

  test("a Tor worker reads mainnet's chain ID", async () => {
    const response = await fetchOverTor(worker, rpc, {
      method: "POST",
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }),
    });
    assert.equal(response.status, 200);
    assert.equal(((await response.json()) as { result: string }).result, "0x1");
  });
});
