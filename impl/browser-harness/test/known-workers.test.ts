// The known-worker list against adopters.json5, which is the registry of
// record, and the bootstrap chain check every entry's init carries.

import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import JSON5 from "json5";
import { AnonRpcWorker } from "../src/host/AnonRpcWorker.js";
import { KNOWN_WORKERS, knownWorker, knownWorkerInit } from "../src/host/known-workers.js";
import { checkSpecifierChain, SpecifierChainError } from "@0xbow/anon-rpc-rs-harness-core";
import type { RpcProvider } from "../src/spec-types.js";

type Adopter = {
  id: string;
  label: string;
  kind: string;
  specifier: string;
  chainId?: number;
  isolatesByKey?: boolean;
  exampleConfig?: Record<string, unknown>;
};
// The repository root's file, found upward from wherever the runner put this
// test once bundled.
function findUp(name: string): URL {
  for (let dir = new URL(".", import.meta.url); ; dir = new URL("..", dir)) {
    const file = new URL(name, dir);
    if (existsSync(file)) return file;
    if (new URL("..", dir).href === dir.href) break;
  }
  throw new Error(`${name} not found above ${import.meta.url}`);
}
const adopters: { workers: Adopter[] } = JSON5.parse(readFileSync(findUp("adopters.json5"), "utf8"));

test("KNOWN_WORKERS lists exactly adopters.json5's workers, in its order", () => {
  assert.deepEqual(
    KNOWN_WORKERS.map(({ id, label, kind, specifier, specifierChainId, isolatesByKey }) => ({
      id,
      label,
      kind,
      specifier,
      specifierChainId,
      isolatesByKey,
    })),
    adopters.workers.map((w) => ({
      id: w.id,
      label: w.label,
      kind: w.kind,
      specifier: w.specifier,
      specifierChainId: w.chainId ?? 1,
      isolatesByKey: w.isolatesByKey ?? false,
    })),
  );
});

test("a required config key is one adopters.json5 shows an example of, and nothing more", () => {
  for (const w of KNOWN_WORKERS) {
    const example = adopters.workers.find((a) => a.id === w.id)?.exampleConfig ?? {};
    for (const key of w.requiredConfig) assert.ok(key in example, `${w.id}: ${key}`);
  }
  assert.deepEqual(knownWorker("tor-js").requiredConfig, ["gateways"]);
  assert.deepEqual(knownWorker("nym").requiredConfig, []);
  assert.deepEqual(knownWorker("nox").requiredConfig, []);
});

test("the list is frozen", () => {
  assert.throws(() => (KNOWN_WORKERS as unknown as unknown[]).push({}));
  assert.throws(() => {
    (KNOWN_WORKERS[0] as { specifier: string }).specifier = "0x0";
  });
});

test("knownWorkerInit fills address and chain, and passes config through", () => {
  const rpcProvider: RpcProvider = { request: async () => "0x1" };
  assert.deepEqual(knownWorkerInit("nox", { rpcProvider }), {
    address: "0x35133267A8F7EC35046a83DCA0f4Ca8A6e1b7A9A",
    specifierChainId: 11155111,
    preExisting: { rpcProvider },
  });
  const nym = knownWorkerInit("nym", { rpcProvider, iframeUrl: "/boot.html" });
  assert.equal(nym.specifierChainId, 1);
  assert.equal(nym.iframeUrl, "/boot.html");
  assert.equal("config" in nym, false, "Nym and Nox need no config");
  const tor = knownWorkerInit("tor-js", { rpcProvider, config: { gateways: ["192.0.2.1:1:uEiB"] } });
  assert.deepEqual(tor.config, { gateways: ["192.0.2.1:1:uEiB"] });
});

test("knownWorkerInit refuses tor-js without gateways and unknown names", () => {
  const rpcProvider: RpcProvider = { request: async () => "0x1" };
  for (const config of [undefined, {}, { gateways: [] }, { gateways: null }]) {
    assert.throws(() => knownWorkerInit("tor-js", { rpcProvider, config }), /needs config.gateways/);
  }
  assert.throws(() => knownWorkerInit("arti" as never, { rpcProvider }), RangeError);
});

test("the chain check accepts the specifier's chain and nothing else", async () => {
  const answering = (result: unknown): RpcProvider => ({ request: async () => result });
  await checkSpecifierChain(answering("0xaa36a7"), 11155111);
  await checkSpecifierChain(answering("0x1"), 1);
  await assert.rejects(checkSpecifierChain(answering("0x1"), 11155111), {
    name: "SpecifierChainError",
    message: "the bootstrap RPC is on chain 1, but the specifier is published on chain 11155111",
  });
  // Not a quantity: named as such, as the native packages do, not as a chain.
  for (const bad of ["0x01", "0X1", "1", "0xzz", 11155111, null, undefined, ""]) {
    await assert.rejects(checkSpecifierChain(answering(bad), 11155111), (e: unknown) => {
      assert.ok(e instanceof SpecifierChainError, String(bad));
      assert.match(e.message, /answered eth_chainId with .*, which is not a chain id$/, String(bad));
      assert.equal(e.code, "protocol-error");
      return true;
    });
  }
  for (const id of [0, -1, 1.5, Number.NaN, 2 ** 60]) {
    await assert.rejects(checkSpecifierChain(answering("0x1"), id), (e: unknown) => {
      assert.ok(e instanceof TypeError, String(id));
      assert.equal((e as { code?: string }).code, "unsupported", String(id));
      return true;
    });
  }
});

test("a Nox worker booted through a mainnet provider fails before reading the specifier", async () => {
  const calls: string[] = [];
  const rpcProvider: RpcProvider = {
    async request({ method }) {
      calls.push(method);
      return method === "eth_chainId" ? "0x1" : "0x";
    },
  };
  const worker = new AnonRpcWorker(knownWorkerInit("nox", { rpcProvider }));
  await assert.rejects(worker.ready, (e: unknown) => {
    assert.ok(e instanceof SpecifierChainError);
    assert.equal(e.expectedChainId, 11155111);
    assert.equal(e.actualChainId, "1");
    assert.equal(e.code, "protocol-error");
    assert.match(e.message, /on chain 1, but the specifier is published on chain 11155111/);
    return true;
  });
  await assert.rejects(worker.fetch("https://rpc.example/"), SpecifierChainError);
  assert.deepEqual(calls, ["eth_chainId"]);
  worker.close();
});

test("without specifierChainId the harness asks for no chain id", async () => {
  const calls: string[] = [];
  const rpcProvider: RpcProvider = {
    async request({ method }) {
      calls.push(method);
      throw new Error("stop here");
    },
  };
  const worker = new AnonRpcWorker({ address: knownWorker("nym").specifier, preExisting: { rpcProvider } });
  await assert.rejects(worker.ready, /stop here/);
  assert.deepEqual(calls, ["eth_call"]);
  worker.close();
});
