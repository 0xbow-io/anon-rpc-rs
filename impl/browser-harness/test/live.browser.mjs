// Live smoke test: the published mixnet workers, booted by the built
// dist/host.js in a real browser from their onchain specifiers, carrying real
// RPC calls. Not part of `npm test`: it needs the network, public RPCs, and
// the networks themselves, any of which can be down.
//
// For each worker it checks that the bootstrap chain check passes on the
// specifier's chain and refuses the other one before any specifier read; that
// a call reaches a chain other than the specifier's (Nox is published on
// Sepolia and carries a mainnet call); and that the address an echo service
// sees through the worker differs from this machine's own, which is the
// evidence that the call left through the network rather than directly.
// For a worker that acts on `anonOptions.isolationKey` (§9.3), calls under
// two keys must answer and their exits are reported (two keys can draw one
// exit by chance), an empty key must fail, and a call the exit cannot connect
// must fail with an exit-failure `torKind` (§8) that a `ReplacingWorker`
// counts for nothing (§5.1): its next call, under a new key, answers on the
// worker it started.
//
// Run: npm run test:live (after npm run build). WORKERS (default
// "nym,nox,tor-js") and BROWSERS (default "chromium") are comma-separated.
// tor-js uses the demonstration gateway from adopters.json5 unless
// TOR_GATEWAY names another.

import { createServer } from "node:http";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import * as playwright from "playwright";
import { listFromEnv, privateFirefoxAppData } from "../../test/runner-env.mjs";

const HERE = fileURLToPath(new URL(".", import.meta.url));
const HOST = fileURLToPath(new URL("../dist/host.js", import.meta.url));

privateFirefoxAppData();
const WORKERS = listFromEnv("WORKERS", "nym,nox,tor-js");
const BROWSERS = listFromEnv("BROWSERS", "chromium");
const BOOT_LIMIT_MS = 240_000;

// Public, CORS-open endpoints. The bootstrap RPC is the one per chain the
// specifier read goes through; MAINNET is also what the worker carries calls to.
const RPC = { 1: "https://ethereum-rpc.publicnode.com", 11155111: "https://ethereum-sepolia-rpc.publicnode.com" };
const ECHO = "https://api.ipify.org?format=json";

const hostBundle = (
  await build({
    stdin: {
      contents: `export * from ${JSON.stringify(HOST)};
        import * as h from ${JSON.stringify(HOST)}; window.harness = h;`,
      resolveDir: HERE,
    },
    bundle: true,
    format: "esm",
    platform: "browser",
    target: "es2022",
    write: false,
    logLevel: "warning",
  })
).outputFiles[0].contents;

const server = createServer((req, res) => {
  if (req.url === "/host.js") {
    res.writeHead(200, { "content-type": "text/javascript" });
    return res.end(hostBundle);
  }
  res.writeHead(200, { "content-type": "text/html" });
  res.end('<!doctype html><meta charset="utf-8"><body><script type="module" src="/host.js"></script>');
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const base = `http://127.0.0.1:${server.address().port}/`;

const direct = (await (await fetch(ECHO)).json()).ip;

const adopters = readFileSync(new URL("../../../adopters.json5", import.meta.url), "utf8");
const gateway = process.env.TOR_GATEWAY ?? adopters.match(/gateways: \["([^"]+)"\]/)?.[1];
const CONFIG = { "tor-js": { gateways: [gateway] } };
// Workers whose pinned bundle acts on `anonOptions.isolationKey`.
const ISOLATING = new Set(["tor-js"]);
if (WORKERS.includes("tor-js")) {
  console.log(`tor-js gateway: ${gateway}${process.env.TOR_GATEWAY ? "" : " (the demonstration gateway in adopters.json5)"}`);
}

let failures = 0;
const ok = (m) => console.log(`  ✓ ${m}`);
const bad = (m) => {
  failures++;
  console.error(`  ✗ ${m}`);
};

for (const browserName of BROWSERS) {
  const browser = await playwright[browserName].launch();
  try {
    for (const id of WORKERS) {
      console.log(`\n${browserName}: ${id}`);
      const page = await browser.newPage();
      page.on("console", (m) => process.env.VERBOSE && console.log(`    [page] ${m.text()}`));
      await page.goto(base);
      await page.waitForFunction(() => typeof window.harness?.knownWorkerInit === "function");
      const result = await page.evaluate(
        async ({ id, RPC, ECHO, BOOT_LIMIT_MS, config, isolating }) => {
          const { AnonRpcWorker, ReplacingWorker, isTorExitFailure, knownWorker, knownWorkerInit } = window.harness;
          const provider = (url) => {
            const methods = [];
            return {
              methods,
              request: async ({ method, params }) => {
                methods.push(method);
                const r = await fetch(url, {
                  method: "POST",
                  headers: { "content-type": "application/json" },
                  body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params: params ?? [] }),
                });
                const body = await r.json();
                if (body.error) throw new Error(body.error.message);
                return body.result;
              },
            };
          };
          const out = {};
          const known = knownWorker(id);
          out.specifierChainId = known.specifierChainId;

          // The other chain: refused before the specifier is read.
          const otherChain = known.specifierChainId === 1 ? 11155111 : 1;
          const wrong = provider(RPC[otherChain]);
          const refused = new AnonRpcWorker(knownWorkerInit(id, { rpcProvider: wrong, config }));
          out.wrongChain = await refused.ready.then(
            () => "booted",
            (e) => `${e.name}: ${e.message}`,
          );
          out.wrongChainMethods = wrong.methods;
          refused.close();

          // The specifier's chain: boots, then carries calls.
          const right = provider(RPC[known.specifierChainId]);
          const worker = new AnonRpcWorker(knownWorkerInit(id, { rpcProvider: right, config }));
          const t0 = performance.now();
          const timeout = new Promise((_, rej) => setTimeout(() => rej(new Error("boot timed out")), BOOT_LIMIT_MS));
          try {
            await Promise.race([worker.ready, timeout]);
            out.bootMs = Math.round(performance.now() - t0);
            out.bootMethods = right.methods;
            const call = await worker.fetch(RPC[1], {
              method: "POST",
              headers: { "content-type": "application/json" },
              body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }),
            });
            out.carriedChainId = (await call.json()).result;
            const echo = await worker.fetch(ECHO);
            out.egress = (await echo.json()).ip;
            if (isolating) {
              const egress = async (fetch, isolationKey) =>
                (await (await fetch(ECHO, { anonOptions: { isolationKey } })).json()).ip;
              out.keyed = [await egress(worker.fetch, "live-a"), await egress(worker.fetch, "live-b")];
              out.reused = await egress(worker.fetch, "live-a");
              out.emptyKey = await worker.fetch(ECHO, { anonOptions: { isolationKey: "" } }).then(
                () => "answered",
                (e) => `${e.name}: ${e.message}`,
              );
              // A fresh ReplacingWorker over the booted worker: a failure that
              // counted would replace it, starting a second.
              out.starts = 0;
              const replacing = new ReplacingWorker({ start: () => (out.starts++, worker) });
              // A documentation address drops every SYN, so the exit times out.
              out.exitFailure = await replacing.fetch("https://198.51.100.1/", { anonOptions: { isolationKey: "live-blackhole" } }).then(
                () => ({ answered: true }),
                (e) => ({ code: e.code, torKind: e.torKind, exitFailure: isTorExitFailure(e) }),
              );
              // The application's remedy: the same call under a new key gets a new circuit.
              out.rotated = await egress(replacing.fetch, "live-blackhole~1").catch((e) => `${e.name}: ${e.message}`);
            }
          } catch (e) {
            out.error = `${e.name}: ${e.message}`;
          } finally {
            worker.close();
            out.framesAfterClose = document.querySelectorAll("iframe").length;
          }
          return out;
        },
        { id, RPC, ECHO, BOOT_LIMIT_MS, config: CONFIG[id], isolating: ISOLATING.has(id) },
      );

      const want = result.specifierChainId === 1 ? "chain 1" : `chain ${result.specifierChainId}`;
      if (/^SpecifierChainError/.test(result.wrongChain) && result.wrongChainMethods.join() === "eth_chainId") {
        ok(`a bootstrap RPC on the other chain is refused before the specifier read (${result.wrongChain})`);
      } else bad(`wrong-chain bootstrap: ${result.wrongChain}, methods ${result.wrongChainMethods}`);
      if (result.error) {
        bad(`boot or call failed: ${result.error}`);
      } else {
        ok(`booted from the ${want} specifier in ${(result.bootMs / 1000).toFixed(1)} s (provider: ${result.bootMethods.join(", ")})`);
        if (result.carriedChainId === "0x1") ok("carried an eth_chainId call to mainnet: 0x1");
        else bad(`mainnet call answered ${result.carriedChainId}`);
        if (result.egress && result.egress !== direct) ok("the echo service saw a different address than a direct request");
        else bad("the echo service saw this machine's own address");
        if (ISOLATING.has(id)) {
          console.log(`  exits by key: live-a ${result.keyed[0]}, live-b ${result.keyed[1]}; live-a again: ${result.reused}`);
          if (result.keyed.every((ip) => /^\d/.test(ip))) ok("calls under two isolation keys answered");
          else bad(`isolation-key calls: ${result.keyed.join(", ")}`);
          if (result.emptyKey !== "answered") ok(`an empty isolation key fails the call (${result.emptyKey})`);
          else bad("a call with an empty isolation key was answered");
          if (result.exitFailure.exitFailure) {
            ok(`a call the exit could not connect fails with an exit failure (${result.exitFailure.code}, ${result.exitFailure.torKind})`);
          } else bad(`a call the exit could not connect: ${JSON.stringify(result.exitFailure)}`);
          if (/^\d/.test(result.rotated) && result.starts === 1) {
            ok(`after the exit failure, a new key answered on the same worker (${result.rotated})`);
          } else bad(`a new key after the exit failure: ${result.rotated}, ${result.starts} worker start(s)`);
        }
      }
      if (result.framesAfterClose === 0) ok("close() removed the iframe");
      else bad(`${result.framesAfterClose} iframe(s) left after close()`);
      await page.close();
    }
  } finally {
    await browser.close();
  }
}

server.close();
if (failures) {
  console.error(`\n❌ ${failures} live check(s) failed`);
  process.exit(1);
}
console.log(`\n✅ live checks passed (${WORKERS.join(", ")} on ${BROWSERS.join(", ")})`);
