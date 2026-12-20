// The live gate: boots the Tor worker bundle in headless Chromium through
// the browser harness against a real gateway, by default the demonstration
// gateway in adopters.json5, and waits for the client to bootstrap and
// build a circuit through the real Tor network. Prints every span the
// worker logs, so a boot splits by component.
//
// Needs the bundle (./build.sh), the harness (npm run build -w
// browser-harness) and the network. Run: node test/live.browser.mjs.
// GATEWAY names another gateway; CHROMIUM_PATH another Chromium.

import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { fileURLToPath } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { build as esbuild } from "esbuild";
import { chromium } from "playwright";

const HERE = fileURLToPath(new URL(".", import.meta.url));
const IMPL = fileURLToPath(new URL("../../", import.meta.url));
const GATEWAY = process.env.GATEWAY ?? "152.236.3.22:12298:uEiCH0VdbhryzJcMtCfB0vLA4sOvHdQ4hq5w7CopcwU59bQ";
const SPECIFIER = "0xabc0000000000000000000000000000000000008";
const READY_TIMEOUT_MS = 180_000;
const CIRCUIT_TIMEOUT_MS = 120_000;

const enc = new TextEncoder();
const hex = (bytes) => [...bytes].map((b) => b.toString(16).padStart(2, "0")).join("");
const selector = (sig) => `0x${hex(keccak_256(enc.encode(sig))).slice(0, 8)}`;
const word = (n) => {
  const out = new Uint8Array(32);
  for (let i = 31; n > 0; i -= 1, n = Math.floor(n / 256)) out[i] = n & 0xff;
  return out;
};
const encodeString = (s) => {
  const bytes = enc.encode(s);
  const pad = new Uint8Array((32 - (bytes.length % 32)) % 32);
  return Buffer.concat([word(0x20), word(1), word(0x20), word(bytes.length), bytes, pad].map((p) => Buffer.from(p)));
};

async function main() {
  const bundle = await readFile(`${HERE}../dist/anon-rpc-tor-worker.js`);
  const host = (await esbuild({ entryPoints: [`${IMPL}browser-harness/dist/host.js`], bundle: true, format: "esm", platform: "browser", target: "es2022", write: false, logLevel: "warning" })).outputFiles[0].contents;
  const page = await readFile(`${IMPL}test/page.html`);
  const files = { "/": ["text/html", page], "/dist/host.js": ["text/javascript", host], "/tor-worker.js": ["text/javascript", bundle] };
  const server = createServer((req, res) => {
    const file = files[req.url.split("?")[0]];
    res.writeHead(file ? 200 : 404, { "content-type": file?.[0] ?? "text/plain" });
    res.end(file?.[1] ?? "not found");
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const origin = `http://127.0.0.1:${server.address().port}`;
  const calls = {
    [selector("workerHash()")]: `0x${hex(keccak_256(bundle))}`,
    [selector("workerResolvers()")]: `0x${hex(encodeString(`${origin}/tor-worker.js`))}`,
  };
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM_PATH });
  try {
    const tab = await browser.newPage();
    await tab.goto(`${origin}/`);
    await tab.waitForFunction(() => "AnonRpcWorker" in window);
    const result = await tab.evaluate(async (cfg) => {
      const provider = { request: async ({ params }) => cfg.calls[params[0].data.slice(0, 10)] };
      const started = performance.now();
      const worker = new window.AnonRpcWorker({ address: cfg.address, config: { gateways: [cfg.gateway] }, preExisting: { rpcProvider: provider } });
      const logs = [];
      let built = false;
      const reading = (async () => {
        for (;;) {
          const entry = await worker.acceptLog().catch(() => null);
          if (!entry) return;
          const line = `${Math.round(performance.now() - started)} ${entry.level} ${entry.args.join(" ")}`;
          logs.push(line);
          if (/tor circuit: built/.test(line)) built = true;
        }
      })();
      const outcome = await Promise.race([
        worker.ready.then(() => ({ ready: true }), (e) => ({ code: e?.code, message: e?.message })),
        new Promise((resolve) => setTimeout(() => resolve({ timeout: true }), cfg.readyMs)),
      ]);
      const readyMs = performance.now() - started;
      const until = performance.now() + cfg.circuitMs;
      while (outcome.ready && !built && performance.now() < until) await new Promise((r) => setTimeout(r, 250));
      const builtMs = built ? performance.now() - started : null;
      worker.close();
      await Promise.race([reading, new Promise((r) => setTimeout(r, 500))]);
      return { outcome, readyMs, builtMs, logs };
    }, { address: SPECIFIER, gateway: GATEWAY, calls, readyMs: READY_TIMEOUT_MS, circuitMs: CIRCUIT_TIMEOUT_MS });
    for (const line of result.logs) console.log(`  ${line}`);
    console.log(JSON.stringify({ outcome: result.outcome, readyMs: Math.round(result.readyMs), builtMs: result.builtMs && Math.round(result.builtMs) }));
    if (!result.outcome.ready || result.builtMs === null) process.exitCode = 1;
  } finally {
    await browser.close();
    server.close();
  }
}

await main();
