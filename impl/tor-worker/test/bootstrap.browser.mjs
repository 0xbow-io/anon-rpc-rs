// Boots the Tor worker bundle in headless Chromium through the browser
// harness, against a fake gateway on a real KPS peer that speaks
// tor-js-gateway's PROTOCOL.md and serves the directory fetched on 2026-12-19
// (crates/anon-rpc-tor/fixtures), signed by the real authorities. The bundle
// reads the archive's lifetime and hands it to the Tor client, which verifies
// it and bootstraps from it; once the directory is usable the bundle stores
// its documents, and the client asks the gateway for CONNECT tunnels to relays,
// which this gateway refuses. The worker signals ready only once a channel to
// a guard is open, so with every tunnel refused it stays not ready. A second
// boot reads the gateway's metadata, then uses the stored directory while the
// client would accept its consensus (until three days after valid-until), or
// refuses it and fetches again once it would not; a third boot checks that.
// Playwright's clock doesn't reach a Web Worker, so each boot's bundle bytes,
// as this test serves and hashes them, start with a line that pins the
// worker's clock: an hour after valid-after for the first two boots, past
// the tolerance for the third. The built bundle stays as it is.
// The page also times the client's directory load alone and reads its peak
// memory.
//
// Needs the bundle (./build.sh) and the harness (npm run build -w
// browser-harness). Run: node test/bootstrap.browser.mjs. CHROMIUM_PATH
// names a Chromium other than Playwright's own.
//
// Every exchange and tunnel of a boot is a stream on one KPS connection to
// the gateway, as tor-js's are, so the gateway accepts one connection a boot.

import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { fileURLToPath } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { build as esbuild } from "esbuild";
import { chromium } from "playwright";
import { listen } from "../../third_party/kpstreams-server/dist/index.js";
import { bootstrapArchive, VALID_AFTER_S } from "./fixture.mjs";

// The consensus's valid-until, three hours after valid-after, and the
// client's tolerance after it (anon_rpc_tor::dir::POST_VALID_TOLERANCE_S).
const VALID_UNTIL_S = VALID_AFTER_S + 3 * 3600;
const TOLERANCE_S = 3 * 86400;
const FRESH_MS = (VALID_AFTER_S + 3600) * 1000;
const STALE_MS = (VALID_UNTIL_S + TOLERANCE_S + 3600) * 1000;

const HERE = fileURLToPath(new URL(".", import.meta.url));
const IMPL = fileURLToPath(new URL("../../", import.meta.url));
const SPECIFIER = "0xabc0000000000000000000000000000000000007";
const MEASURE_RUNS = 7;
// Long enough to verify the directory and be refused a tunnel, many times
// over; ready never comes, because no guard channel can open.
const READY_WAIT_MS = 15_000;
// anon_rpc_tor::rng::SEED_LEN.
const SEED_LEN = 64;

const enc = new TextEncoder();
const hex = (bytes) => [...bytes].map((b) => b.toString(16).padStart(2, "0")).join("");
const selector = (sig) => `0x${hex(keccak_256(enc.encode(sig))).slice(0, 8)}`;
const word = (n) => {
  const out = new Uint8Array(32);
  for (let i = 31; n > 0; i -= 1, n = Math.floor(n / 256)) out[i] = n & 0xff;
  return out;
};
const concat = (parts) => Buffer.concat(parts.map((p) => Buffer.from(p)));
function encodeStrings(strings) {
  const items = strings.map((s) => enc.encode(s));
  const tails = items.map((item) => concat([word(item.length), item, new Uint8Array((32 - (item.length % 32)) % 32)]));
  let offset = items.length * 32;
  const heads = tails.map((tail) => {
    const head = word(offset);
    offset += tail.length;
    return head;
  });
  return concat([word(0x20), word(items.length), ...heads, ...tails]);
}

const cleanups = [];
const cleanup = () => cleanups.splice(0).reverse().forEach((fn) => { try { fn(); } catch {} });
function check(condition, message) {
  if (!condition) {
    cleanup();
    console.error(`FAIL ${message}`);
    process.exit(1);
  }
  console.log(`ok   ${message}`);
}

async function readRequestHead(reader) {
  const chunks = [];
  for (;;) {
    const { value, done } = await reader.read();
    if (value) chunks.push(value);
    const text = Buffer.concat(chunks).toString("latin1");
    if (done || text.includes("\r\n\r\n")) return text;
  }
}

async function startGateway({ packed, zipLen, requests, accepted }) {
  const listener = await listen({
    port: 20000 + Math.floor(Math.random() * 20000),
    address: "127.0.0.1",
    certPath: `${HERE}.tmp-gateway.cert`,
    keyPath: `${HERE}.tmp-gateway.key`,
    quic: "if-available",
  });
  const metadata = JSON.stringify({ protocol: "kps-http/1", software: "tor-js-gateway", version: "test", capabilities: ["metadata", "bootstrap", "connect"], addresses: [], demo: true });
  const serve = async (stream) => {
    const head = await readRequestHead(stream.readable.getReader());
    const line = head.split("\r\n")[0];
    requests.push(line);
    const writer = stream.writable.getWriter();
    if (line === "GET /metadata.json HTTP/1.1") {
      await writer.write(enc.encode(`HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: ${metadata.length}\r\n\r\n${metadata}`));
    } else if (line === "GET /bootstrap.zip.zst HTTP/1.1") {
      await writer.write(enc.encode(`HTTP/1.1 200 OK\r\ncontent-type: application/octet-stream\r\nx-decompressed-content-length: ${zipLen}\r\ncontent-length: ${packed.length}\r\n\r\n`));
      await writer.write(packed);
    } else {
      await writer.write(enc.encode("HTTP/1.1 404 Not Found\r\ncontent-length: 0\r\n\r\n"));
    }
    await writer.close();
    await stream.close().catch(() => {});
  };
  void (async () => {
    for (;;) {
      const conn = await listener.accept().catch(() => null);
      if (!conn) return;
      accepted.count += 1;
      void (async () => {
        for (;;) {
          const stream = await conn.acceptStream().catch(() => null);
          if (!stream) return;
          serve(stream).catch(() => {});
        }
      })();
    }
  })();
  cleanups.push(() => listener.close());
  return listener.address("127.0.0.1");
}

async function startHttp(files) {
  const server = createServer((req, res) => {
    const file = files[req.url.split("?")[0]];
    res.writeHead(file ? 200 : 404, { "content-type": file?.type ?? "text/plain", "access-control-allow-origin": "*" });
    res.end(file?.body ?? "not found");
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  cleanups.push(() => server.close());
  return `http://127.0.0.1:${server.address().port}`;
}

async function boot(page, cfg) {
  return page.evaluate(async (cfg) => {
    const provider = {
      request: async ({ method, params }) => {
        if (method !== "eth_call") throw new Error(`unexpected ${method}`);
        return cfg.calls[params[0].data.slice(0, 10)];
      },
    };
    const started = performance.now();
    const worker = new window.AnonRpcWorker({ address: cfg.address, config: { gateways: [cfg.gateway] }, preExisting: { rpcProvider: provider } });
    const outcome = await Promise.race([
      worker.ready.then(() => ({ ready: true }), (e) => ({ code: e?.code, message: e?.message })),
      new Promise((resolve) => setTimeout(() => resolve({ timeout: true }), cfg.timeoutMs)),
    ]);
    const elapsedMs = performance.now() - started;
    const logs = [];
    for (;;) {
      const entry = await Promise.race([worker.acceptLog().catch(() => null), new Promise((r) => setTimeout(() => r(null), 500))]);
      if (!entry) break;
      logs.push(`${entry.level} ${entry.args.join(" ")}`);
    }
    worker.close();
    return { outcome, elapsedMs, logs };
  }, cfg);
}

async function measure(page) {
  return page.evaluate(async ({ runs, nowMs, seedLen }) => {
    const { WasmAbi } = await import("/wasm_abi.js");
    const [module, packed, zipLen] = await Promise.all([
      fetch("/anon_rpc_tor_wasm.wasm").then((r) => r.arrayBuffer()),
      fetch("/bootstrap.zip.zst").then((r) => r.arrayBuffer()).then((b) => new Uint8Array(b)),
      fetch("/zip-len").then((r) => r.text()).then(Number),
    ]);
    const times = [];
    let peak = 0;
    for (let i = 0; i < runs; i += 1) {
      const abi = new WasmAbi({ label: "measure", initialBytes: 0, maximumBytes: 0 });
      abi.initSync(new Uint8Array(module));
      const start = performance.now();
      const seed = new Uint8Array(seedLen).fill(i);
      const summary = abi.call("tor_directory_load", (h) => [h.bytes(packed), zipLen, h.bytes(seed), nowMs], abi.string);
      if (!summary.startsWith(`ready ${zipLen} `)) throw new Error(`loaded ${summary}`);
      times.push(performance.now() - start);
      peak = Math.max(peak, abi.memory.buffer.byteLength);
    }
    times.sort((a, b) => a - b);
    return { medianMs: times[runs >> 1], minMs: times[0], maxMs: times[runs - 1], peakBytes: peak };
  }, { runs: MEASURE_RUNS, nowMs: (VALID_AFTER_S + 600) * 1000, seedLen: SEED_LEN });
}

const spans = (logs) =>
  logs.filter((l) => / tor (gateway|cache|directory|boot|module|fetch):/.test(l) || l.startsWith("warn"));

async function main() {
  const bundle = await readFile(`${HERE}../dist/anon-rpc-tor-worker.js`);
  const wasm = await readFile(`${HERE}../build/anon_rpc_tor_wasm.wasm`);
  const wasmAbi = await readFile(`${IMPL}../libs/host-glue/crates/wasm-abi/js/wasm_abi.js`);
  const host = (await esbuild({ entryPoints: [`${IMPL}browser-harness/dist/host.js`], bundle: true, format: "esm", platform: "browser", target: "es2022", write: false, logLevel: "warning" })).outputFiles[0].contents;
  const { zip, packed } = bootstrapArchive();
  const requests = [];
  const accepted = { count: 0 };
  const gateway = await startGateway({ packed, zipLen: zip.length, requests, accepted });
  const files = {
    "/": { type: "text/html", body: await readFile(`${IMPL}test/page.html`) },
    "/dist/host.js": { type: "text/javascript", body: host },
    "/tor-worker.js": { type: "text/javascript", body: bundle },
    "/wasm_abi.js": { type: "text/javascript", body: wasmAbi },
    "/anon_rpc_tor_wasm.wasm": { type: "application/wasm", body: wasm },
    "/bootstrap.zip.zst": { type: "application/octet-stream", body: packed },
    "/zip-len": { type: "text/plain", body: String(zip.length) },
  };
  const origin = await startHttp(files);
  const calls = {
    [selector("workerResolvers()")]: `0x${hex(encodeStrings([`${origin}/tor-worker.js`]))}`,
  };
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM_PATH });
  cleanups.push(() => browser.close());
  const page = await browser.newPage();
  await page.goto(`${origin}/`);
  await page.waitForFunction(() => "AnonRpcWorker" in window);
  const cfg = { address: SPECIFIER, gateway, calls, timeoutMs: READY_WAIT_MS };
  // Serves the bundle with the worker's clock pinned to nowMs from its start.
  const pin = (nowMs) => {
    const pinned = Buffer.concat([Buffer.from(`{const t=${nowMs}-performance.now();Date.now=()=>Math.floor(t+performance.now());}\n`), bundle]);
    files["/tor-worker.js"].body = pinned;
    calls[selector("workerHash()")] = `0x${hex(keccak_256(pinned))}`;
  };
  pin(FRESH_MS);

  const first = await boot(page, cfg);
  console.log(`first boot in ${first.elapsedMs.toFixed(0)} ms:\n  ${spans(first.logs).join("\n  ")}`);
  check(first.logs.some((l) => l.includes("handing the client a")), "the bundle handed the client the directory");
  check(accepted.count === 1, `the boot's ${requests.length} exchanges and tunnels went over one KPS connection (it accepted ${accepted.count})`);
  check(first.logs.some((l) => / tor boot: bootstrap in \d+ ms/.test(l)), "the client verifies the directory and bootstraps from it");
  check(first.outcome.timeout === true, `with every tunnel refused, no guard channel opens and the worker stays not ready (${JSON.stringify(first.outcome)})`);
  check(first.logs.some((l) => l.includes("demonstration instance")), "the bundle surfaced the gateway's demo flag");
  const gets = requests.filter((line) => line.startsWith("GET "));
  check(gets.join(",") === "GET /metadata.json HTTP/1.1,GET /bootstrap.zip.zst HTTP/1.1", `the gateway saw ${gets.join(", ")}`);
  check(requests.some((line) => /^CONNECT \d+\.\d+\.\d+\.\d+:\d+ HTTP\/1\.1$/.test(line)), "the client asked the gateway for a CONNECT tunnel to a relay");

  requests.length = 0;
  accepted.count = 0;
  const second = await boot(page, cfg);
  console.log(`second boot in ${second.elapsedMs.toFixed(0)} ms:\n  ${spans(second.logs).join("\n  ")}`);
  const secondGets = requests.filter((line) => line.startsWith("GET "));
  check(second.logs.some((l) => l.includes("opened the stored directory")), "the second boot opened the stored directory");
  check(secondGets.join(",") === "GET /metadata.json HTTP/1.1", `the second boot read the metadata, then used the stored directory (the gateway saw ${secondGets.join(", ")})`);
  check(second.logs.some((l) => / tor boot: bootstrap in \d+ ms/.test(l)), "the second boot bootstrapped");
  check(accepted.count === 1, `the second boot's ${requests.length} exchanges and tunnels went over one KPS connection (it accepted ${accepted.count})`);
  check(second.outcome.timeout === true, `the second boot stays not ready with every tunnel refused (${JSON.stringify(second.outcome)})`);

  requests.length = 0;
  pin(STALE_MS);
  const third = await boot(page, cfg);
  console.log(`third boot in ${third.elapsedMs.toFixed(0)} ms:\n  ${spans(third.logs).join("\n  ")}`);
  const thirdGets = requests.filter((line) => line.startsWith("GET "));
  check(third.logs.some((l) => l.includes("the stored directory is stale")) && thirdGets.length === 2, `the third boot refused the stale stored directory and fetched again (the gateway saw ${thirdGets.join(", ")})`);

  const measured = await measure(page);
  console.log(`chromium directory check: ${JSON.stringify(measured)}`);
  await browser.close();
  cleanup();
  process.exit(0);
}

main().catch((error) => {
  cleanup();
  console.error(error);
  process.exit(1);
});
