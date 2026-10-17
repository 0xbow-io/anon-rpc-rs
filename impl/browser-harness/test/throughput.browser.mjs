// Stream throughput through a real browser's sandbox, against the built
// dist/host.js: a streamed response body read by the page, and a KPS stream
// echoed by an in-process peer. This is a measurement, not a test: it prints
// MB/s and has no pass/fail.
//
// Run: npm run bench:browser (after npm run build). BROWSERS picks the
// engines (default "chromium,firefox,webkit"), KPS_BROWSERS the engines that
// also run the KPS echo (default "chromium"). CHUNK_KB (64), BODY_MB (256),
// KPS_MB (32) and RUNS (7) size the runs; the median of RUNS is reported,
// after one discarded warm-up run.

import { createServer } from "node:http";
import { networkInterfaces } from "node:os";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { keccak_256 } from "@noble/hashes/sha3.js";
import * as playwright from "playwright";
import { startEchoPeer } from "../../test/kps-peer.mjs";
import { listFromEnv, privateFirefoxAppData } from "../../test/runner-env.mjs";

const HERE = fileURLToPath(new URL(".", import.meta.url));
const HOST = fileURLToPath(new URL("../dist/host.js", import.meta.url));

privateFirefoxAppData();
const BROWSERS = listFromEnv("BROWSERS", "chromium,firefox,webkit");
const KPS_BROWSERS = listFromEnv("KPS_BROWSERS", "chromium");
const CHUNK = Number(process.env.CHUNK_KB ?? 64) * 1024;
const BODY = Number(process.env.BODY_MB ?? 256) * 1024 * 1024;
const KPS_BYTES = Number(process.env.KPS_MB ?? 32) * 1024 * 1024;
const RUNS = Number(process.env.RUNS ?? 7);
// Firefox gathers no ICE candidates on loopback, so the peer listens on an
// external interface when there is one (as run-e2e.mjs does).
const PEER_IP =
  Object.values(networkInterfaces())
    .flat()
    .find((i) => i.family === "IPv4" && !i.internal)?.address ?? "127.0.0.1";

/* --- fixtures ------------------------------------------------------------- */

const enc = new TextEncoder();
const hex = (b) => Buffer.from(b).toString("hex");
const word = (n) => n.toString(16).padStart(64, "0");
function encodeStringArray(strings) {
  let offsets = "";
  let bodies = "";
  let cursor = strings.length * 32;
  for (const s of strings) {
    const h = hex(enc.encode(s));
    const padded = Math.ceil(h.length / 64) * 64;
    offsets += word(cursor);
    bodies += word(h.length / 2) + h.padEnd(padded, "0");
    cursor += 32 + padded / 2;
  }
  return "0x" + word(32) + word(strings.length) + offsets + bodies;
}

const KPS = BROWSERS.some((b) => KPS_BROWSERS.includes(b));
const echo = KPS
  ? await startEchoPeer({
      ip: PEER_IP,
      certPath: `${HERE}.tmp-bench-kps.cert`,
      keyPath: `${HERE}.tmp-bench-kps.key`,
      quic: "if-available",
      log: () => {},
    })
  : undefined;

// "body" answers each call with a body of BODY bytes in fresh CHUNK-byte
// chunks. "kps" answers each call by echoing KPS_BYTES through the peer, and
// responds with the time the echo took, measured inside the worker.
const BUNDLES = {
  body: `anonRpcWorker.signalReady();
    (async () => {
      for (;;) {
        const call = await anonRpcWorker.acceptCall();
        let sent = 0;
        const body = new ReadableStream({
          pull(c) {
            if (sent >= ${BODY}) return c.close();
            const chunk = new Uint8Array(Math.min(${CHUNK}, ${BODY} - sent));
            c.enqueue(chunk);
            sent += chunk.byteLength;
          },
        });
        call.respond({ status: 200, headers: [], body });
      }
    })();`,
  kps: `anonRpcWorker.signalReady();
    (async () => {
      for (;;) {
        const call = await anonRpcWorker.acceptCall();
        const stream = await anonRpcWorker.kps.openStream(${JSON.stringify(echo?.addr)});
        const t0 = performance.now();
        const writer = stream.writable.getWriter();
        const writing = (async () => {
          for (let sent = 0; sent < ${KPS_BYTES}; sent += ${CHUNK}) {
            await writer.write(new Uint8Array(Math.min(${CHUNK}, ${KPS_BYTES} - sent)));
          }
          await writer.close();
        })();
        let got = 0;
        const reader = stream.readable.getReader();
        for (;;) {
          const { done, value } = await reader.read();
          if (done) break;
          got += value.byteLength;
        }
        await writing;
        const ms = performance.now() - t0;
        await stream.close().catch(() => {});
        call.respond({ status: 200, headers: [], body: new TextEncoder().encode(JSON.stringify({ ms, got })) });
      }
    })();`,
};
const bundleBytes = (name) => enc.encode(BUNDLES[name]);

/* --- the server ----------------------------------------------------------- */

const hostBundle = (
  await build({
    stdin: {
      contents: `import { AnonRpcWorker } from ${JSON.stringify(HOST)}; window.AnonRpcWorker = AnonRpcWorker;`,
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
  const url = new URL(req.url, "http://x");
  if (url.pathname === "/") {
    res.writeHead(200, { "content-type": "text/html" });
    return res.end('<!doctype html><meta charset="utf-8"><body><script type="module" src="/host.js"></script>');
  }
  if (url.pathname === "/host.js") {
    res.writeHead(200, { "content-type": "text/javascript" });
    return res.end(hostBundle);
  }
  const m = url.pathname.match(/^\/bundle\/(\w+)$/);
  if (m && BUNDLES[m[1]]) {
    res.writeHead(200, { "access-control-allow-origin": "*", "content-type": "text/javascript" });
    return res.end(bundleBytes(m[1]));
  }
  res.writeHead(404);
  res.end();
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const base = `http://127.0.0.1:${server.address().port}`;

/* --- the run ---------------------------------------------------------------- */

async function boot(page, name) {
  const spec = {
    hash: "0x" + hex(keccak_256(bundleBytes(name))),
    resolvers: encodeStringArray([`${base}/bundle/${name}`]),
  };
  await page.evaluate(async ({ name, spec }) => {
    const sel = "0x3898587d"; // workerHash()
    window.workers ??= {};
    const w = new window.AnonRpcWorker({
      address: "0x000000000000000000000000000000000000c105",
      preExisting: {
        rpcProvider: { request: async ({ params }) => (params[0].data === sel ? spec.hash : spec.resolvers) },
      },
    });
    window.workers[name] = w;
    await w.ready;
  }, { name, spec });
}

// One body read to the end, timed in the page from fetch to the last byte.
const bodyRun = (page) =>
  page.evaluate(async () => {
    const t0 = performance.now();
    const res = await window.workers.body.fetch("https://rpc.example/");
    const reader = res.body.getReader();
    let got = 0;
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      got += value.byteLength;
    }
    return { ms: performance.now() - t0, got };
  });

const kpsRun = (page) =>
  page.evaluate(async () => JSON.parse(await (await window.workers.kps.fetch("https://rpc.example/")).text()));

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];
const mbps = (bytes, ms) => bytes / (1024 * 1024) / (ms / 1000);

async function measure(label, bytes, run) {
  await run(); // warm-up
  const rates = [];
  for (let i = 0; i < RUNS; i++) {
    const { ms, got } = await run();
    if (got !== bytes) throw new Error(`${label}: read ${got} of ${bytes} bytes`);
    rates.push(mbps(bytes, ms));
  }
  const fmt = (x) => x.toFixed(0);
  console.log(`  ${label}: median ${fmt(median(rates))} MB/s  [${rates.map(fmt).join(" ")}]`);
  return median(rates);
}

console.log(`chunk ${CHUNK / 1024} KB, body ${BODY / 1048576} MB, kps ${KPS_BYTES / 1048576} MB, ${RUNS} runs`);
const results = {};
for (const name of BROWSERS) {
  console.log(`\n${name}`);
  const browser = await playwright[name].launch();
  try {
    const page = await browser.newPage();
    page.on("pageerror", (e) => console.error(`  page error: ${e.message}`));
    await page.goto(base + "/");
    await page.waitForFunction(() => typeof window.AnonRpcWorker === "function");
    await boot(page, "body");
    results[`${name} body`] = await measure("response body", BODY, () => bodyRun(page));
    if (KPS_BROWSERS.includes(name)) {
      await boot(page, "kps");
      results[`${name} kps`] = await measure("kps echo", KPS_BYTES, () => kpsRun(page));
    }
  } finally {
    await browser.close();
  }
}

server.close();
await echo?.close();
if (process.env.BENCH_JSON) console.log(JSON.stringify(results));
process.exit(0);
