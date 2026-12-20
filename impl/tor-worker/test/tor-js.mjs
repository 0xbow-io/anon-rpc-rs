// Times the directory load from one gateway bootstrap archive against
// tor-js, in Node and in headless Chromium. Ours is the module's
// tor_directory_load: zstd, the zip, the authority certificates, the
// consensus and its signatures, and every microdescriptor parsed and matched
// to its digest, until the client is ready. tor-js is its worker bundle run
// under a stub anonRpcWorker whose gateway never connects, timed from the
// moment it takes the supplied archive until its directory manager logs that
// the directory is complete. Both read a clock pinned ten minutes after the
// consensus's valid-after, so any archive loads at any time.
//
// Each tor-js run starts cold: a fresh Node process, or a fresh browser
// context. Ours runs in one process; its first run is the cold one, and the
// median is the steady state. Memory is WebAssembly linear memory, which
// never shrinks: ours after its runs, tor-js's when its directory is
// complete. tor-js also keeps the stored documents in a JS Map, not counted.
//
//   node test/tor-js.mjs <anon-rpc-worker.js> [bootstrap.zip.zst] [runs]
//
// The tor-js bundle is its anon-rpc worker build. Without an archive the
// fixture archive (crates/anon-rpc-tor/fixtures/dir-2026-12-19) is used.
// WASM names a module other than build/anon_rpc_tor_wasm.wasm (./build.sh);
// CHROMIUM_PATH names a Chromium other than Playwright's own.

import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { createServer } from "node:http";
import { fileURLToPath } from "node:url";
import { zstdDecompressSync } from "node:zlib";
import { chromium } from "playwright";
import { WasmAbi } from "../../../libs/host-glue/crates/wasm-abi/js/wasm_abi.js";
import { bootstrapArchive } from "./fixture.mjs";

// anon_rpc_tor::rng::SEED_LEN.
const SEED_LEN = 64;
const CLOCK_AFTER_VALID_S = 600;
const TORJS_TIMEOUT_MS = 60_000;
const HERE = fileURLToPath(new URL(".", import.meta.url));
const WASM_ABI = fileURLToPath(new URL("../../../libs/host-glue/crates/wasm-abi/js/wasm_abi.js", import.meta.url));
const MARKS = {
  start: "using the supplied",
  stored: "Fast bootstrap: done",
  usable: "Loaded a good directory",
  complete: "Directory is complete",
};

function load(archivePath) {
  const packed = archivePath ? new Uint8Array(readFileSync(archivePath)) : bootstrapArchive().packed;
  const zip = zstdDecompressSync(packed);
  const found = /valid-after (\d{4}-\d\d-\d\d) (\d\d:\d\d:\d\d)/.exec(zip.toString("latin1"));
  if (!found) throw new Error("the archive holds no consensus valid-after");
  const validAfterMs = Date.parse(`${found[1]}T${found[2]}Z`);
  return { packed, zipLen: zip.length, nowMs: validAfterMs + CLOCK_AFTER_VALID_S * 1000 };
}

// Runs tor-js once in the current realm and resolves with its marks. The
// function is also serialized into the browser page, so it closes over
// nothing but its arguments.
async function torjsOnce(source, packed, nowMs, marks, timeoutMs) {
  const realNow = Date.now;
  const origin = realNow();
  Date.now = () => nowMs + (realNow() - origin);
  const memories = [];
  const keep = (result) => {
    const instance = result.instance ?? result;
    for (const value of Object.values(instance.exports)) {
      if (value instanceof WebAssembly.Memory) memories.push(value);
    }
    return result;
  };
  const instantiate = WebAssembly.instantiate;
  WebAssembly.instantiate = async (...args) => keep(await instantiate(...args));
  const streaming = WebAssembly.instantiateStreaming;
  if (streaming) WebAssembly.instantiateStreaming = async (...args) => keep(await streaming(...args));
  const at = {};
  let done;
  const finished = new Promise((resolve) => {
    done = resolve;
  });
  const log = (...args) => {
    const text = args.map(String).join(" ");
    for (const [name, needle] of Object.entries(marks)) {
      if (at[name] === undefined && text.includes(needle)) at[name] = performance.now();
    }
    if (at.complete !== undefined) done();
  };
  const kv = new Map();
  globalThis.anonRpcWorker = {
    config: { gateways: ["127.0.0.1:9:00"], bootstrap: packed, logLevel: "info" },
    log: { trace: log, debug: log, info: log, warn: log, error: log },
    kps: { dial: () => new Promise(() => {}) },
    storage: {
      async get(key) {
        return kv.get(key);
      },
      async set(key, value) {
        kv.set(key, value);
      },
      async delete(key) {
        kv.delete(key);
      },
      async *list({ prefix }) {
        for (const key of kv.keys()) if (key.startsWith(prefix)) yield key;
      },
    },
    signalFailed: log,
    signalReady: () => {},
    acceptCall: () => new Promise(() => {}),
  };
  new Function(source)();
  await Promise.race([finished, new Promise((resolve) => setTimeout(resolve, timeoutMs))]);
  if (at.complete === undefined) throw new Error(`tor-js did not complete its directory (${JSON.stringify(at)})`);
  return {
    storedMs: at.stored - at.start,
    usableMs: at.usable - at.start,
    completeMs: at.complete - at.start,
    memoryBytes: memories.reduce((sum, memory) => sum + memory.buffer.byteLength, 0),
  };
}

// Runs ours `runs` times in the current realm. Also serialized into the page.
function oursRuns(WasmAbiClass, module, packed, zipLen, nowMs, runs, seedLen) {
  const times = [];
  let peak = 0;
  for (let run = 0; run < runs; run += 1) {
    const abi = new WasmAbiClass({ label: "measure", initialBytes: 0, maximumBytes: 0 });
    abi.initSync(module);
    const seed = new Uint8Array(seedLen).fill(run);
    const start = performance.now();
    const summary = abi.call("tor_directory_load", (h) => [h.bytes(packed), zipLen, h.bytes(seed), nowMs], abi.string);
    times.push(performance.now() - start);
    if (!summary.startsWith(`ready ${zipLen} `)) throw new Error(`loaded ${summary}`);
    peak = Math.max(peak, abi.memory.buffer.byteLength);
  }
  return { times, peak };
}

function stats(values) {
  const sorted = [...values].sort((a, b) => a - b);
  const round = (x) => Math.round(x * 10) / 10;
  return { median: round(sorted[sorted.length >> 1]), min: round(sorted[0]), max: round(sorted[sorted.length - 1]) };
}

function summarize(where, ours, torjs) {
  const pick = (name) => stats(torjs.map((run) => run[name]));
  return {
    where,
    ours: { ms: stats(ours.times), coldMs: Math.round(ours.times[0] * 10) / 10, memoryBytes: ours.peak },
    torjs: {
      completeMs: pick("completeMs"),
      usableMs: pick("usableMs"),
      storedMs: pick("storedMs"),
      memoryBytes: Math.max(...torjs.map((run) => run.memoryBytes)),
    },
  };
}

async function child([bundle, archive]) {
  const { packed, nowMs } = load(archive || undefined);
  const result = await torjsOnce(readFileSync(bundle, "utf8"), packed, nowMs, MARKS, TORJS_TIMEOUT_MS);
  process.stdout.write(`${JSON.stringify(result)}\n`);
  process.exit(0);
}

function node(bundle, archive, input, module, runs) {
  const ours = oursRuns(WasmAbi, module, input.packed, input.zipLen, input.nowMs, runs, SEED_LEN);
  const torjs = [];
  for (let run = 0; run < runs; run += 1) {
    const out = spawnSync(process.execPath, [fileURLToPath(import.meta.url), "--child", bundle, archive ?? ""], {
      encoding: "utf8",
      maxBuffer: 1 << 24,
    });
    if (out.status !== 0) throw new Error(`tor-js run ${run} failed: ${out.stderr}`);
    torjs.push(JSON.parse(out.stdout.trim().split("\n").pop()));
  }
  return summarize("node", ours, torjs);
}

async function browser(bundle, input, module, runs) {
  const files = {
    "/wasm_abi.js": [readFileSync(WASM_ABI), "text/javascript"],
    "/ours.wasm": [module, "application/wasm"],
    "/tor-js.js": [readFileSync(bundle), "text/javascript"],
    "/bootstrap.zip.zst": [input.packed, "application/octet-stream"],
    "/": [Buffer.from('<!doctype html><meta charset="utf-8"><body>'), "text/html"],
  };
  const server = createServer((req, res) => {
    const file = files[req.url];
    res.writeHead(file ? 200 : 404, { "content-type": file?.[1] ?? "text/plain" });
    res.end(file?.[0]);
  });
  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  const base = `http://127.0.0.1:${server.address().port}/`;
  const chrome = await chromium.launch({ executablePath: process.env.CHROMIUM_PATH });
  const fresh = async () => {
    const page = await (await chrome.newContext()).newPage();
    await page.goto(base);
    return page;
  };
  const args = { zipLen: input.zipLen, nowMs: input.nowMs, runs, seedLen: SEED_LEN, marks: MARKS, timeoutMs: TORJS_TIMEOUT_MS };
  const oursPage = await fresh();
  const ours = await oursPage.evaluate(
    async ({ oursRunsSource, a }) => {
      const { WasmAbi: WasmAbiClass } = await import("/wasm_abi.js");
      const module = new Uint8Array(await (await fetch("/ours.wasm")).arrayBuffer());
      const packed = new Uint8Array(await (await fetch("/bootstrap.zip.zst")).arrayBuffer());
      const run = new Function(`return (${oursRunsSource})`)();
      return run(WasmAbiClass, module, packed, a.zipLen, a.nowMs, a.runs, a.seedLen);
    },
    { oursRunsSource: oursRuns.toString(), a: args },
  );
  await oursPage.context().close();
  const torjs = [];
  for (let run = 0; run < runs; run += 1) {
    const page = await fresh();
    torjs.push(
      await page.evaluate(
        async ({ torjsSource, a }) => {
          const packed = new Uint8Array(await (await fetch("/bootstrap.zip.zst")).arrayBuffer());
          const source = await (await fetch("/tor-js.js")).text();
          const once = new Function(`return (${torjsSource})`)();
          return once(source, packed, a.nowMs, a.marks, a.timeoutMs);
        },
        { torjsSource: torjsOnce.toString(), a: args },
      ),
    );
    await page.context().close();
  }
  await chrome.close();
  server.close();
  return summarize("chromium", ours, torjs);
}

async function main(argv) {
  if (argv[0] === "--child") return child(argv.slice(1));
  const [bundle, archive, runsArg] = argv;
  if (!bundle) throw new Error("usage: node test/tor-js.mjs <anon-rpc-worker.js> [bootstrap.zip.zst] [runs]");
  const runs = Number(runsArg ?? 7);
  const input = load(archive);
  const module = new Uint8Array(readFileSync(process.env.WASM ?? `${HERE}../build/anon_rpc_tor_wasm.wasm`));
  console.log(JSON.stringify(node(bundle, archive, input, module, runs)));
  console.log(JSON.stringify(await browser(bundle, input, module, runs)));
}

await main(process.argv.slice(2));
