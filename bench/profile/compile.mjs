// Compile and instantiate time of two wasm modules in headless Chromium, in a
// dedicated worker, each sample in a fresh browser so V8's in-process module
// cache stays cold. Modes:
//   bytes:     decode the base64 the bundle embeds (the bundle's own decoder),
//              then compile and instantiate with stub imports, sync and async.
//   streaming: compileStreaming over HTTP from a persistent profile; load 1 is
//              cold, loads 2.. reuse the profile (V8 code cache).
// usage: JSFLAGS="<V8 flags>" node compile.mjs <playwright dir> <samples> <name=path.wasm>...
// JSFLAGS is optional: --no-wasm-lazy-compilation compiles every function
// with Liftoff up front, and adding --no-liftoff compiles them with TurboFan.
import { createServer } from "node:http";
import { readFileSync, mkdtempSync, rmSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";

const [, , pw, samplesArg, ...pairs] = process.argv;
const { chromium } = await import(`${pw}/index.mjs`);
const SAMPLES = Number(samplesArg);
const modules = Object.fromEntries(pairs.map((p) => p.split("=")).map(([n, f]) => [n, readFileSync(f)]));

const WORKER = `
const stubs = (m) => {
  const imports = {};
  for (const i of WebAssembly.Module.imports(m)) {
    imports[i.module] ??= {};
    if (i.kind === "function") imports[i.module][i.name] = () => 0;
  }
  return imports;
};
const decodeAtob = (b64) => { const s = atob(b64); const b = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i); return b; };
onmessage = async ({ data }) => {
  const out = {};
  if (data.mode === "bytes") {
    const b64 = await (await fetch(data.url + ".b64")).text();
    let t = performance.now();
    const bytes = data.decoder === "fromBase64" && Uint8Array.fromBase64 ? Uint8Array.fromBase64(b64) : decodeAtob(b64);
    out.decode_ms = performance.now() - t;
    t = performance.now();
    if (data.api === "sync") {
      const m = new WebAssembly.Module(bytes);
      out.compile_ms = performance.now() - t; t = performance.now();
      new WebAssembly.Instance(m, stubs(m));
      out.instantiate_ms = performance.now() - t;
    } else {
      const m = await WebAssembly.compile(bytes);
      out.compile_ms = performance.now() - t; t = performance.now();
      await WebAssembly.instantiate(m, stubs(m));
      out.instantiate_ms = performance.now() - t;
    }
  } else {
    let t = performance.now();
    const m = await WebAssembly.compileStreaming(fetch(data.url));
    out.compile_ms = performance.now() - t; t = performance.now();
    await WebAssembly.instantiate(m, stubs(m));
    out.instantiate_ms = performance.now() - t;
  }
  postMessage(out);
};`;

const server = createServer((req, res) => {
  const h = { "cross-origin-opener-policy": "same-origin", "cross-origin-embedder-policy": "require-corp" };
  const name = req.url.slice(1).replace(/\.b64$/, "").replace(/\.wasm$/, "");
  if (req.url === "/w.js") return res.writeHead(200, { ...h, "content-type": "text/javascript" }).end(WORKER);
  if (req.url.endsWith(".b64")) return res.writeHead(200, { ...h, "content-type": "text/plain" }).end(modules[name].toString("base64"));
  if (req.url.endsWith(".wasm")) return res.writeHead(200, { ...h, "content-type": "application/wasm", "cache-control": "public, max-age=31536000, immutable" }).end(modules[name]);
  res.writeHead(200, { ...h, "content-type": "text/html" }).end("<!doctype html><body>");
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const base = `http://127.0.0.1:${server.address().port}/`;

async function once(profile, msg) {
  const ctx = await chromium.launchPersistentContext(profile, { headless: true, args: process.env.JSFLAGS ? [`--js-flags=${process.env.JSFLAGS}`] : [] });
  const page = ctx.pages()[0] ?? (await ctx.newPage());
  await page.goto(base);
  const out = await page.evaluate((msg) => new Promise((resolve) => {
    const w = new Worker("/w.js");
    w.onmessage = ({ data }) => resolve(data);
    w.postMessage(msg);
  }), msg);
  if (msg.settle_ms) await page.waitForTimeout(msg.settle_ms);
  await ctx.close();
  return out;
}

const results = [];
for (let s = 0; s < SAMPLES; s += 1) {
  for (const name of Object.keys(modules)) {
    for (const [api, decoder] of [["sync", "fromBase64"], ["async", "atob"]]) {
      const profile = mkdtempSync(join(tmpdir(), "wasm-compile-"));
      results.push({ name, mode: "bytes", api, decoder, ...(await once(profile, { mode: "bytes", api, decoder, url: `${base}${name}` })) });
      rmSync(profile, { recursive: true, force: true });
    }
    const profile = mkdtempSync(join(tmpdir(), "wasm-compile-"));
    for (let load = 1; load <= 3; load += 1) {
      results.push({ name, mode: "streaming", load, ...(await once(profile, { mode: "streaming", url: `${base}${name}.wasm`, settle_ms: 5000 })) });
    }
    rmSync(profile, { recursive: true, force: true });
  }
}
console.log(JSON.stringify(results));
server.close();
