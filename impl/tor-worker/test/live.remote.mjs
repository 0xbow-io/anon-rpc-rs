// The live gate for a browser that Playwright doesn't drive: Safari on the iOS
// Simulator, Chrome on an Android emulator, or any other browser that can load
// a page from this machine. It serves the same page, bundle and specifier
// answers as live.browser.mjs, waits for a browser to open /run.html, and reads
// the result back from the page's POST to /result.
//
// Needs the bundle (./build.sh), the harness (npm run build -w
// browser-harness) and the network. Run: node test/live.remote.mjs, then open
// the printed URL in the browser. PORT picks the port (default 8790). ORIGIN is
// the origin the browser loads the page from, which also names where it
// fetches the bundle: http://127.0.0.1:PORT on the iOS Simulator, or
// http://localhost:PORT on an emulator after `adb reverse tcp:PORT tcp:PORT`.
// GATEWAY names the gateway as the browser reaches it; RPC another endpoint.

import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { fileURLToPath } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { build as esbuild } from "esbuild";

const HERE = fileURLToPath(new URL(".", import.meta.url));
const IMPL = fileURLToPath(new URL("../../", import.meta.url));
const PORT = Number(process.env.PORT ?? 8790);
const ORIGIN = process.env.ORIGIN ?? `http://127.0.0.1:${PORT}`;
const GATEWAY = process.env.GATEWAY;
const RPC = process.env.RPC ?? "https://ethereum-rpc.publicnode.com";
const SPECIFIER = "0xabc0000000000000000000000000000000000008";
const MAINNET = "0x1";
const WAIT_MS = 600_000;
const READY_TIMEOUT_MS = 180_000;
const CALL_TIMEOUT_MS = 120_000;
const RESULT_BYTES_MAX = 1 << 20;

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

// Runs in the browser: the same boot and three calls as live.browser.mjs.
async function run(cfg) {
  const provider = { request: async ({ params }) => cfg.calls[params[0].data.slice(0, 10)] };
  const started = performance.now();
  const worker = new window.AnonRpcWorker({ address: cfg.address, config: { gateways: [cfg.gateway] }, preExisting: { rpcProvider: provider } });
  const logs = [];
  const reading = (async () => {
    for (;;) {
      const entry = await worker.acceptLog().catch(() => null);
      if (!entry) return;
      logs.push(`${Math.round(performance.now() - started)} ${entry.level} ${entry.args.join(" ")}`);
    }
  })();
  const outcome = await Promise.race([
    worker.ready.then(() => ({ ready: true }), (e) => ({ code: e?.code, message: e?.message })),
    new Promise((resolve) => setTimeout(() => resolve({ timeout: true }), cfg.readyMs)),
  ]);
  const readyMs = performance.now() - started;
  const ask = async (init) => {
    const asked = performance.now();
    const answer = await Promise.race([
      worker
        .fetch(cfg.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }), ...init })
        .then(async (r) => ({ status: r.status, result: JSON.parse(await r.text()).result }), (e) => ({ code: e?.code, torKind: e?.torKind, message: e?.message })),
      new Promise((resolve) => setTimeout(() => resolve({ timeout: true }), cfg.callMs)),
    ]);
    return { ...answer, ms: Math.round(performance.now() - asked) };
  };
  const answers = outcome.ready ? [await ask({}), await ask({}), await ask({ anonOptions: { isolationKey: "live-gate" } })] : [];
  worker.close();
  await Promise.race([reading, new Promise((r) => setTimeout(r, 500))]);
  return { agent: navigator.userAgent, outcome, readyMs, answers, logs };
}

async function main() {
  if (GATEWAY === undefined) throw new Error("GATEWAY names the gateway as the browser reaches it");
  const bundle = await readFile(`${HERE}../dist/anon-rpc-tor-worker.js`);
  const host = (await esbuild({ entryPoints: [`${IMPL}browser-harness/dist/host.js`], bundle: true, format: "esm", platform: "browser", target: "es2022", write: false, logLevel: "warning" })).outputFiles[0].contents;
  const page = await readFile(`${IMPL}test/page.html`, "utf8");
  const calls = {
    [selector("workerHash()")]: `0x${hex(keccak_256(bundle))}`,
    [selector("workerResolvers()")]: `0x${hex(encodeString(`${ORIGIN}/tor-worker.js`))}`,
  };
  const cfg = { address: SPECIFIER, gateway: GATEWAY, calls, rpc: RPC, readyMs: READY_TIMEOUT_MS, callMs: CALL_TIMEOUT_MS };
  const auto = `const run = ${run.toString()};
for (let i = 0; i < 100 && !("AnonRpcWorker" in window); i += 1) await new Promise((r) => setTimeout(r, 50));
const result = await run(${JSON.stringify(cfg)}).catch((e) => ({ error: String(e?.stack ?? e) }));
document.body.textContent = JSON.stringify(result.outcome ?? result);
await fetch("/result", { method: "POST", body: JSON.stringify(result) });`;
  const files = {
    "/run.html": ["text/html", `${page}<script type="module" src="/auto.js"></script>`],
    "/auto.js": ["text/javascript", auto],
    "/dist/host.js": ["text/javascript", host],
    "/tor-worker.js": ["text/javascript", bundle],
  };
  let settle;
  const received = new Promise((resolve) => (settle = resolve));
  const server = createServer((req, res) => {
    if (req.method === "POST" && req.url === "/result") {
      const chunks = [];
      let length = 0;
      req.on("data", (chunk) => {
        length += chunk.length;
        if (length <= RESULT_BYTES_MAX) chunks.push(chunk);
      });
      req.on("end", () => {
        res.end("ok");
        settle(JSON.parse(Buffer.concat(chunks).toString("utf8")));
      });
      return;
    }
    const file = files[req.url.split("?")[0]];
    res.writeHead(file ? 200 : 404, { "content-type": file?.[0] ?? "text/plain" });
    res.end(file?.[1] ?? "not found");
  });
  await new Promise((resolve) => server.listen(PORT, "127.0.0.1", resolve));
  console.log(`open ${ORIGIN}/run.html`);
  let timer;
  const expired = new Promise((resolve) => (timer = setTimeout(() => resolve({ error: "no browser posted a result" }), WAIT_MS)));
  const result = await Promise.race([received, expired]);
  clearTimeout(timer);
  server.close();
  server.closeAllConnections();
  for (const line of result.logs ?? []) console.log(`  ${line}`);
  console.log(JSON.stringify({ agent: result.agent, error: result.error, outcome: result.outcome, readyMs: Math.round(result.readyMs ?? 0), answers: result.answers }));
  const answered = result.answers?.length === 3 && result.answers.every((a) => a.status === 200 && a.result === MAINNET);
  if (!result.outcome?.ready || !answered) process.exitCode = 1;
}

await main();
