// A specifier changed onchain reaches the next worker a page starts, through
// the provider object the page already holds. A local anvil chain holds the
// specifier, deployed and then repointed with `set-worker` by the
// anon-rpc-specifier CLI; real Chromium boots the workers against the built
// dist/host.js.
//
// Checks, in one page and one provider object throughout:
// - a worker started after the first one closed runs the bundle the
//   specifier pins now;
// - a ReplacingWorker whose worker failed starts its next worker from the
//   specifier as it is now.
//
// Run: npm run test:browser:anvil (after npm run build). Without anvil on
// PATH it says so and exits 0, or fails under CI, as the CLI's own anvil
// tests do.

import { spawn, spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { keccak_256 } from "@noble/hashes/sha3.js";
import * as playwright from "playwright";
import { listFromEnv } from "../../test/runner-env.mjs";

const HERE = fileURLToPath(new URL(".", import.meta.url));
const HOST = fileURLToPath(new URL("../dist/host.js", import.meta.url));
const MANIFEST = fileURLToPath(new URL("../../../Cargo.toml", import.meta.url));
const BROWSERS = listFromEnv("BROWSERS", "chromium");
// Anvil's first development account, which anvil funds.
const ANVIL_KEY = "0xac0974bec39a17e36ba4a6b4d238ff944bacb478cbed5efcae784d7bf4f2ff80";
const CHAIN_ID = 31337;

if (spawnSync("anvil", ["--version"]).error) {
  if (process.env.CI !== undefined) {
    console.error("anvil is required in CI");
    process.exit(1);
  }
  console.log("skipped: anvil is not on PATH");
  process.exit(0);
}

/* --- bundles: each answers every call with its name ------------------------ */

// `/fail` makes a worker report failure, so a ReplacingWorker retires it.
const bundle = (name) =>
  new TextEncoder().encode(`anonRpcWorker.signalReady();
(async () => {
  for (;;) {
    const call = await anonRpcWorker.acceptCall();
    if (new URL(call.url).pathname === "/fail") {
      anonRpcWorker.signalFailed({ code: "E_RETIRE", message: "asked to fail" });
      return;
    }
    call.respond({ status: 200, headers: [], body: new TextEncoder().encode(${JSON.stringify(name)}) });
  }
})();
`);
const BUNDLES = { a: bundle("a"), b: bundle("b"), c: bundle("c") };
const hashOf = (bytes) => "0x" + Buffer.from(keccak_256(bytes)).toString("hex");

/* --- processes and servers ------------------------------------------------- */

const cleanups = [];
const cleanup = () => cleanups.splice(0).reverse().forEach((fn) => { try { fn(); } catch {} });
process.on("exit", cleanup);

/** A port nothing listens on now, for anvil to take. */
async function freePort() {
  const probe = createServer();
  await new Promise((r) => probe.listen(0, "127.0.0.1", r));
  const { port } = probe.address();
  await new Promise((r) => probe.close(r));
  return port;
}

async function startAnvil() {
  const port = await freePort();
  const child = spawn("anvil", ["--port", String(port), "--silent"], { stdio: "ignore" });
  cleanups.push(() => child.kill());
  const url = `http://127.0.0.1:${port}`;
  for (let i = 0; i < 100; i++) {
    try {
      const r = await fetch(url, {
        method: "POST",
        headers: { "content-type": "application/json" },
        body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "eth_chainId", params: [] }),
      });
      if ((await r.json()).result === "0x" + CHAIN_ID.toString(16)) return url;
    } catch {}
    await new Promise((r) => setTimeout(r, 100));
  }
  throw new Error("anvil did not answer");
}

/** Serves the page, the host bundle and the worker bundles; counts bundle downloads. */
async function startServer(hostBundle) {
  const downloads = [];
  const server = createServer((req, res) => {
    const path = new URL(req.url, "http://x").pathname;
    const cors = { "access-control-allow-origin": "*" };
    if (path === "/") {
      res.writeHead(200, { "content-type": "text/html" });
      return res.end('<!doctype html><meta charset="utf-8"><body><script type="module" src="/host.js"></script>');
    }
    if (path === "/host.js") {
      res.writeHead(200, { "content-type": "text/javascript" });
      return res.end(hostBundle);
    }
    const name = path.match(/^\/bundle\/(\w)$/)?.[1];
    if (name && BUNDLES[name]) {
      downloads.push(name);
      res.writeHead(200, { ...cors, "content-type": "text/javascript" });
      return res.end(BUNDLES[name]);
    }
    res.writeHead(404, cors);
    res.end();
  });
  await new Promise((r) => server.listen(0, "127.0.0.1", r));
  cleanups.push(() => server.close());
  return { base: `http://127.0.0.1:${server.address().port}`, downloads };
}

/**
 * Runs the specifier CLI against anvil from an empty directory, so no .env is
 * read. Asynchronously: it checks the resolver this process serves.
 */
async function cli(rpcUrl, args) {
  const dir = mkdtempSync(join(tmpdir(), "anon-rpc-specifier-"));
  try {
    const argv = ["run", "-q", "--manifest-path", MANIFEST, "-p", "anon-rpc-specifier", "--", "--json", ...args];
    argv.push("--rpc-url", rpcUrl, "--chain-id", String(CHAIN_ID));
    const child = spawn("cargo", argv, { cwd: dir, env: { ...process.env, PRIVATE_KEY: ANVIL_KEY }, stdio: ["ignore", "pipe", "pipe"] });
    let stdout = "";
    let stderr = "";
    child.stdout.on("data", (d) => (stdout += d));
    child.stderr.on("data", (d) => (stderr += d));
    const status = await new Promise((r) => child.on("close", r));
    if (status !== 0) throw new Error(`anon-rpc-specifier ${args[0]} failed: ${stderr}${stdout}`);
    return JSON.parse(stdout);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** Points the specifier at bundle `name`, served by the test server; deploys it without an address. */
async function pin(rpcUrl, base, address, name) {
  const dir = mkdtempSync(join(tmpdir(), "anon-rpc-bundle-"));
  try {
    const file = join(dir, `${name}.js`);
    writeFileSync(file, BUNDLES[name]);
    const args = ["--bundle", file, "--resolver", `${base}/bundle/${name}`];
    return await cli(rpcUrl, address ? ["set-worker", address, ...args] : ["deploy", ...args]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/* --- the run ---------------------------------------------------------------- */

let failures = 0;
const check = (cond, m) => {
  if (cond) console.log(`  ✓ ${m}`);
  else {
    failures++;
    console.error(`  ✗ ${m}`);
  }
};

const rpcUrl = await startAnvil();
const hostBundle = (
  await build({
    stdin: {
      contents: `import { AnonRpcWorker, ReplacingWorker } from ${JSON.stringify(HOST)};
        Object.assign(window, { AnonRpcWorker, ReplacingWorker });`,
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
const { base, downloads } = await startServer(hostBundle);
const deployed = await pin(rpcUrl, base, undefined, "a");
const address = deployed.deployment?.address ?? deployed.address;
if (typeof address !== "string") throw new Error(`no address in ${JSON.stringify(deployed)}`);
check((deployed.deployment?.hash ?? deployed.hash) === hashOf(BUNDLES.a), "the specifier pins bundle a");

for (const name of BROWSERS) {
  console.log(`\n${name}`);
  const browser = await playwright[name].launch();
  cleanups.push(() => browser.close());
  const page = await browser.newPage();
  await page.goto(base + "/");
  await page.waitForFunction(() => typeof window.AnonRpcWorker === "function");
  // One provider object for the life of the page, as a host keeps its RPC client.
  await page.evaluate(
    ({ rpcUrl, address, chainId }) => {
      let id = 0;
      window.provider = {
        request: async ({ method, params = [] }) => {
          const r = await fetch(rpcUrl, {
            method: "POST",
            headers: { "content-type": "application/json" },
            body: JSON.stringify({ jsonrpc: "2.0", id: ++id, method, params }),
          });
          const reply = await r.json();
          if (reply.error) throw new Error(reply.error.message);
          return reply.result;
        },
      };
      window.init = { address, specifierChainId: chainId, preExisting: { rpcProvider: window.provider } };
      window.answer = async (worker, path = "/") => (await worker.fetch("https://rpc.example" + path)).text();
    },
    { rpcUrl, address, chainId: CHAIN_ID },
  );

  // Each engine starts from bundle a.
  if (name !== BROWSERS[0]) await pin(rpcUrl, base, address, "a");
  const first = await page.evaluate(async () => {
    const w = new window.AnonRpcWorker(window.init);
    await w.ready;
    const text = await window.answer(w);
    w.close();
    return text;
  });
  check(first === "a", `a worker runs the pinned bundle (${first})`);

  await pin(rpcUrl, base, address, "b");
  const second = await page.evaluate(async () => {
    const w = new window.AnonRpcWorker(window.init);
    await w.ready;
    const text = await window.answer(w);
    w.close();
    return text;
  });
  check(second === "b", `a worker started after set-worker runs the new bundle (${second})`);

  const before = await page.evaluate(async () => {
    window.replacing = new window.ReplacingWorker({ start: () => new window.AnonRpcWorker(window.init) });
    return (await window.replacing.fetch("https://rpc.example/")).text();
  });
  check(before === "b", `a replacing worker starts on the pinned bundle (${before})`);
  await pin(rpcUrl, base, address, "c");
  const after = await page.evaluate(async () => {
    await window.replacing.fetch("https://rpc.example/fail").catch(() => {});
    const text = await (await window.replacing.fetch("https://rpc.example/")).text();
    window.replacing.close();
    return text;
  });
  check(after === "c", `a replacing worker's next worker runs the bundle set since (${after})`);
  await browser.close();
}

console.log(`\nbundle downloads: ${downloads.join(", ")}`);
cleanup();
if (failures) {
  console.error(`\n${failures} check(s) failed`);
  process.exit(1);
}
console.log("\nall specifier-update checks passed");
