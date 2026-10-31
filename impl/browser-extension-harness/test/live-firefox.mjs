// Live smoke test on Firefox: the published workers, booted from their onchain
// specifiers by this package's AnonRpcWorker in a temporary add-on's
// background page, carrying real calls. Not part of `npm test`: it needs the
// network, public RPCs, and the networks themselves.
//
// For each worker: a bootstrap RPC on the other chain is refused before any
// specifier read; the right one boots the worker; a mainnet call goes through
// it; and the address an echo service sees through it differs from this
// machine's. Then the first worker is kept open and polled every 5 s for
// 45 s (POLL_SECONDS), past Firefox's 30 s idle limit for an event page.
// tor-js uses the demonstration gateway from adopters.json5 unless
// TOR_GATEWAY names another.
//
// Run: npm run test:live (after npm run build), with FIREFOX_BIN and
// GECKODRIVER set as for the Firefox e2e. WORKERS (default "nym,nox,tor-js")
// is comma-separated.

import { build } from "esbuild";
import { createServer } from "node:http";
import { spawn } from "node:child_process";
import { cp, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { setTimeout as sleep } from "node:timers/promises";
import { listFromEnv, privateFirefoxAppData } from "../../test/runner-env.mjs";

const HERE = dirname(fileURLToPath(import.meta.url));
const PKG = resolve(HERE, "..");
const { FIREFOX_BIN, GECKODRIVER } = process.env;
if (!FIREFOX_BIN || !GECKODRIVER) {
  console.error("❌ set FIREFOX_BIN and GECKODRIVER to run the live Firefox test");
  process.exit(1);
}
privateFirefoxAppData();

const WORKERS = listFromEnv("WORKERS", "nym,nox,tor-js");
const RPC = { 1: "https://ethereum-rpc.publicnode.com", 11155111: "https://ethereum-sepolia-rpc.publicnode.com" };
const CHAIN = { passthrough: 1, "tor-js": 1, nym: 1, nox: 11155111 };
const ECHO = "https://api.ipify.org?format=json";
const BOOT_LIMIT_MS = 240_000;
// After the cases, the first worker is kept open and polled every 5 s for this
// long, past Firefox's idle limit (POLL_SECONDS=0 skips it).
const POLL_MS = Number(process.env.POLL_SECONDS ?? 45) * 1000;
// Firefox suspends an event page 30 s after its last extension event; the
// harness keeps the page loaded while a worker boots or awaits a response, and
// the run fails if the page reports "suspended". IDLE_TIMEOUT_MS overrides
// Firefox's limit.
const IDLE_TIMEOUT_MS = process.env.IDLE_TIMEOUT_MS && Number(process.env.IDLE_TIMEOUT_MS);

const adopters = await readFile(resolve(PKG, "../../adopters.json5"), "utf8");
const demoGateway = adopters.match(/gateways: \["([^"]+)"\]/)?.[1];
const gateway = process.env.TOR_GATEWAY ?? demoGateway;

const cases = WORKERS.map((id) => {
  const chain = CHAIN[id];
  if (!chain) throw new Error(`unknown worker ${id}`);
  return {
    id,
    bootstrap: RPC[chain],
    wrongBootstrap: RPC[chain === 1 ? 11155111 : 1],
    ...(id === "tor-js" ? { config: { gateways: [gateway] } } : {}),
  };
});
if (WORKERS.includes("tor-js")) {
  console.log(`  tor-js gateway: ${gateway}${process.env.TOR_GATEWAY ? "" : " (the demonstration gateway in adopters.json5)"}`);
}

let failures = 0;
const ok = (m) => console.log(`  ✓ ${m}`);
const bad = (m) => {
  failures++;
  console.error(`  ✗ ${m}`);
};
const cleanups = [];
const cleanup = async () => {
  for (const f of cleanups.splice(0).reverse()) {
    try {
      await f();
    } catch {
      /* best effort */
    }
  }
};

const direct = (await (await fetch(ECHO)).json()).ip;

/* --- the report server ------------------------------------------------------ */

const reports = {};
let suspendedAt;
const server = createServer((req, res) => {
  const cors = { "access-control-allow-origin": "*", "access-control-allow-methods": "POST, OPTIONS" };
  if (req.method === "OPTIONS") {
    res.writeHead(204, cors);
    return res.end();
  }
  if (process.env.VERBOSE) console.log(`    [server] ${req.method} ${req.url}`);
  let body = "";
  req.on("data", (d) => (body += d));
  req.on("end", () => {
    if (req.url === "/report/progress") {
      const { id, what, at } = JSON.parse(body);
      console.log(`    [${(at / 1000).toFixed(1)} s] ${id}: ${what}`);
      if (what === "suspended") suspendedAt = at;
    } else if (req.url.startsWith("/report/")) reports[req.url.slice("/report/".length)] = JSON.parse(body);
    res.writeHead(204, cors);
    res.end();
  });
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
cleanups.push(() => new Promise((r) => server.close(r)));
const ORIGIN = `http://127.0.0.1:${server.address().port}`;

/* --- assemble the extension ------------------------------------------------- */

const extDir = await mkdtemp(resolve(tmpdir(), "anon-rpc-ext-firefox-live-"));
cleanups.push(() => rm(extDir, { recursive: true, force: true }));
await cp(resolve(PKG, "dist/static/anon-rpc"), resolve(extDir, "anon-rpc"), { recursive: true });
await build({
  entryPoints: [resolve(HERE, "live-extension/background.ts")],
  outfile: resolve(extDir, "background.js"),
  bundle: true,
  format: "esm",
  platform: "browser",
  target: "es2022",
  logLevel: "warning",
  define: {
    __REPORT_ORIGIN__: JSON.stringify(ORIGIN),
    __CASES__: JSON.stringify(cases),
    __MAINNET__: JSON.stringify(RPC[1]),
    __ECHO__: JSON.stringify(ECHO),
    __BOOT_LIMIT_MS__: String(BOOT_LIMIT_MS),
    __POLL_MS__: String(POLL_MS),
  },
});
await cp(resolve(PKG, "example-firefox/background.html"), resolve(extDir, "background.html"));
const manifest = JSON.parse(await readFile(resolve(PKG, "example-firefox/manifest.json"), "utf8"));
manifest.name = "anon-rpc live test (Firefox)";
manifest.browser_specific_settings.gecko.id = "live@anon-rpc.test";
// The background page reads specifiers and bundles from public endpoints.
manifest.host_permissions = ["<all_urls>"];
await writeFile(resolve(extDir, "manifest.json"), JSON.stringify(manifest, null, 2));

/* --- run it ------------------------------------------------------------------ */

// Below 5060, the first port above 4444 that fetch refuses as a bad port.
const driverPort = 4444 + Math.floor(Math.random() * 600);
const driver = spawn(GECKODRIVER, ["--port", String(driverPort)], { stdio: "ignore" });
cleanups.push(() => driver.kill());

async function webdriver(method, route, body) {
  const res = await fetch(`http://127.0.0.1:${driverPort}${route}`, {
    method,
    headers: { "content-type": "application/json" },
    body: body && JSON.stringify(body),
  });
  const json = await res.json();
  if (json.value?.error) throw new Error(`${route}: ${json.value.error}: ${json.value.message}`);
  return json.value;
}
for (let i = 0; i < 50; i++) {
  try {
    await webdriver("GET", "/status");
    break;
  } catch {
    await sleep(200);
  }
}
const session = await webdriver("POST", "/session", {
  capabilities: {
    alwaysMatch: {
      "moz:firefoxOptions": {
        binary: FIREFOX_BIN,
        args: ["-headless"],
        ...(IDLE_TIMEOUT_MS ? { prefs: { "extensions.background.idle.timeout": IDLE_TIMEOUT_MS } } : {}),
      },
    },
  },
});
cleanups.push(() => webdriver("DELETE", `/session/${session.sessionId}`));
console.log(`  Firefox ${session.capabilities.browserVersion}`);
await webdriver("POST", `/session/${session.sessionId}/moz/addon/install`, { path: extDir, temporary: true });

for (let i = 0; i < 120 && !reports.started; i++) await sleep(250);
if (!reports.started) bad("the background page never started");
const limit = Date.now() + cases.length * (BOOT_LIMIT_MS + 30_000) + POLL_MS + BOOT_LIMIT_MS;
while (!reports.done && suspendedAt === undefined && Date.now() < limit) await sleep(500);
if (suspendedAt !== undefined) bad(`Firefox suspended the event page after ${(suspendedAt / 1000).toFixed(1)} s`);
else if (!reports.done) bad("the extension did not report every case in time");

/* --- results ----------------------------------------------------------------- */

for (const { id } of cases) {
  const r = reports[id];
  console.log(`\n  ${id}`);
  if (!r) {
    bad("no report");
    continue;
  }
  if (/^SpecifierChainError/.test(r.wrongChain) && r.wrongChainMethods.join() === "eth_chainId") {
    ok(`a bootstrap RPC on the other chain is refused before the specifier read (${r.wrongChain})`);
  } else bad(`wrong-chain bootstrap: ${r.wrongChain}, methods ${r.wrongChainMethods}`);
  if (r.error) bad(`boot or call failed: ${r.error}`);
  else {
    ok(`booted in ${(r.bootMs / 1000).toFixed(1)} s in the background page`);
    if (r.carriedChainId === "0x1") ok("carried an eth_chainId call to mainnet: 0x1");
    else bad(`mainnet call answered ${r.carriedChainId}`);
    if (r.egress && r.egress !== direct) ok("the echo service saw a different address than a direct request");
    else bad("the echo service saw this machine's own address");
    if (r.keyed) {
      const [first, ...others] = r.keyed;
      console.log(`  exits by key: ${r.keyed.join(", ")}; live-a again: ${r.reused}`);
      if (others.some((ip) => ip !== first)) ok(`calls under two isolation keys left from different exits (${r.keyed.length} keys)`);
      else bad(`every isolation key left from ${first}`);
      if (r.emptyKey !== "answered") ok(`an empty isolation key fails the call (${r.emptyKey})`);
      else bad("a call with an empty isolation key was answered");
      if (typeof r.exitFailure?.torKind === "string") {
        ok(`a call the exit could not connect carries torKind to the host (${r.exitFailure.code}, ${r.exitFailure.torKind})`);
      } else bad(`an exit failure reached the host without torKind: ${JSON.stringify(r.exitFailure)}`);
      if (/^\d/.test(r.rotated)) ok(`after the exit failure, a new key answered (${r.rotated})`);
      else bad(`a new key after the exit failure: ${r.rotated}`);
    }
  }
  if (r.framesAfterClose === 0) ok("close() removed the iframe");
  else bad(`${r.framesAfterClose} iframe(s) left after close()`);
}

if (POLL_MS > 0) {
  const r = reports.poll;
  console.log(`\n  polling ${cases[0].id} for ${POLL_MS / 1000} s`);
  // The point is the span: calls kept coming past Firefox's 30 s idle limit.
  if (r && !r.error && r.spanMs >= 30_000) {
    ok(`${r.calls} calls over ${(r.spanMs / 1000).toFixed(0)} s, 5 s apart, with the page still loaded`);
  } else bad(`polling: ${r ? (r.error ?? `${r.calls} calls over ${r.spanMs} ms`) : "no report"}`);
}

await cleanup();
if (failures) {
  console.error(`\n❌ live Firefox extension test: ${failures} check(s) failed`);
  process.exit(1);
}
console.log(`\n✅ live Firefox extension test passed (${WORKERS.join(", ")})`);
