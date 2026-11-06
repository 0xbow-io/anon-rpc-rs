// End-to-end test of the prototype against a REAL kps peer.
//
// Pipeline:
//   1. build the bundles
//   2. compute the worker bundle's keccak hash and ABI-encode a mock specifier
//      (workerHash() / workerResolvers()) so the §4 path runs for real
//   3. start in-process kps peers (this repository's patched @kpstreams/server,
//      see kps-peer.mjs) and format their ip:port:certhash addresses
//   4. serve the page + dist assets + a /hello passthrough endpoint
//   5. drive headless Chromium and Firefox: instantiate AnonRpcWorker, await
//      ready, exercise a plain-fetch passthrough AND a kps-routed echo, assert
//      results
//
// Run: npm run test:e2e

import { spawn } from "node:child_process";
import { readFile } from "node:fs/promises";
import { createServer } from "node:http";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { networkInterfaces } from "node:os";
import { fileURLToPath } from "node:url";
import { chromium, firefox } from "playwright";
import { build as esbuild } from "esbuild";
import { startBundlePeer, startEchoPeer } from "./kps-peer.mjs";
import { listFromEnv, privateFirefoxAppData } from "./runner-env.mjs";

// BROWSERS (default "chromium,firefox") is comma-separated.
const BROWSERS = listFromEnv("BROWSERS", "chromium,firefox");
// The KPS peers' address: this machine's first external IPv4 address, else
// loopback. Firefox leaves the loopback interface out of ICE gathering (on
// macOS whatever its prefs say), so it can only reach a peer on an interface
// it gathers from.
const PEER_IP =
  Object.values(networkInterfaces())
    .flat()
    .find((i) => i.family === "IPv4" && !i.internal)?.address ?? "127.0.0.1";
privateFirefoxAppData();

const HERE = fileURLToPath(new URL(".", import.meta.url));
const ROOT = fileURLToPath(new URL("..", import.meta.url));

const cleanups = [];
const cleanup = () => cleanups.splice(0).reverse().forEach((fn) => { try { fn(); } catch {} });
process.on("exit", cleanup);
process.on("SIGINT", () => { cleanup(); process.exit(1); });

function fail(msg) {
  console.error(`\n❌ ${msg}`);
  cleanup();
  process.exit(1);
}

/* --- minimal ABI encoders matching src/host/specifier.ts decoders --- */

const enc = new TextEncoder();
const toHex = (b) => [...b].map((x) => x.toString(16).padStart(2, "0")).join("");
const selector = (sig) => "0x" + toHex(keccak_256(enc.encode(sig))).slice(0, 8);

function pad32(b) {
  const out = new Uint8Array(Math.ceil(b.length / 32) * 32 || 32);
  out.set(b);
  return out;
}
function word(n) {
  const out = new Uint8Array(32);
  for (let i = 31; i >= 0 && n > 0; i--) { out[i] = n & 0xff; n = Math.floor(n / 256); }
  return out;
}
function concat(arrs) {
  const total = arrs.reduce((s, a) => s + a.length, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const a of arrs) { out.set(a, off); off += a.length; }
  return out;
}
// Encode `string[]` as a single dynamic return value (head offset = 0x20).
function encodeStringArray(strings) {
  const items = strings.map((s) => enc.encode(s));
  const len = word(items.length);
  const heads = [];
  const tails = [];
  let tailOffset = items.length * 32;
  for (const item of items) {
    heads.push(word(tailOffset));
    const tail = concat([word(item.length), pad32(item)]);
    tails.push(tail);
    tailOffset += tail.length;
  }
  const array = concat([len, ...heads, ...tails]);
  return concat([word(0x20), array]);
}

// Three workers under test, each with its own mock specifier address:
// the capability-exercising test worker, the minimal template, and the
// template again resolved over a kps resolver (§4.1–4.2).
const TEST_ADDR = "0xabc0000000000000000000000000000000000001";
const PT_ADDR = "0xabc0000000000000000000000000000000000002";
const PT_KPS_ADDR = "0xabc0000000000000000000000000000000000003";
const PT_KPS_BAD_ADDR = "0xabc0000000000000000000000000000000000004";
const PT_KPS_GZ_ADDR = "0xabc0000000000000000000000000000000000005";
const FAIL_ADDR = "0xabc0000000000000000000000000000000000006";

// A worker that refuses to become ready (§7 signalFailed) — plain source, no
// build: its bytes are the hash-pinned artifact like any other bundle. The
// trailing signalReady() must be ignored (failure is final).
const failingWorkerBytes = new TextEncoder().encode(
  `anonRpcWorker.signalFailed({ code: "e2e-refuse", message: "deliberately failing" });
anonRpcWorker.signalReady();
`,
);

async function main() {
  // 1. build all workspaces
  await run("npm", ["run", "build"], { cwd: ROOT });

  // 2. hash both worker bundles for their mock specifiers
  const testWorkerBytes = new Uint8Array(await readFile(`${ROOT}test-worker/dist/test-worker.js`));
  const ptWorkerBytes = new Uint8Array(
    await readFile(`${ROOT}passthrough-worker/dist/passthrough-worker.js`),
  );

  // 3. kps echo server + a kps bundle server speaking the §4.2 GET exchange
  // A browser dials WebRTC only, so the peers serve QUIC only where it loads.
  const echoPeer = await startEchoPeer({
    ip: PEER_IP,
    certPath: `${HERE}.tmp-kps.cert`,
    keyPath: `${HERE}.tmp-kps.key`,
    quic: "if-available",
  });
  cleanups.push(() => void echoPeer.close());
  const kpsAddr = echoPeer.addr;
  console.log(`kps echo server: ${kpsAddr}`);
  const bundlePeer = await startBundlePeer(ptWorkerBytes, {
    ip: PEER_IP,
    certPath: `${HERE}.tmp-kps-bundle.cert`,
    keyPath: `${HERE}.tmp-kps-bundle.key`,
    quic: "if-available",
  });
  cleanups.push(() => void bundlePeer.close());
  const { addr: kpsBundleAddr, requests: kpsBundleRequests } = bundlePeer;
  console.log(`kps bundle server: ${kpsBundleAddr}`);

  // 4. http server
  const { origin, ethCallMap, port } = await startHttpServer({
    testWorkerBytes,
    ptWorkerBytes,
    kpsBundleAddr,
  });
  console.log(`http server: ${origin}`);

  // 5. drive each browser over the same servers
  for (const browserName of BROWSERS) {
    console.log(`\n${browserName}`);
    // The bundle server's request log is per browser.
    kpsBundleRequests.length = 0;
    const browser = await launch(browserName);
    cleanups.push(() => browser.close());
    const page = await browser.newPage();
    page.on("console", (m) => console.log(`  [page:${m.type()}] ${m.text()}`));
    page.on("pageerror", (e) => console.log(`  [page:error] ${e.message}`));

    await page.goto(`${origin}/`);
    await page.waitForFunction(() => "AnonRpcWorker" in window, null, { timeout: 5000 });

    const evalCfg = {
      ethCallMap, // nested: address -> selector -> return data
      testAddress: TEST_ADDR,
      ptAddress: PT_ADDR,
      failAddress: FAIL_ADDR,
      kpsAddr,
      origin,
    };

    const result = await page.evaluate(
      async (cfg) => {
        const provider = {
          request: async ({ method, params }) => {
            if (method !== "eth_call") throw new Error(`unexpected method ${method}`);
            const sel = params[0].data.slice(0, 10);
            const ret = cfg.ethCallMap[params[0].to]?.[sel];
            if (!ret) throw new Error(`no mock eth_call for ${params[0].to} ${sel}`);
            return ret;
          },
        };
        const w = new window.AnonRpcWorker({
          address: cfg.testAddress,
          // §7.1: delivered to the worker as anonRpcWorker.config (a §9.4 plain
          // value — the nested array must survive the two postMessage hops).
          config: { network: "e2e", retries: 3, tags: ["a", "b"] },
          preExisting: { rpcProvider: provider },
        });
        await w.ready;

        // §13.1: the worker logged "test-worker starting" at its very first
        // instruction, long before this line asked for it. Retention is what
        // makes that entry still be here — a push-based sink would have had
        // nobody to push it to.
        const takeLog = (ms = 5000) =>
          Promise.race([
            w.acceptLog().catch((e) => ({ level: "!", args: [String(e?.message ?? e)] })),
            new Promise((r) => setTimeout(() => r(null), ms)),
          ]);
        const firstLogRaw = await takeLog();
        const firstLog = firstLogRaw && { level: firstLogRaw.level, args: firstLogRaw.args.map(String) };

        const sandbox = document.querySelector("iframe")?.getAttribute("sandbox");

        const r1 = await w.fetch(`${cfg.origin}/hello`);
        const passthrough = await r1.text();
        const configEcho = r1.headers.get("x-anon-rpc-config");

        // §9.1: init entries the spec does not model are forwarded, not dropped.
        const rFwd = await w.fetch(`${cfg.origin}/hello`, {
          anonOptions: { isolationKey: "account-1" },
          custom: { bytes: new Uint8Array([7, 8]), n: null },
          // A signal takes a different path through the worker runtime; the
          // forwarded entries must survive it too.
          signal: new AbortController().signal,
        });
        const fwdOptions = rFwd.headers.get("x-anon-rpc-anon-options");
        const fwdCustom = rFwd.headers.get("x-anon-rpc-custom");
        const fwdRefused = await w
          .fetch(`${cfg.origin}/hello`, { anonOptions: { isolationKey: new Date() } })
          .then(() => "resolved", (e) => e.name);

        const payload = "ping-over-real-kps-" + "x".repeat(100);
        // x-kps-via: dial → the worker uses kps.dial + an explicit connection
        // and reports conn.remoteAddress back (§10.1). The stream-body call
        // below keeps the kps.openStream sugar path covered.
        const r2 = await w.fetch("https://kps-echo.invalid/", {
          method: "POST",
          body: payload,
          headers: { "x-kps-addr": cfg.kpsAddr, "x-kps-via": "dial" },
        });
        const echoed = await r2.text();
        const kpsRemote = r2.headers.get("x-kps-remote");

        // Request-object input: method/headers/body must be honored, not
        // silently downgraded to a bare GET.
        const r3 = await w.fetch(
          new Request(`${cfg.origin}/echo`, { method: "POST", body: "via-request-object" }),
        );
        const echoedReq = await r3.text();

        // A ReadableStream body crosses the boundary intact.
        const r4 = await w.fetch("https://kps-echo.invalid/", {
          method: "POST",
          headers: { "x-kps-addr": cfg.kpsAddr },
          body: new Blob(["stream-body-via-kps"]).stream(),
        });
        const echoedStream = await r4.text();

        // A pre-aborted fetch rejects with AbortError and must not disturb the
        // call queue for subsequent fetches.
        let abortName = "";
        try {
          await w.fetch(`${cfg.origin}/hello`, { signal: AbortSignal.abort() });
        } catch (e) {
          abortName = e?.name ?? String(e);
        }
        const r5 = await w.fetch(`${cfg.origin}/hello`);
        const afterAbort = await r5.text();
        // §11 storage demo: the worker persists a call counter and reports it.
        const callCount = r5.headers.get("x-anon-rpc-call-count");

        w.close();

        // The minimal template worker works standalone under its own specifier.
        const pt = new window.AnonRpcWorker({
          address: cfg.ptAddress,
          preExisting: { rpcProvider: provider },
        });
        await pt.ready;
        const rp = await pt.fetch(`${cfg.origin}/hello`);
        const ptBody = await rp.text();
        const ptCountHeader = rp.headers.get("x-anon-rpc-call-count");
        pt.close();

        // §7 signalFailed: ready rejects with the structured reason; the
        // worker's follow-up signalReady() is ignored (failure is final).
        const failing = new window.AnonRpcWorker({
          address: cfg.failAddress,
          preExisting: { rpcProvider: provider },
        });
        let signalFailedError = null;
        try {
          await failing.ready;
        } catch (e) {
          signalFailedError = { name: e?.name, code: e?.code, message: e?.message };
        }
        failing.close();

        // A multi-argument entry, to show args cross as a LIST rather than a
        // pre-joined string: the worker logs ("routing over kps to", addr).
        let kpsLog = null;
        for (let i = 0; i < 20 && !kpsLog; i++) {
          const e = await takeLog(2000);
          if (!e) break;
          if (e.args.length > 1) kpsLog = { level: e.level, args: e.args.map(String) };
        }

        return {
          firstLog, kpsLog,
          sandbox, passthrough, echoed, sentPayload: payload, kpsRemote,
          echoedReq, echoedStream, abortName, afterAbort, callCount, configEcho,
          fwdOptions, fwdCustom, fwdRefused,
          ptBody, ptCountHeader, signalFailedError,
        };
      },
      evalCfg,
    );

    // A page keeps each verified bundle by workerHash while it lives, and the
    // minimal template above already verified the bytes these specifiers pin.
    // Each §4.2 boot starts on a fresh page, so it resolves its bundle.
    const bootOnFreshPage = async (address) => {
      await page.reload();
      await page.waitForFunction(() => "AnonRpcWorker" in window, null, { timeout: 5000 });
      return page.evaluate(
        async (cfg) => {
          const provider = {
            request: async ({ method, params }) => {
              if (method !== "eth_call") throw new Error(`unexpected method ${method}`);
              const ret = cfg.ethCallMap[params[0].to]?.[params[0].data.slice(0, 10)];
              if (!ret) throw new Error("no mock eth_call");
              return ret;
            },
          };
          const w = new window.AnonRpcWorker({
            address: cfg.address,
            preExisting: { rpcProvider: provider },
          });
          try {
            await w.ready;
            const r = await w.fetch(`${cfg.origin}/hello`);
            return { body: await r.text() };
          } catch (e) {
            return { error: String(e?.message ?? e) };
          } finally {
            w.close();
          }
        },
        { ethCallMap, origin, address },
      );
    };
    // §4.1–4.2 gauntlet: unrecognized entry + every kps failure mode fall
    // through, and the final pinned-bytes resolver boots the worker.
    const ptKps = await bootOnFreshPage(PT_KPS_ADDR);
    // Only failing kps resolvers: ready must reject (with the per-resolver
    // diagnostics), not hang.
    const ptKpsBad = await bootOnFreshPage(PT_KPS_BAD_ADDR);
    // §4.2 content coding: bundle served as Content-Encoding: gzip.
    const ptKpsGz = await bootOnFreshPage(PT_KPS_GZ_ADDR);

    // assertions
    check("iframe sandbox is allow-scripts only (§6)", result.sandbox, "allow-scripts");
    check(
      "acceptLog delivers a line logged before anyone was listening (§13.1)",
      JSON.stringify(result.firstLog),
      JSON.stringify({ level: "info", args: ["test-worker starting"] }),
    );
    check(
      "log args cross as a list, with the level intact (§13.1)",
      JSON.stringify(result.kpsLog?.args?.[0]) + "/" + result.kpsLog?.level,
      JSON.stringify("routing over kps to") + "/debug",
    );
    check("plain fetch passthrough body", result.passthrough, `hello from ${origin}`);
    check(
      "init config delivered to the worker (§7.1)",
      result.configEcho,
      '{"network":"e2e","retries":3,"tags":["a","b"]}',
    );
    check(
      "anonOptions forwarded to the worker (§9.1, §9.3)",
      result.fwdOptions,
      '{"isolationKey":"account-1"}',
    );
    check(
      "custom init entry forwarded, bytes intact (§9.1, §9.4)",
      result.fwdCustom,
      '{"n":null,"bytes":"u8:7,8"}',
    );
    check("a non-plain forwarded entry rejects the fetch with TypeError (§9.1)", result.fwdRefused, "TypeError");
    check("kps-routed echo round-trips bytes", result.echoed, result.sentPayload);
    // Dial side: remoteAddress is the dialed endpoint (SPEC §10.1, KPS 0.2.x).
    check(
      "worker observes conn.remoteAddress (§10.1)",
      result.kpsRemote,
      kpsAddr.split(":").slice(0, 2).join(":"),
    );
    check("Request-object POST body honored (§5)", result.echoedReq, "via-request-object");
    check("ReadableStream body crosses the boundary", result.echoedStream, "stream-body-via-kps");
    check("pre-aborted fetch rejects with AbortError", result.abortName, "AbortError");
    check("fetch after an aborted fetch still works (§8 no-drop)", result.afterAbort, `hello from ${origin}`);
    // 6 calls were delivered above (the aborted one was withdrawn, never seen).
    check("worker-persisted call counter (§11 storage)", result.callCount, "6");
    check("minimal passthrough-worker template serves fetch", result.ptBody, `hello from ${origin}`);
    check("minimal template adds no extra headers", result.ptCountHeader, null);
    check(
      "bundle resolved over a kps resolver, unrecognized entry ignored (§4.1–4.2)",
      ptKps.body ?? ptKps.error,
      `hello from ${origin}`,
    );
    // The real @kpstreams/server saw each failure-mode route, in resolver-list
    // order, before the pinned bytes were accepted (§4.2 fall-through) — plus
    // the negative boot's lone /missing.js attempt.
    check(
      "every §4.2 failure mode was attempted in order against the kps server",
      kpsBundleRequests.join(" "),
      "/missing.js /redirect.js /chunked.js /tampered.js /badcoding.js /w.js /missing.js /gzip.js",
    );
    if (!/no resolver yielded bytes matching workerHash/.test(ptKpsBad.error ?? "")) {
      fail(`kps-only failing resolvers: expected a diagnostic boot rejection, got: ${ptKpsBad.error ?? `a booted worker`}`);
    }
    console.log("  ✓ boot rejects with diagnostics when every kps resolver fails");
    check(
      "gzip-encoded bundle advertised, decoded, and verified (§4.2)",
      ptKpsGz.body ?? ptKpsGz.error,
      `hello from ${origin}`,
    );
    check(
      "signalFailed rejects ready with the structured reason; late signalReady ignored (§7)",
      JSON.stringify(result.signalFailedError),
      JSON.stringify({ name: "WorkerFailedError", code: "e2e-refuse", message: "deliberately failing" }),
    );

    // Reload the page and start a fresh worker: the counter must continue —
    // this is what proves the store is IndexedDB, not per-page memory.
    await page.reload();
    await page.waitForFunction(() => "AnonRpcWorker" in window, null, { timeout: 5000 });
    const afterReload = await page.evaluate(async (cfg) => {
      const provider = {
        request: async ({ method, params }) => {
          if (method !== "eth_call") throw new Error(`unexpected method ${method}`);
          const ret = cfg.ethCallMap[params[0].to]?.[params[0].data.slice(0, 10)];
          if (!ret) throw new Error("no mock eth_call");
          return ret;
        },
      };
      const w = new window.AnonRpcWorker({
        address: cfg.testAddress,
        preExisting: { rpcProvider: provider },
      });
      await w.ready;
      const r = await w.fetch(`${cfg.origin}/hello`);
      const callCount = r.headers.get("x-anon-rpc-call-count");
      const configEcho = r.headers.get("x-anon-rpc-config");
      w.close();
      return { callCount, configEcho };
    }, evalCfg);
    check("storage persists across page reloads (IndexedDB, §11)", afterReload.callCount, "7");
    // This worker was constructed WITHOUT config: §7.1 requires undefined.
    check("absent config surfaces as undefined (§7.1)", afterReload.configEcho, null);

    await browser.close();
  }

  console.log(`\n✅ all e2e assertions passed (${BROWSERS.join(", ")})`);
  cleanup();
  process.exit(0);

  /* helpers bound to closure */

  async function startHttpServer({ testWorkerBytes, ptWorkerBytes, kpsBundleAddr }) {
    // The page has no bundler, so bundle the PUBLISHED entry (dist/host.js,
    // deps external) against node_modules here — exercising exactly what a
    // consumer's bundler would resolve.
    const bundled = await esbuild({
      entryPoints: [`${ROOT}browser-harness/dist/host.js`],
      bundle: true,
      format: "esm",
      platform: "browser",
      target: "es2022",
      write: false,
      logLevel: "warning",
    });
    const hostBundle = bundled.outputFiles[0].contents;
    const page = await readFile(`${HERE}page.html`);

    const server = createServer(async (req, res) => {
      const url = req.url.split("?")[0];
      if (req.method === "OPTIONS") return send(res, 204, "text/plain", "");
      if (url === "/") return send(res, 200, "text/html", page);
      if (url === "/dist/host.js") return send(res, 200, "text/javascript", hostBundle);
      if (url === "/dist/test-worker.js") return send(res, 200, "text/javascript", testWorkerBytes);
      if (url === "/dist/passthrough-worker.js") return send(res, 200, "text/javascript", ptWorkerBytes);
      if (url === "/dist/failing-worker.js") return send(res, 200, "text/javascript", failingWorkerBytes);
      if (url === "/hello") return send(res, 200, "text/plain", `hello from ${originRef.value}`);
      if (url === "/echo" && req.method === "POST") {
        const chunks = [];
        req.on("data", (c) => chunks.push(c));
        req.on("end", () => send(res, 200, "application/octet-stream", Buffer.concat(chunks)));
        return;
      }
      send(res, 404, "text/plain", "not found");
    });
    await new Promise((r) => server.listen(0, "127.0.0.1", r));
    cleanups.push(() => server.close());
    const port = server.address().port;
    const origin = `http://127.0.0.1:${port}`;
    originRef.value = origin;

    // One mock specifier per worker: address -> selector -> ABI return data.
    const specifier = (bytes, url) => ({
      [selector("workerHash()")]: "0x" + toHex(keccak_256(bytes)),
      [selector("workerResolvers()")]: "0x" + toHex(encodeStringArray([url])),
    });
    const ethCallMap = {
      [TEST_ADDR]: specifier(testWorkerBytes, `${origin}/dist/test-worker.js`),
      [PT_ADDR]: specifier(ptWorkerBytes, `${origin}/dist/passthrough-worker.js`),
      // §4.1–4.2 gauntlet: an unrecognized entry kind, then every kps failure
      // mode (404, redirect, forbidden Transfer-Encoding, tampered bytes) —
      // each must fail that resolver WITHOUT failing the boot — and finally
      // the pinned bytes. Order is asserted via the server's request log.
      [PT_KPS_ADDR]: {
        [selector("workerHash()")]: "0x" + toHex(keccak_256(ptWorkerBytes)),
        [selector("workerResolvers()")]:
          "0x" + toHex(encodeStringArray([
            "future-scheme:opaque-thing",
            `kps:${kpsBundleAddr}/missing.js`,
            `kps:${kpsBundleAddr}/redirect.js`,
            `kps:${kpsBundleAddr}/chunked.js`,
            `kps:${kpsBundleAddr}/tampered.js`,
            `kps:${kpsBundleAddr}/badcoding.js`,
            `kps:${kpsBundleAddr}/w.js`,
          ])),
      },
      // Only failing kps resolvers: the boot itself must reject.
      [PT_KPS_BAD_ADDR]: {
        [selector("workerHash()")]: "0x" + toHex(keccak_256(ptWorkerBytes)),
        [selector("workerResolvers()")]:
          "0x" + toHex(encodeStringArray([`kps:${kpsBundleAddr}/missing.js`])),
      },
      // §7 signalFailed: the worker deliberately refuses readiness.
      [FAIL_ADDR]: specifier(failingWorkerBytes, `${origin}/dist/failing-worker.js`),
      // §4.2 content coding: the bundle arrives gzipped and is decoded before
      // the hash check (the route 500s unless gzip was advertised).
      [PT_KPS_GZ_ADDR]: {
        [selector("workerHash()")]: "0x" + toHex(keccak_256(ptWorkerBytes)),
        [selector("workerResolvers()")]:
          "0x" + toHex(encodeStringArray([`kps:${kpsBundleAddr}/gzip.js`])),
      },
    };
    return { origin, ethCallMap, port };
  }
}

const originRef = { value: "" };

/** A headless browser whose WebRTC reaches the KPS peers at PEER_IP. */
function launch(name) {
  if (name === "chromium") {
    return chromium.launch({
      args: [
        "--no-sandbox",
        "--disable-features=WebRtcHideLocalIpsWithMdns",
        "--force-webrtc-ip-handling-policy=default",
      ],
    });
  }
  if (name === "firefox") {
    // Host candidates as addresses rather than mDNS names, as Chromium's flags
    // above arrange.
    return firefox.launch({ firefoxUserPrefs: { "media.peerconnection.ice.obfuscate_host_addresses": false } });
  }
  throw new Error(`unknown browser ${name}`);
}

function check(label, actual, expected) {
  if (actual !== expected) fail(`${label}\n   expected: ${JSON.stringify(expected)}\n   actual:   ${JSON.stringify(actual)}`);
  console.log(`  ✓ ${label}`);
}

function send(res, status, type, body) {
  // The worker fetches /hello from a null origin (sandboxed iframe), so the
  // response must be CORS-readable or it would come back opaque. Every call
  // carries an empty user-agent (SPEC §9.1), which Firefox and Safari send
  // only after a preflight that allows it.
  res.writeHead(status, {
    "content-type": type,
    "access-control-allow-origin": "*",
    "access-control-allow-headers": "*",
  });
  res.end(body);
}

function run(cmd, args, opts) {
  return new Promise((resolve, reject) => {
    const p = spawn(cmd, args, { stdio: "inherit", ...opts });
    p.on("exit", (code) => (code === 0 ? resolve() : reject(new Error(`${cmd} exited ${code}`))));
  });
}

main().catch((e) => fail(e.stack || String(e)));
