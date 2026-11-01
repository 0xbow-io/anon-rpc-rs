// The worker's lifecycle in a real browser, against the built dist/host.js:
// what close() and a fatal failure leave behind in the page and on the
// network. The unit suite (lifecycle.test.ts) pins each await of the boot with
// fakes; this checks the resources the fakes can only stand in for: iframes in
// the document, a Web Worker still running code, a download still open, and
// storage that outlasts the worker.
//
// Run: npm run test:browser (after npm run build). BROWSERS picks the engines,
// comma-separated, default "chromium"; "firefox" needs Playwright's Firefox
// (npx playwright install firefox). An engine that is not installed fails the
// run rather than being skipped, so a green run means every listed engine ran.

import { createServer } from "node:http";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { keccak_256 } from "@noble/hashes/sha3.js";
import * as playwright from "playwright";
import { listFromEnv, privateFirefoxAppData } from "../../test/runner-env.mjs";

const HERE = fileURLToPath(new URL(".", import.meta.url));
const HOST = fileURLToPath(new URL("../dist/host.js", import.meta.url));

privateFirefoxAppData();
const BROWSERS = listFromEnv("BROWSERS", "chromium");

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

// Each bundle pings the server while it runs, so "is the worker still
// executing" is a count the server can read rather than a guess.
const pinger = (id) => `
  setInterval(() => fetch(PING + "?w=${id}").catch(() => {}), 25);
`;
const BUNDLES = {
  // Answers calls; the positive control. A call to /fields is answered with
  // the forwarded entries (§9.1) it arrived with, bytes as arrays.
  serve: `${pinger("serve")}
    anonRpcWorker.signalReady();
    const named = ["method", "headers", "body", "redirect", "signal"];
    const fields = (init) => JSON.stringify(Object.fromEntries(Object.entries(init || {})
      .filter(([k]) => !named.includes(k))
      .map(([k, v]) => [k, v instanceof Uint8Array ? Array.from(v) : v])));
    (async () => {
      for (;;) {
        const call = await anonRpcWorker.acceptCall();
        const text = new URL(call.url).pathname === "/fields" ? fields(call.requestInit) : "pong";
        call.respond({ status: 200, headers: [["content-type", "text/plain"]], body: new TextEncoder().encode(text) });
      }
    })();`,
  // Streams one chunk of each response body and never ends it, pinging when
  // the body is cancelled; logs bytes nested inside an object and an array,
  // then an array with a non-function own "map" beside a graph of 2^40 paths
  // and an object whose own "__proto__" key refers to itself.
  trickle: `anonRpcWorker.signalReady();
    anonRpcWorker.log.info("nested", { key: new Uint8Array(4) }, [new Uint8Array(2)]);
    const odd = [new Uint8Array(3)];
    odd.map = "x";
    let shared = [new Uint8Array(1)];
    for (let i = 0; i < 40; i++) shared = [shared, shared];
    const proto = {};
    Object.defineProperty(proto, "__proto__", { value: proto, enumerable: true });
    anonRpcWorker.log.info("shared", odd, shared, proto);
    (async () => {
      for (;;) {
        const call = await anonRpcWorker.acceptCall();
        const body = new ReadableStream({
          start: (c) => c.enqueue(new TextEncoder().encode("first")),
          cancel: () => fetch(PING + "?w=trickle-cancel").catch(() => {}),
        });
        call.respond({ status: 200, headers: [], body });
      }
    })();`,
  // Streams each response body as 64 MiB in 64 KiB chunks: enough garbage for
  // the collector to run while the body is still being read.
  bulk: `anonRpcWorker.signalReady();
    (async () => {
      for (;;) {
        const call = await anonRpcWorker.acceptCall();
        let sent = 0;
        const body = new ReadableStream({
          pull(c) {
            if (sent === 1024) return c.close();
            const chunk = new Uint8Array(65536);
            chunk[0] = sent++ & 0xff;
            c.enqueue(chunk);
          },
        });
        call.respond({ status: 200, headers: [], body });
      }
    })();`,
  // Stores keys for a call to /write?n=, and for any other call lists them and
  // reads each back in turn, as tor-js loads its directory, answering
  // "<keys read> <values that match>".
  store: `anonRpcWorker.signalReady();
    const { storage } = anonRpcWorker;
    const key = (i) => "dir:" + String(i).padStart(5, "0");
    (async () => {
      for (;;) {
        const call = await anonRpcWorker.acceptCall();
        const url = new URL(call.url);
        let out;
        if (url.pathname === "/write") {
          const n = Number(url.searchParams.get("n"));
          await Promise.all(Array.from({ length: n }, (_, i) => storage.set(key(i), new TextEncoder().encode("v" + i))));
          out = "wrote " + n;
        } else {
          let read = 0, match = 0;
          for await (const k of storage.list({ prefix: "dir:" })) {
            const v = new TextDecoder().decode(await storage.get(k));
            read++;
            if (v === "v" + Number(k.slice(4))) match++;
          }
          out = read + " " + match;
        }
        call.respond({ status: 200, headers: [], body: new TextEncoder().encode(out) });
      }
    })();`,
  // Answers /set/<v> by storing <v> under "k" and /delete by deleting it,
  // then every path with the value of "k", or "none".
  kv: `anonRpcWorker.signalReady();
    const { storage } = anonRpcWorker;
    (async () => {
      for (;;) {
        const call = await anonRpcWorker.acceptCall();
        const [, op, v] = new URL(call.url).pathname.split("/");
        if (op === "set") await storage.set("k", new TextEncoder().encode(v));
        if (op === "delete") await storage.delete("k");
        const b = await storage.get("k");
        call.respond({ status: 200, headers: [], body: new TextEncoder().encode(b ? new TextDecoder().decode(b) : "none") });
      }
    })();`,
  // Reports failure, then keeps running: what a harness must not allow.
  fails: `${pinger("fails")}
    setTimeout(() => anonRpcWorker.signalFailed({ code: "E_GAVE_UP", message: "gave up" }), 100);`,
  // Throws an uncaught error from a timer after starting to run.
  throws: `${pinger("throws")}
    anonRpcWorker.signalReady();
    setTimeout(() => { throw new Error("boom"); }, 50);`,
};

/* --- the server ----------------------------------------------------------- */

function startServer(origin) {
  const state = { pings: new Map(), requests: [], aborted: new Set(), held: new Map() };
  const bundleBytes = (name) => enc.encode(BUNDLES[name].replaceAll("PING", JSON.stringify(`${origin()}/ping`)));
  const server = createServer((req, res) => {
    const url = new URL(req.url, "http://x");
    const cors = { "access-control-allow-origin": "*" };
    state.requests.push(url.pathname + url.search);
    if (url.pathname === "/") {
      res.writeHead(200, { "content-type": "text/html" });
      return res.end('<!doctype html><meta charset="utf-8"><body><script type="module" src="/host.js"></script>');
    }
    if (url.pathname === "/host.js") {
      res.writeHead(200, { "content-type": "text/javascript" });
      return res.end(state.hostBundle);
    }
    // A bootstrap page whose script never runs, so it never says iframe-ready.
    if (url.pathname === "/silent.html") {
      res.writeHead(200, { "content-type": "text/html" });
      return res.end("<!doctype html><title>silent</title>");
    }
    if (url.pathname === "/ping") {
      const w = url.searchParams.get("w");
      state.pings.set(w, (state.pings.get(w) ?? 0) + 1);
      res.writeHead(204, cors);
      return res.end();
    }
    const m = url.pathname.match(/^\/bundle\/(\w+)(?:\/(\w+))?$/);
    if (m) {
      const [, name, hold] = m;
      const bytes = bundleBytes(name);
      // The connection closing before the response finished is the client
      // abandoning the download.
      res.on("close", () => {
        if (!res.writableFinished) state.aborted.add(url.pathname);
      });
      if (hold === "response") {
        // Headers and body held back until released.
        state.held.set(url.pathname, () => {
          if (res.destroyed) return;
          res.writeHead(200, { ...cors, "content-type": "text/javascript" });
          res.end(bytes);
        });
        return;
      }
      res.writeHead(200, { ...cors, "content-type": "text/javascript", "content-length": bytes.length });
      if (hold === "body") {
        res.write(bytes.subarray(0, 4));
        state.held.set(url.pathname, () => res.destroyed || res.end(bytes.subarray(4)));
        return;
      }
      return res.end(bytes);
    }
    res.writeHead(404, cors);
    res.end();
  });
  return { server, state, bundleBytes };
}

/* --- the run ---------------------------------------------------------------- */

let failures = 0;
const ok = (m) => console.log(`  ✓ ${m}`);
const bad = (m) => {
  failures++;
  console.error(`  ✗ ${m}`);
};
const check = (cond, m) => (cond ? ok(m) : bad(m));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function until(fn, what, ms = 5000) {
  const t0 = Date.now();
  while (!(await fn())) {
    if (Date.now() - t0 > ms) throw new Error(`timed out waiting for ${what}`);
    await sleep(20);
  }
}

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

let base = "";
const { server, state, bundleBytes } = startServer(() => base);
state.hostBundle = hostBundle;
await new Promise((r) => server.listen(0, "127.0.0.1", r));
base = `http://127.0.0.1:${server.address().port}`;

/** A specifier for `bundle`, served from `path`: what the page's provider answers. */
function specifier(name, path) {
  return {
    hash: "0x" + hex(keccak_256(bundleBytes(name))),
    resolvers: encodeStringArray([`${base}${path}`, `${base}/bundle/serve`]),
  };
}

// Constructs a worker in the page under `key`, answering the §4 reads from `spec`.
async function start(page, key, spec, extra = {}) {
  await page.evaluate(
    ({ key, spec, extra }) => {
      const sel = "0x3898587d"; // workerHash()
      window.workers ??= {};
      window.outcomes ??= {};
      const w = new window.AnonRpcWorker({
        address: "0x000000000000000000000000000000000000c105",
        preExisting: {
          rpcProvider: { request: async ({ params }) => (params[0].data === sel ? spec.hash : spec.resolvers) },
        },
        ...extra,
      });
      window.workers[key] = w;
      w.ready.then(
        () => (window.outcomes[key] = "ready"),
        (e) => (window.outcomes[key] = `rejected: ${e.message}`),
      );
    },
    { key, spec, extra },
  );
}
const frames = (page) => page.evaluate(() => document.querySelectorAll("iframe").length);
const outcome = (page, key) => page.evaluate((key) => window.outcomes?.[key], key);
const close = (page, key) => page.evaluate((key) => window.workers[key].close(), key);
const pings = (id) => state.pings.get(id) ?? 0;

/** Runs one scenario in a fresh page, so a leak in one cannot mask another. */
async function scenario(browser, label, fn) {
  const page = await browser.newPage();
  // The "throws" bundle's error is expected; anything else is not.
  page.on("pageerror", (e) => /boom/.test(e.message) || bad(`${label}: page error: ${e.message}`));
  try {
    await page.goto(base + "/");
    await page.waitForFunction(() => typeof window.AnonRpcWorker === "function");
    await fn(page);
  } catch (e) {
    bad(`${label}: ${e.message}`);
  } finally {
    await page.close();
  }
}

for (const name of BROWSERS) {
  console.log(`\n${name}`);
  const browser = await playwright[name].launch();
  try {
    // Positive control: a worker that boots, answers, and stops on close().
    await scenario(browser, "positive control", async (page) => {
      state.pings.clear();
      await start(page, "serve", specifier("serve", "/bundle/serve"));
      await until(async () => (await outcome(page, "serve")) === "ready", "the serve worker to be ready");
      const body = await page.evaluate(async () => (await window.workers.serve.fetch("https://rpc.example/")).text());
      check(body === "pong", "a booted worker answers a call (positive control)");
      const fields = await page.evaluate(async () =>
        (
          await window.workers.serve.fetch("https://rpc.example/fields", {
            method: "POST",
            body: "x",
            mode: "cors",
            credentials: "include",
            anonOptions: { isolationKey: "account-1" },
            bytes: new Uint8Array([1, 2]),
            nested: { a: [null, true, 3] },
          })
        ).text(),
      );
      check(
        fields ===
          JSON.stringify({
            mode: "cors",
            credentials: "include",
            anonOptions: { isolationKey: "account-1" },
            bytes: [1, 2],
            nested: { a: [null, true, 3] },
          }),
        `every entry §9.1 does not model reaches the worker (got ${fields})`,
      );
      const refused = await page.evaluate(async () =>
        window.workers.serve.fetch("https://rpc.example/fields", { fn: () => 1 }).then(
          () => "resolved",
          (e) => e.name,
        ),
      );
      check(refused === "TypeError", `an entry that is not a plain value rejects the fetch (got ${refused})`);
      await until(() => pings("serve") > 0, "the serve worker to ping");
      await close(page, "serve");
      check((await frames(page)) === 0, "close() removes the iframe");
      await sleep(150);
      const atClose = pings("serve");
      await sleep(400);
      check(pings("serve") <= atClose, "close() stops the worker's code (no pings after close)");
    });

    // Closed while the bundle response, then the body, is held by the server.
    for (const hold of ["response", "body"]) {
      await scenario(browser, `close during the bundle ${hold}`, async (page) => {
        const path = `/bundle/serve/${hold}`;
        state.held.delete(path);
        state.aborted.delete(path);
        await start(page, hold, specifier("serve", path));
        await until(() => state.held.has(path), `the ${hold} to be requested`);
        const fallbacks = state.requests.filter((r) => r === "/bundle/serve").length;
        await close(page, hold);
        check((await outcome(page, hold)) === "rejected: worker closed", `close during the bundle ${hold}: ready rejects`);
        await until(() => state.aborted.has(path), `the ${hold} download to be aborted`, 2000).then(
          () => ok(`close during the bundle ${hold}: the download is aborted on the wire`),
          () => bad(`close during the bundle ${hold}: the download is still open`),
        );
        state.held.get(path)();
        await sleep(300);
        check((await frames(page)) === 0, `close during the bundle ${hold}: no iframe is created afterwards`);
        check(
          state.requests.filter((r) => r === "/bundle/serve").length === fallbacks,
          `close during the bundle ${hold}: the next resolver is not tried`,
        );
      });
    }

    // Closed while the iframe has not said iframe-ready.
    await scenario(browser, "close during the iframe-ready wait", async (page) => {
      await start(page, "silent", specifier("serve", "/bundle/serve"), { iframeUrl: "/silent.html" });
      await until(async () => (await frames(page)) === 1, "the silent iframe to be appended");
      await close(page, "silent");
      check((await frames(page)) === 0, "close during the iframe-ready wait removes the iframe");
      check((await outcome(page, "silent")) === "rejected: worker closed", "close during the iframe-ready wait: ready rejects");
    });

    // Left alone, a bootstrap that never runs fails ready rather than hanging.
    await scenario(browser, "an iframe whose bootstrap never runs", async (page) => {
      await start(page, "mute", specifier("serve", "/bundle/serve"), { iframeUrl: "/silent.html" });
      await until(
        async () => /bootstrap did not run/.test(await outcome(page, "mute")),
        "ready to reject for the silent iframe",
        10_000,
      );
      check(true, "an iframe whose bootstrap never runs fails ready");
      check((await frames(page)) === 0, "an iframe whose bootstrap never runs is removed");
    });

    // A streamed body still arriving ends with its call: the caller's abort
    // and close() both reach it after the response headers.
    for (const end of ["abort", "close"]) {
      await scenario(browser, `body ${end}`, async (page) => {
        state.pings.delete("trickle-cancel");
        await start(page, "trickle", specifier("trickle", "/bundle/trickle"));
        await until(async () => (await outcome(page, "trickle")) === "ready", "the trickle worker to be ready");
        const got = await page.evaluate(async (end) => {
          const ac = new AbortController();
          const res = await window.workers.trickle.fetch("https://rpc.example/", { signal: ac.signal });
          const reader = res.body.getReader();
          const first = new TextDecoder().decode((await reader.read()).value);
          if (end === "abort") ac.abort();
          else window.workers.trickle.close();
          const next = await Promise.race([
            reader.read().then(
              () => "read",
              (e) => `errored: ${e.name === "AbortError" ? "AbortError" : e.message}`,
            ),
            new Promise((r) => setTimeout(() => r("pending"), 2000)),
          ]);
          return { first, next };
        }, end);
        check(got.first === "first", `body ${end}: the first chunk arrives`);
        const want = end === "abort" ? "errored: AbortError" : "errored: worker closed";
        check(got.next === want, `body ${end}: the body errors (${got.next})`);
        if (end === "abort") {
          await until(() => pings("trickle-cancel") > 0, "the worker's body to be cancelled");
          check(true, "body abort: the worker's body stream is cancelled");
        }
      });
    }

    // A body read through the relay arrives whole and in order while the
    // collector runs, so nothing in use is released under it.
    await scenario(browser, "large body", async (page) => {
      await start(page, "bulk", specifier("bulk", "/bundle/bulk"));
      await until(async () => (await outcome(page, "bulk")) === "ready", "the bulk worker to be ready");
      const got = await page.evaluate(async () => {
        const reader = (await window.workers.bulk.fetch("https://rpc.example/")).body.getReader();
        let bytes = 0;
        let chunks = 0;
        let inOrder = true;
        for (;;) {
          const { done, value } = await reader.read();
          if (done) break;
          // Each chunk is 64 KiB unless the platform splits them; the first
          // byte of each chunk the worker sent counts them off.
          if (bytes % 65536 === 0) inOrder &&= value[0] === (chunks++ & 0xff);
          bytes += value.byteLength;
        }
        return { bytes, inOrder };
      });
      check(got.bytes === 64 * 1024 * 1024 && got.inOrder, `large body: 64 MiB arrive in order (${got.bytes} bytes)`);
    });

    // Stored keys outlast the worker, and a worker that reads back what it
    // listed, one get at a time, does so in a few transactions.
    await scenario(browser, "stored keys", async (page) => {
      const n = 3000;
      await page.evaluate(() => {
        window.transactions = 0;
        const open = IDBDatabase.prototype.transaction;
        IDBDatabase.prototype.transaction = function (...args) {
          if (this.name === "anon-rpc-harness") window.transactions++;
          return open.apply(this, args);
        };
      });
      const call = (key, url) => page.evaluate(async ({ key, url }) => (await window.workers[key].fetch(url)).text(), { key, url });
      const transactions = () => page.evaluate(() => window.transactions);
      await start(page, "first", specifier("store", "/bundle/store"));
      await until(async () => (await outcome(page, "first")) === "ready", "the first store worker to be ready");
      check((await call("first", `https://rpc.example/write?n=${n}`)) === `wrote ${n}`, `stored keys: a worker stores ${n} keys`);
      const writes = await transactions();
      // Firefox commits fast enough that writes arriving one message at a time
      // land in a few dozen smaller batches; one per key is what this rules out.
      check(writes <= n / 20, `stored keys: ${n} concurrent writes take ${writes} transactions`);
      await close(page, "first");
      await start(page, "second", specifier("store", "/bundle/store"));
      await until(async () => (await outcome(page, "second")) === "ready", "the second store worker to be ready");
      const got = await call("second", "https://rpc.example/read");
      check(got === `${n} ${n}`, `stored keys: a new worker reads back every key it listed (${got})`);
      const reads = (await transactions()) - writes;
      check(reads <= n / 20, `stored keys: reading ${n} listed keys in turn takes ${reads} transactions`);
    });

    // Bytes are described at any depth on the console.
    await scenario(browser, "nested log bytes", async (page) => {
      const lines = [];
      page.on("console", async (m) => {
        if (!m.text().startsWith("[worker]")) return;
        const args = m.args();
        // The graph and the __proto__ key are checked by the line arriving at all.
        const shown = (await args[1].jsonValue()) === "shared" ? args.slice(0, 3) : args;
        lines.push(JSON.stringify(await Promise.all(shown.map((a) => a.jsonValue()))));
      });
      await start(page, "trickle", specifier("trickle", "/bundle/trickle"));
      await until(() => lines.length > 1, "the worker's log lines");
      check(
        lines[0] === JSON.stringify(["[worker]", "nested", { key: "<4 bytes>" }, ["<2 bytes>"]]),
        `nested bytes are described (${lines[0]})`,
      );
      check(
        lines[1] === JSON.stringify(["[worker]", "shared", ["<3 bytes>"]]),
        `an odd array, a shared graph and a __proto__ key are described (${lines[1]})`,
      );
    });

    // Fatal failures tear the sandbox down without a close().
    for (const [id, want] of [
      ["fails", "rejected: gave up"],
      ["throws", "ready"],
    ]) {
      await scenario(browser, id, async (page) => {
        state.pings.delete(id);
        await start(page, id, specifier(id, `/bundle/${id}`));
        await until(() => pings(id) > 0, `the ${id} worker to ping`);
        await until(async () => (await outcome(page, id)) === want, `the ${id} worker's ready to settle`);
        if (id === "throws") {
          // ready resolved; the uncaught error then fails the worker.
          await until(
            () =>
              page.evaluate(async () =>
                window.workers.throws.fetch("https://rpc.example/").then(
                  () => false,
                  (e) => /boom/.test(e.message),
                ),
              ),
            "fetch to fail with the uncaught error",
          );
        }
        await sleep(150);
        check((await frames(page)) === 0, `${id}: the failed worker's iframe is removed`);
        const after = pings(id);
        await sleep(400);
        check(pings(id) <= after, `${id}: the failed worker's code no longer runs`);
      });
    }

    // §11: of two workers on one namespace in two pages of one origin, the
    // one holding the storage lock writes, and the other keeps its writes and
    // deletions to itself.
    const context = await browser.newContext();
    try {
      const pages = [await context.newPage(), await context.newPage()];
      const begin = async (page) => {
        await start(page, "kv", specifier("kv", "/bundle/kv"));
        await until(async () => (await outcome(page, "kv")) === "ready", "the kv worker to be ready");
      };
      for (const page of pages) {
        page.on("pageerror", (e) => bad(`private overlay: page error: ${e.message}`));
        await page.goto(base + "/");
        await page.waitForFunction(() => typeof window.AnonRpcWorker === "function");
      }
      const ask = (page, path) =>
        page.evaluate(async (path) => (await window.workers.kv.fetch("https://rpc.example" + path)).text(), path);
      const [first, second] = pages;
      await begin(first);
      check((await ask(first, "/set/a")) === "a", "private overlay: the first worker stores a value");
      await begin(second);
      check((await ask(second, "/get")) === "a", "private overlay: the second worker reads the stored value");
      check((await ask(second, "/set/b")) === "b", "private overlay: the second worker reads its own write");
      check((await ask(first, "/get")) === "a", "private overlay: the second worker's write leaves the store unchanged");
      check((await ask(second, "/delete")) === "none", "private overlay: the second worker reads its own deletion");
      check((await ask(first, "/get")) === "a", "private overlay: the second worker's deletion leaves the store unchanged");
      await close(first, "kv");
      await close(second, "kv");
      await begin(second);
      check((await ask(second, "/set/c")) === "c", "private overlay: a later worker stores a value");
      await close(second, "kv");
      await begin(first);
      check((await ask(first, "/get")) === "c", "private overlay: the lock passes on once its holder closes");
    } catch (e) {
      bad(`private overlay: ${e.message}`);
    } finally {
      await context.close();
    }
  } finally {
    await browser.close();
  }
}

server.close();
if (failures) {
  console.error(`\n❌ ${failures} lifecycle check(s) failed`);
  process.exit(1);
}
console.log(`\n✅ browser lifecycle checks passed (${BROWSERS.join(", ")})`);
