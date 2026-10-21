// The IndexedDB storage backend in a real browser: how operations that share
// a transaction behave. The unit suite runs the in-memory backend, since Node
// has no IndexedDB; the worker-level path (read-ahead over the capability
// port, and storage across a reboot) is in lifecycle.browser.mjs.
//
// Run: npm run test:browser. BROWSERS picks the engines, as there.

import { createServer } from "node:http";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import * as playwright from "playwright";
import { listFromEnv, privateFirefoxAppData } from "../../test/runner-env.mjs";

const SRC = fileURLToPath(new URL("../src/host/idb-storage.ts", import.meta.url));

privateFirefoxAppData();
const BROWSERS = listFromEnv("BROWSERS", "chromium");

const bundle = (
  await build({
    stdin: {
      contents: `import { openStorageBackend } from ${JSON.stringify(SRC)}; window.openStorageBackend = openStorageBackend;`,
      resolveDir: fileURLToPath(new URL(".", import.meta.url)),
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
  if (req.url === "/backend.js") {
    res.writeHead(200, { "content-type": "text/javascript" });
    return res.end(bundle);
  }
  res.writeHead(200, { "content-type": "text/html" });
  res.end('<!doctype html><meta charset="utf-8"><script type="module" src="/backend.js"></script>');
});
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const base = `http://127.0.0.1:${server.address().port}`;

let failures = 0;
const check = (cond, m) => {
  if (cond) console.log(`  ✓ ${m}`);
  else {
    failures++;
    console.error(`  ✗ ${m}`);
  }
};

// Each case runs in a fresh context, so it starts on an empty database. It
// returns [condition, message] pairs, evaluated in the page.
const CASES = {
  "operations issued together keep their order": async (s) => {
    const enc = (t) => new TextEncoder().encode(t);
    const dec = (b) => (b ? new TextDecoder().decode(b) : undefined);
    const A = "0xaaa";
    const [, afterSet, , afterDelete, has, , many] = await Promise.all([
      s.set(A, "k", enc("one")),
      s.get(A, "k"),
      s.delete(A, "k"),
      s.get(A, "k"),
      s.has(A, "k"),
      s.set(A, "m", enc("two")),
      s.getMany(A, ["m", "absent", "m"]),
    ]);
    return [
      [dec(afterSet) === "one", "a get after a set issued with it reads the set"],
      [afterDelete === undefined && has === false, "a get and has after a delete issued with them see it deleted"],
      [JSON.stringify(many.map(dec)) === JSON.stringify(["two", undefined, "two"]), "getMany answers in order, undefined when absent"],
    ];
  },
  "a listing or clear queued behind a transaction keeps its place": async (s) => {
    const enc = (t) => new TextEncoder().encode(t);
    const dec = (b) => (b ? new TextDecoder().decode(b) : undefined);
    const A = "0xaaa";
    await s.set(A, "k", enc("old"));
    // The first set runs alone; everything after it queues behind its transaction.
    const [, , afterClear, , listed, afterSet] = await Promise.all([
      s.set(A, "first", enc("x")),
      s.clear(A),
      s.get(A, "k"),
      s.set(A, "k", enc("new")),
      s.listKeys(A),
      s.get(A, "k"),
    ]);
    return [
      [afterClear === undefined, "a get after a clear sees the key cleared"],
      [JSON.stringify(listed) === JSON.stringify(["k"]), `a listing sees the set before it and nothing after (${listed})`],
      [dec(afterSet) === "new", "a set after a clear survives the clear"],
    ];
  },
  "a failing operation fails alone": async (s) => {
    const A = "0xaaa";
    const settled = await Promise.allSettled([
      s.set(A, "a", new Uint8Array([1])),
      // Not structured-cloneable: put throws DataCloneError for this one.
      s.set(A, "bad", () => {}),
      s.set(A, "b", new Uint8Array([2])),
    ]);
    const keys = await s.listKeys(A);
    return [
      [settled[1].status === "rejected" && settled[1].reason?.name === "DataCloneError", "the uncloneable value is rejected"],
      [settled[0].status === "fulfilled" && settled[2].status === "fulfilled", "the writes beside it succeed"],
      [JSON.stringify(keys) === JSON.stringify(["a", "b"]), "and are stored"],
    ];
  },
  "many operations share few transactions": async (s) => {
    let transactions = 0;
    const open = IDBDatabase.prototype.transaction;
    IDBDatabase.prototype.transaction = function (...args) {
      transactions++;
      return open.apply(this, args);
    };
    const A = "0xaaa";
    const n = 2000;
    const key = (i) => `dir:${String(i).padStart(5, "0")}`;
    await Promise.all(Array.from({ length: n }, (_, i) => s.set(A, key(i), new Uint8Array([i & 0xff]))));
    const writes = transactions;
    const values = await Promise.all(Array.from({ length: n }, (_, i) => s.get(A, key(i))));
    const reads = transactions - writes;
    IDBDatabase.prototype.transaction = open;
    return [
      [values.every((v, i) => v?.[0] === (i & 0xff)), `${n} concurrent writes read back`],
      [writes <= 4, `${n} concurrent writes take ${writes} transactions`],
      [reads <= 4, `${n} concurrent reads take ${reads} transactions`],
    ];
  },
  "close lets queued operations finish": async (s) => {
    const A = "0xaaa";
    const before = Promise.all([s.set(A, "k", new Uint8Array([7])), s.get(A, "k")]);
    s.close();
    const after = await s.get(A, "k").then(
      () => "resolved",
      (e) => e.name,
    );
    const [, got] = await before;
    return [
      [got?.[0] === 7, "operations issued before close() complete"],
      [after === "InvalidStateError", `an operation after close() is refused (${after})`],
    ];
  },
  "clear removes one prefix of one namespace": async (s) => {
    const A = "0xaaa";
    const B = "0xbbb";
    const one = new Uint8Array([1]);
    await Promise.all([s.set(A, "peers/1", one), s.set(A, "stats/n", one), s.set(B, "peers/1", one)]);
    const [, keysA, keysB] = await Promise.all([s.clear(A, "peers/"), s.listKeys(A), s.listKeys(B)]);
    return [
      [JSON.stringify(keysA) === JSON.stringify(["stats/n"]), "the prefix is cleared in its namespace"],
      [JSON.stringify(keysB) === JSON.stringify(["peers/1"]), "another namespace keeps its keys"],
    ];
  },
};

for (const name of BROWSERS) {
  console.log(`\n${name}`);
  const browser = await playwright[name].launch();
  try {
    for (const [label, fn] of Object.entries(CASES)) {
      const page = await browser.newPage();
      try {
        await page.goto(base + "/");
        await page.waitForFunction(() => typeof window.openStorageBackend === "function");
        const results = await page.evaluate(
          async (src) => (0, eval)(`(${src})`)(await window.openStorageBackend()),
          fn.toString(),
        );
        for (const [cond, m] of results) check(cond, `${label}: ${m}`);
      } catch (e) {
        check(false, `${label}: ${e.message}`);
      } finally {
        await page.close();
      }
    }
  } finally {
    await browser.close();
  }
}

server.close();
if (failures) {
  console.error(`\n❌ ${failures} storage check(s) failed`);
  process.exit(1);
}
console.log(`\n✅ browser storage checks passed (${BROWSERS.join(", ")})`);
