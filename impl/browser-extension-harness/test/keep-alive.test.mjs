// The page-mode keepalive (src/page/keep-alive.ts) against a fake extension
// API and mocked timers: an extension API call at least every 10 s while work
// is held, including a run of calls each shorter than that, and none once
// nothing is held.

import { mock, test } from "node:test";
import assert from "node:assert/strict";
import { build } from "esbuild";
import { writeFile } from "node:fs/promises";
import { rmSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const HERE = dirname(fileURLToPath(import.meta.url));
const out = await build({
  entryPoints: [resolve(HERE, "../src/page/keep-alive.ts")],
  bundle: true,
  format: "esm",
  platform: "browser",
  target: "es2022",
  write: false,
  logLevel: "warning",
});
const tmp = resolve(HERE, ".keep-alive.built.mjs");
await writeFile(tmp, out.outputFiles[0].text);
process.on("exit", () => rmSync(tmp, { force: true }));
const { whileHeld } = await import(tmp);

function deferred() {
  let resolve;
  const promise = new Promise((r) => (resolve = r));
  return { promise, resolve };
}

test("touches at least every 10 s while work is held, and not after", async () => {
  mock.timers.enable({ apis: ["setInterval", "Date"], now: 1_000_000 });
  let touches = 0;
  globalThis.chrome = { runtime: { getPlatformInfo: async () => void touches++ } };
  try {
    // One long piece of work: a touch when it starts, then one per 10 s.
    const long = deferred();
    const held = whileHeld(long.promise);
    assert.equal(touches, 1);
    mock.timers.tick(25_000);
    assert.equal(touches, 3);
    long.resolve();
    await held;

    // Calls of 4 s each, back to back: still a touch at least every 10 s.
    const start = touches;
    for (let i = 0; i < 10; i++) {
      const call = deferred();
      const pending = whileHeld(call.promise);
      mock.timers.tick(4_000);
      call.resolve();
      await pending;
    }
    assert.ok(touches - start >= 4, `${touches - start} touches in 40 s of short calls`);

    // Nothing held: no more touches.
    const idle = touches;
    mock.timers.tick(60_000);
    assert.equal(touches, idle);
  } finally {
    delete globalThis.chrome;
    mock.timers.reset();
  }
});
