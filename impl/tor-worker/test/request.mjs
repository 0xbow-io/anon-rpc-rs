// Checks what the glue makes of a call before the module takes it (src/request.ts): its method, body,
// headers and redirect mode. Run: node test/request.mjs.

import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const { outputFiles } = await build({
  entryPoints: [fileURLToPath(new URL("../src/request.ts", import.meta.url))],
  bundle: true,
  format: "esm",
  write: false,
});
const { REQUEST_BODY_LEN_MAX, collect, encodeHeaders, methodOf, refusesRedirect } = await import(
  `data:text/javascript;base64,${Buffer.from(outputFiles[0].contents).toString("base64")}`
);

assert.deepEqual([methodOf(), methodOf("post"), methodOf("PATCH"), methodOf("patch")], ["GET", "POST", "PATCH", "patch"]);

for (const status of [301, 302, 303, 307, 308]) {
  assert.ok(refusesRedirect("error", status), `refuses a ${status}`);
  for (const mode of [undefined, "follow", "manual"]) assert.ok(!refusesRedirect(mode, status), `returns a ${status}`);
}
for (const status of [200, 300, 304, 404]) assert.ok(!refusesRedirect("error", status), `returns a ${status}`);

assert.deepEqual([...encodeHeaders([["a", "bc"]])], [1, 0, 97, 2, 0, 0, 0, 98, 99]);
assert.equal(encodeHeaders([["n".repeat(0xffff), ""]]).length, 6 + 0xffff);
assert.throws(() => encodeHeaders([["n".repeat(0x10000), ""]]), { code: "too-large" });

const streamOf = (...parts) => new ReadableStream({ start: (c) => (parts.forEach((part) => c.enqueue(part)), c.close()) });
assert.deepEqual([...(await collect(streamOf(new Uint8Array([1]), new Uint8Array([2, 3]))))], [1, 2, 3]);
await assert.rejects(collect(new Uint8Array(REQUEST_BODY_LEN_MAX + 1)), { code: "too-large" });
await assert.rejects(collect(streamOf(new Uint8Array(REQUEST_BODY_LEN_MAX), new Uint8Array(1))), { code: "too-large" });

// A body that never ends: an abort before or during the read ends the read and cancels the body.
for (const early of [true, false]) {
  const caller = new AbortController();
  let cancelled;
  const body = new ReadableStream({ cancel: (reason) => void (cancelled = reason) });
  if (early) caller.abort("stop");
  const read = collect(body, caller.signal);
  if (!early) setTimeout(() => caller.abort("stop"), 5);
  let timer;
  const late = new Promise((_, reject) => (timer = setTimeout(() => reject(new Error("the read outlived its call")), 2_000)));
  await Promise.race([read, late]);
  clearTimeout(timer);
  assert.equal(cancelled, "stop");
}
console.log("request: ok");
