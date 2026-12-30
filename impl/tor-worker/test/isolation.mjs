// Checks which isolation keys the glue takes (src/isolation.ts): a key it can't act on is refused,
// never sent as a call without a key. Run: node test/isolation.mjs.

import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const { outputFiles } = await build({
  entryPoints: [fileURLToPath(new URL("../src/isolation.ts", import.meta.url))],
  bundle: true,
  format: "esm",
  write: false,
});
const { isolationKey } = await import(`data:text/javascript;base64,${Buffer.from(outputFiles[0].contents).toString("base64")}`);

const keyed = (key) => isolationKey({ anonOptions: { isolationKey: key } });

for (const init of [{}, { anonOptions: undefined }, { anonOptions: {} }, { anonOptions: { isolationKey: undefined } }, { anonOptions: { other: 1 } }]) {
  assert.deepEqual(isolationKey(init), { key: undefined }, `no key in ${JSON.stringify(init)}`);
}
for (const key of ["a", "k".repeat(256), "é".repeat(128), "\u{1F9C5}", "\uFEFFa", "\uFFFD"]) {
  assert.deepEqual(keyed(key), { key }, `takes ${JSON.stringify(key)}`);
}
for (const key of [null, 0, 1, true, false, [], ["a"], {}, new Uint8Array(4), new ArrayBuffer(4), "", "k".repeat(257), "é".repeat(129), "\uD800", "a\uDC00"]) {
  assert.ok(typeof keyed(key).refused === "string", `refuses ${JSON.stringify(key)}`);
}
for (const anonOptions of [null, "account-1", 1, ["account-1"], new Uint8Array(4), new ArrayBuffer(4)]) {
  assert.ok(typeof isolationKey({ anonOptions }).refused === "string", `refuses anonOptions ${JSON.stringify(anonOptions)}`);
}
assert.ok(typeof isolationKey({ isolationKey: "account-1" }).refused === "string", "refuses a key outside anonOptions");
console.log("isolation key: ok");
