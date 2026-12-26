// Checks the clock the glue gives the module (src/clock.ts): it runs on after the system clock is
// set back, follows it ahead, and never goes back. Run: node test/clock.mjs.

import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const { outputFiles } = await build({
  entryPoints: [fileURLToPath(new URL("../src/clock.ts", import.meta.url))],
  bundle: true,
  format: "esm",
  write: false,
});
const { steadyClock } = await import(`data:text/javascript;base64,${Buffer.from(outputFiles[0].contents).toString("base64")}`);

let wall = 1_000_000;
let elapsed = 0;
const now = steadyClock(() => wall, () => elapsed);
const pass = (ms, wallMs = ms) => {
  elapsed += ms;
  wall += wallMs;
  return now();
};

assert.equal(pass(250), 1_000_250, "runs with the system clock");
assert.equal(pass(100, -600_000), 1_000_350, "runs on when the system clock is set back");
assert.equal(pass(15_000), 1_015_350, "a 15 s timer still comes due");
assert.equal(pass(0, 3_600_000), 4_015_250, "follows the system clock ahead");
for (let i = 0; i < 10; i += 1) pass(0.5);
assert.equal(now(), 4_015_255, "keeps fractions of a millisecond");
let last = now();
for (let i = 0; i < 1_000; i += 1) {
  const next = pass((i * 7) % 13, ((i * 101) % 997) - 498);
  assert.ok(Number.isInteger(next) && next >= last, "never goes back");
  last = next;
}
console.log("steady clock: ok");
