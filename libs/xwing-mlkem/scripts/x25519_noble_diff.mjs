// noble rejects an all-zero shared secret, so for low-order points the
// vector must be all zero and noble must throw.
import { x25519 } from "@noble/curves/ed25519.js";
import { stdin, exit } from "node:process";

const hex = (s) => Uint8Array.from(s.match(/../g), (b) => parseInt(b, 16));
const toHex = (a) => Buffer.from(a).toString("hex");
const zero = "0".repeat(64);

let text = "";
for await (const chunk of stdin) text += chunk;
let checked = 0;
let zeros = 0;
let failures = 0;
for (const line of text.split("\n")) {
  if (!line) continue;
  const [k, u, single, batch] = line.split(" ");
  let want;
  try {
    want = toHex(x25519.scalarMult(hex(k), hex(u)));
  } catch {
    want = zero;
    zeros += 1;
  }
  if (single !== want || batch !== want) {
    failures += 1;
    console.error(`mismatch: k=${k} u=${u} single=${single} batch=${batch} noble=${want}`);
  }
  checked += 1;
}
console.log(`${checked} vectors checked against @noble/curves (${zeros} all-zero), ${failures} mismatches`);
exit(failures === 0 && checked > 0 ? 0 : 1);
