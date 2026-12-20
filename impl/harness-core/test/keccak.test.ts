import { test } from "node:test";
import assert from "node:assert/strict";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { keccak256 } from "../src/keccak.js";
import { toHex } from "../src/hex.js";

// Bound: three rates and a bit past, so every padding position and the
// one-, two- and three-block paths are covered.
const LENGTHS_MAX = 3 * 136 + 17;

test("keccak256 answers the Keccak-256 vectors and the workerHash() selector", () => {
  assert.equal(toHex(keccak256(new Uint8Array())), "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470");
  assert.equal(
    toHex(keccak256(new TextEncoder().encode("abc"))),
    "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
  );
  assert.equal(toHex(keccak256(new TextEncoder().encode("workerHash()"))).slice(0, 8), "3898587d");
});

test("keccak256 matches noble at every length and at an unaligned offset", () => {
  for (let n = 0; n <= LENGTHS_MAX; n++) {
    const data = new Uint8Array(n).map((_, i) => (i * 131 + n) & 0xff);
    assert.equal(toHex(keccak256(data)), toHex(keccak_256(data)), `length ${n}`);
  }
  const backing = new Uint8Array(4 * 136).map((_, i) => i & 0xff);
  const unaligned = backing.subarray(3, 3 + 2 * 136 + 5);
  assert.equal(toHex(keccak256(unaligned)), toHex(keccak_256(unaligned)));
});
