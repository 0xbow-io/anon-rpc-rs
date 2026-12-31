// The generated codecs against the wire catalog's conformance cases.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { describe, test } from "node:test";

import { RpcError, roundTrip } from "../src/wire.g";

type Case = { name: string; json: unknown };

const document = JSON.parse(
  readFileSync(new URL("../../../crates/anon-rpc-wire/conformance/wire.json", import.meta.url), "utf8"),
) as { types: Record<string, { valid: Case[]; invalid?: Case[] }> };

/** Whether two JSON trees are equal, comparing objects without regard to field order. */
function same(a: unknown, b: unknown): boolean {
  if (Array.isArray(a) && Array.isArray(b)) return a.length === b.length && a.every((item, i) => same(item, b[i]));
  if (a && b && typeof a === "object" && typeof b === "object" && !Array.isArray(a) && !Array.isArray(b)) {
    const keys = Object.keys(a);
    return (
      keys.length === Object.keys(b).length &&
      keys.every((key) => key in b && same((a as Record<string, unknown>)[key], (b as Record<string, unknown>)[key]))
    );
  }
  return a === b;
}

for (const [type, { valid, invalid = [] }] of Object.entries(document.types)) {
  describe(type, () => {
    for (const { name, json } of valid) {
      test(`decodes and encodes ${name}`, () => assert.ok(same(roundTrip(type, json), json)));
    }
    for (const { name, json } of invalid) {
      test(`refuses ${name}`, () => assert.throws(() => roundTrip(type, json), RpcError));
    }
  });
}
