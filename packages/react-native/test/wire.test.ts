// The generated codecs against the wire catalog's conformance cases.

import { readFileSync } from "node:fs";
import { join } from "node:path";

import { RpcError, roundTrip } from "../src/wire.g";

type Case = { name: string; json: unknown };

const document = JSON.parse(
  readFileSync(join(__dirname, "../../../crates/anon-rpc-wire/conformance/wire.json"), "utf8"),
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

describe.each(Object.entries(document.types))("%s", (name, cases) => {
  test.each(cases.valid.map((c) => [c.name, c.json]))("decodes and encodes %s", (_, json) => {
    expect(same(roundTrip(name, json), json)).toBe(true);
  });
  const invalid = (cases.invalid ?? []).map((c) => [c.name, c.json]);
  if (invalid.length > 0) {
    test.each(invalid)("refuses %s", (_, json) => {
      expect(() => roundTrip(name, json)).toThrow(RpcError);
    });
  }
});
