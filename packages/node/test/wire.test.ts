// The generated codecs against the wire catalog's conformance cases, and
// header fields through a worker against the shared header cases.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { RpcError } from "@0xbow-io/anon-rpc-rs-node";

import { roundTrip } from "../dist/wire.g.js";
import { bundleWorker, fixture } from "./support.ts";

type Case = { name: string; json: unknown };
type Pairs = [string, string][];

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

test("the codecs pass the conformance cases", () => {
  const document = JSON.parse(
    readFileSync(new URL("../../../crates/anon-rpc-wire/conformance/wire.json", import.meta.url), "utf8"),
  ) as { types: Record<string, { valid: Case[]; invalid?: Case[] }> };
  for (const [name, cases] of Object.entries(document.types)) {
    for (const { name: label, json } of cases.valid) {
      assert.ok(same(roundTrip(name, json), json), `${name}: ${label}`);
    }
    for (const { name: label, json } of cases.invalid ?? []) {
      assert.throws(() => roundTrip(name, json), RpcError, `${name}: ${label}`);
    }
  }
});

test("header fields follow the Fetch standard in both directions", async () => {
  const { cases } = JSON.parse(fixture("header-cases.json").toString()) as {
    cases: { name: string; request: Pairs; response: Pairs; fetchReceived: Pairs; fetchResponse: Pairs }[];
  };
  const worker = bundleWorker(fixture("header-echo-worker.js"));
  try {
    for (const { name, request, response, fetchReceived, fetchResponse } of cases) {
      const reply = await worker.fetch("https://echo.test/", {
        headers: [...request, ["x-respond", JSON.stringify(response)]],
      });
      assert.deepEqual([...reply.headers], fetchResponse, name);
      assert.deepEqual(await reply.json(), fetchReceived, name);
    }
  } finally {
    worker.close();
  }
});
