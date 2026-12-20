// The generated codecs against the wire catalog's conformance cases, and
// header fields through a direct worker against the shared header cases.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

import { RpcError } from "@0xbow/anon-rpc-rs-node";

import { roundTrip } from "../dist/wire.g.js";
import { directWorker, fixture, served } from "./support.ts";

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

/**
 * The header fields of a request head, in order, without the `host` field
 * the client adds and the `x-respond` field the case adds.
 */
function fields(head: string): { received: Pairs; respond: Pairs } {
  const lines = head.split("\r\n").slice(1, -2);
  const pairs = lines.map((line): [string, string] => {
    const colon = line.indexOf(":");
    return [line.slice(0, colon).toLowerCase(), line.slice(colon + 1).trim()];
  });
  const respond = pairs.find(([name]) => name === "x-respond");
  return {
    received: pairs.filter(([name]) => name !== "host" && name !== "x-respond"),
    respond: respond ? (JSON.parse(respond[1]) as Pairs) : [],
  };
}

test("header fields follow the Fetch standard in both directions", async (t) => {
  const { cases } = JSON.parse(fixture("header-cases.json").toString()) as {
    cases: { name: string; request: Pairs; response: Pairs; fetchReceived: Pairs; fetchResponse: Pairs }[];
  };
  // Answers each request with the fields it received, as a JSON body, and
  // with the response fields its `x-respond` field names.
  const server = await served(t, async (connection) => {
    while (await connection.received("\r\n\r\n")) {
      const { received, respond } = fields(await connection.readHead());
      const body = JSON.stringify(received);
      const head = [...respond, ["content-length", String(Buffer.byteLength(body))]];
      connection.write(`HTTP/1.1 200 OK\r\n${head.map(([name, value]) => `${name}: ${value}\r\n`).join("")}\r\n${body}`);
    }
  });
  const worker = directWorker(t);
  for (const { name, request, response, fetchReceived, fetchResponse } of cases) {
    const reply = await worker.fetch(server.url(), {
      headers: [...request, ["x-respond", JSON.stringify(response)]],
    });
    assert.deepEqual(
      [...reply.headers].filter(([field]) => field !== "content-length"),
      fetchResponse,
      name,
    );
    assert.deepEqual(await reply.json(), fetchReceived, name);
  }
});
