// §8, §12: what of an error crosses a harness boundary.

import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { RpcError, serializeError } from "../src/errors.js";

// tor-js's shape: an Error with code, kind, retryable and torKind set on it.
function torError(): Error {
  const cyclic: Record<string, unknown> = {};
  cyclic.self = cyclic;
  return Object.assign(new Error("Failed to connect: remote stream error"), {
    code: "CONNECTION",
    kind: "network",
    retryable: true,
    torKind: "RemoteStreamError",
    bytes: new Uint8Array([1, 2]),
    fn() {},
    cyclic,
    at: new Date(0),
  });
}

test("a failed call's plain-valued properties cross, and the others stay behind", () => {
  const wire = JSON.parse(JSON.stringify(serializeError(torError(), true)));
  const error = new RpcError(wire) as RpcError & Record<string, unknown>;
  assert.equal(error.name, "Error");
  assert.equal(error.code, "CONNECTION");
  assert.equal(error.message, "Failed to connect: remote stream error");
  assert.deepEqual(Object.keys(error).filter((k) => k !== "name" && k !== "code"), ["kind", "retryable", "torKind", "bytes"]);
  assert.equal(error.torKind, "RemoteStreamError");
  assert.equal(error.retryable, true);
  assert.deepEqual(error.bytes, new Uint8Array([1, 2]));
});

test("an error on its way into a worker carries no details", () => {
  assert.deepEqual(serializeError(torError()), {
    name: "Error",
    message: "Failed to connect: remote stream error",
    code: "CONNECTION",
  });
});

test("details never replace the error's own name, message, code or stack", () => {
  const error = new RpcError({
    name: "Error",
    message: "m",
    code: "c",
    details: ["o", "name", "x", "message", "x", "code", "x", "stack", "x", "__proto__", ["o", "polluted", true]],
  }) as RpcError & Record<string, unknown>;
  assert.deepEqual([error.name, error.message, error.code], ["Error", "m", "c"]);
  assert.notEqual(error.stack, "x");
  assert.equal(Object.getPrototypeOf(error), RpcError.prototype);
  assert.deepEqual(Object.getOwnPropertyDescriptor(error, "__proto__")?.value, { polluted: true });
  assert.equal(({} as Record<string, unknown>).polluted, undefined);
});

test("an error whose keys cannot be listed still arrives, without details", () => {
  const hostile = new Proxy(Object.assign(new Error("boom"), { code: "network-error" }), {
    ownKeys() {
      throw new Error("no keys");
    },
  });
  const out = serializeError(hostile, true);
  assert.equal(out.message, "boom");
  assert.equal(out.code, "network-error");
  assert.equal(out.details, undefined);
});

test("malformed details are dropped and the error still arrives", () => {
  const error = new RpcError({ name: "Error", message: "m", details: ["bogus"] as never });
  assert.equal(error.message, "m");
  assert.deepEqual(Object.keys(error).sort(), ["code", "name"]);
});

// The cases the Rust crate's sandbox prelude runs too, so the two cannot drift.
const errorDetails: { cases: { name: string; error: string; details: unknown }[] } = JSON.parse(
  readFileSync(findUp("crates/anon-rpc/src/tests/fixtures/error-details.json"), "utf8"),
);

assert.ok(errorDetails.cases.length > 0);
for (const { name, error, details } of errorDetails.cases) {
  test(`error details: ${name}`, () => {
    const serialized = serializeError(new Function(`return ${error}`)(), true);
    assert.deepEqual(serialized.details ?? null, details);
  });
}

// The repository's file at `path`, found upward from wherever the runner put
// this test once bundled.
function findUp(path: string): URL {
  for (let dir = new URL(".", import.meta.url); ; dir = new URL("..", dir)) {
    const file = new URL(path, dir);
    if (existsSync(file)) return file;
    if (new URL("..", dir).href === dir.href) break;
  }
  throw new Error(`${path} not found above ${import.meta.url}`);
}
