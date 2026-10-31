import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { toResponse } from "../src/host/request.js";

function findUp(path: string): URL {
  for (let dir = new URL(".", import.meta.url); ; dir = new URL("..", dir)) {
    const file = new URL(path, dir);
    if (existsSync(file)) return file;
    if (new URL("..", dir).href === dir.href) break;
  }
  throw new Error(`${path} not found above ${import.meta.url}`);
}

// The cases the Rust crate's worker host runs too, so the two cannot drift.
const { cases }: { cases: { status: number; refused?: boolean; nullBody?: boolean }[] } = JSON.parse(
  readFileSync(findUp("crates/anon-rpc/src/tests/fixtures/response-head.json"), "utf8"),
);
assert.ok(cases.length > 0);

for (const { status, refused, nullBody } of cases) {
  test(`response head: status ${status}`, async () => {
    const answer = () => toResponse({ status, headers: [], body: new Blob(["x"]).stream() });
    if (refused) return void assert.throws(answer, RangeError);
    const response = answer();
    assert.equal(response.status, status);
    assert.equal(response.body === null, nullBody === true);
  });
}
