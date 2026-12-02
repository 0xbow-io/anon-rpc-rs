import { test } from "node:test";
import assert from "node:assert/strict";
import { applyRequestQuirks, headersWithFields, workerQuirks } from "../src/host/worker-quirks.js";
import type { HeaderList } from "../src/spec-types.js";

const NYM_0_1_3 = "0xa1a1eb87e3afdc86f98224b89b9a3854a25d1f6e39bf662132bf9db62bedc3d7";

test("quirks apply to the listed bundle hash only, in any case", () => {
  assert.deepEqual(workerQuirks(NYM_0_1_3), { headerFields: true });
  assert.deepEqual(workerQuirks(NYM_0_1_3.toUpperCase().replace("0X", "0x")), { headerFields: true });
  // Nym 0.1.0, which its specifier no longer pins.
  assert.deepEqual(workerQuirks("0xf13a448a8721b9d0b20da3d5b80ffe00bf4c5bb3aae812a38d3d1e3bc81fceb8"), {});
  assert.ok(Object.isFrozen(workerQuirks(NYM_0_1_3)));
  assert.ok(Object.isFrozen(workerQuirks("")));
});

test("header fields ride on the same pairs, which every list reader still sees alone", () => {
  const list: HeaderList = [["content-type", "application/json"], ["x-probe", "kept"]];
  const out = headersWithFields(list);
  assert.ok(Array.isArray(out));
  assert.deepEqual([...out], list);
  assert.equal(out.length, 2);
  assert.equal(JSON.stringify(out), JSON.stringify(list));
  assert.deepEqual([...new Headers(out)], [["content-type", "application/json"], ["x-probe", "kept"]]);
  assert.equal((out as unknown as Record<string, string>)["content-type"], "application/json");
  assert.deepEqual(Object.keys(out), ["0", "1", "content-type", "x-probe"]);
  // The caller's list is left as it was.
  assert.deepEqual(Object.keys(list), ["0", "1"]);
});

test("a {name: value} reader recovers every field, and structured clone keeps them", () => {
  const out = structuredClone(headersWithFields([["Content-Type", "application/json"], ["Accept", "a"], ["accept", "b"]]));
  // smolmix's extract_headers: Object.keys, string values only.
  const record = Object.fromEntries(Object.keys(out).flatMap((k) => {
    const v = (out as unknown as Record<string, unknown>)[k];
    return typeof v === "string" ? [[k, v]] : [];
  }));
  assert.deepEqual(record, { "content-type": "application/json", accept: "a, b" });
  assert.deepEqual([...out], [["Content-Type", "application/json"], ["Accept", "a"], ["accept", "b"]]);
});

test("names the array already owns keep their pair but get no field", () => {
  const list: HeaderList = [["0", "zero"], ["length", "9"], ["__proto__", "p"], ["x", "1"]];
  const out = headersWithFields(list);
  assert.deepEqual([...out], list);
  assert.equal(out.length, 4);
  assert.deepEqual(out[0], ["0", "zero"]);
  assert.equal(Object.getPrototypeOf(out), Array.prototype);
  assert.equal(Object.getOwnPropertyDescriptor(out, "__proto__")?.value, "p");
  assert.equal((out as unknown as Record<string, string>).x, "1");
});

test("only array indices and length are withheld", () => {
  const out = headersWithFields([["4294967294", "a"], ["4294967295", "b"]]);
  assert.equal(Object.getOwnPropertyDescriptor(out, "4294967294"), undefined);
  assert.equal((out as unknown as Record<string, string>)["4294967295"], "b");
  assert.deepEqual(Object.keys(out), ["0", "1", "4294967295"]);
});

test("a request is rewritten only when a quirk applies and it has headers", () => {
  const body = new Uint8Array([1]);
  const init = { method: "POST", headers: [["content-type", "application/json"]] as HeaderList, body };
  assert.equal(applyRequestQuirks(init, {}), init);
  assert.equal(applyRequestQuirks(undefined, { headerFields: true }), undefined);
  const bare: { method: string; headers?: HeaderList } = { method: "GET" };
  assert.equal(applyRequestQuirks(bare, { headerFields: true }), bare);
  const out = applyRequestQuirks(init, { headerFields: true })!;
  assert.notEqual(out, init);
  assert.equal(out.body, body);
  assert.equal(out.method, "POST");
  assert.equal((out.headers as unknown as Record<string, string>)["content-type"], "application/json");
  assert.deepEqual(Object.keys(init.headers), ["0"]);
});
