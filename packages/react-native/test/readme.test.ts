import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

const read = (path: string) => readFileSync(new URL(path, import.meta.url), "utf8");

test("the README quick start is the typechecked quickstart.ts", () => {
  const quickStart = /## Quick start\n\n(?:.+\n\n)?```ts\n([\s\S]*?)```/.exec(read("../README.md"))?.[1];
  assert.equal(quickStart, read("quickstart.ts"));
  assert.ok(quickStart.trimEnd().split("\n").length <= 32);
});
