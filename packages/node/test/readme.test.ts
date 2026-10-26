import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";

test("the README quick start is the typechecked quickstart.ts", () => {
  const readme = readFileSync(new URL("../README.md", import.meta.url), "utf8");
  const quickStart = /## Quick start\n\n(?:.+\n\n)?```ts\n([\s\S]*?)```/.exec(readme)?.[1];
  assert.equal(quickStart, readFileSync(new URL("quickstart.ts", import.meta.url), "utf8"));
  assert.ok(quickStart!.trimEnd().split("\n").length <= 32);
});
