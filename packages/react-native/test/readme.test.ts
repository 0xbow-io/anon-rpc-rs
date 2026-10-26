import { readFileSync } from "fs";
import { join } from "path";

test("the README quick start is the typechecked quickstart.ts", () => {
  const readme = readFileSync(join(__dirname, "../README.md"), "utf8");
  const quickStart = /## Quick start\n\n(?:.+\n\n)?```ts\n([\s\S]*?)```/.exec(readme)?.[1];
  expect(quickStart).toBe(readFileSync(join(__dirname, "quickstart.ts"), "utf8"));
  expect(quickStart!.trimEnd().split("\n").length).toBeLessThanOrEqual(32);
});
