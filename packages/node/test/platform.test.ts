// The add-on loader on platforms without a prebuilt add-on.

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

/** Import the package in a child process whose platform `setup` changes. */
function importWith(setup: string): string {
  const script = `${setup}; await import("@0xbow-io/anon-rpc-rs-node");`;
  const run = spawnSync(process.execPath, ["--input-type=module", "-e", script], {
    cwd: new URL("..", import.meta.url),
    encoding: "utf8",
  });
  assert.notEqual(run.status, 0, "the import succeeded");
  return run.stderr;
}

test("importing on an unsupported platform names it and the supported ones", () => {
  const stderr = importWith(`Object.defineProperty(process, "platform", { value: "freebsd" })`);
  assert.match(stderr, /Error: @0xbow-io\/anon-rpc-rs-node has no native add-on for freebsd-/);
  assert.match(stderr, /supported platforms: darwin-arm64, darwin-x64, linux-x64-gnu, linux-arm64-gnu, win32-x64-msvc/);
});

test("importing on Linux with musl is unsupported", () => {
  const stderr = importWith(
    `Object.defineProperty(process, "platform", { value: "linux" });
     Object.defineProperty(process, "arch", { value: "x64" });
     process.report.getReport = () => ({ header: {} })`,
  );
  assert.match(stderr, /no native add-on for linux-x64-musl; supported platforms: /);
});
