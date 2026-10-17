// Environment handling shared by the browser test runners.

import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

/**
 * On macOS, give Firefox a private app-data directory unless MOZ_APP_DATA
 * names one. macOS keeps Firefox's own from processes a shell starts, and
 * Firefox fails "Could not find profile folder" without one. The directory
 * made here is removed when the process exits.
 */
export function privateFirefoxAppData() {
  if (process.platform !== "darwin" || process.env.MOZ_APP_DATA) return;
  const dir = mkdtempSync(join(tmpdir(), "anon-rpc-firefox-"));
  process.env.MOZ_APP_DATA = dir;
  process.on("exit", () => rmSync(dir, { recursive: true, force: true }));
}

/** The comma-separated list in `name`, or `fallback`; a list naming nothing is an error, not an empty run. */
export function listFromEnv(name, fallback) {
  const list = (process.env[name] ?? fallback).split(",").map((s) => s.trim()).filter(Boolean);
  if (list.length === 0) throw new Error(`${name} names nothing to run`);
  return list;
}
