// The isolation key of a call (§9.3), by the rule of the native packages: a key the worker can't
// act on fails the call, because sending it would link the call to every call without a key.
import type { AnonRequestInit } from "./spec-types.js";

// anon-rpc's ISOLATION_KEY_BYTES_MAX, in UTF-8.
const KEY_BYTES_MAX = 256;
// Every lone surrogate encodes as U+FFFD, so two keys that differ in one would share circuits.
const LONE_SURROGATE = /[\uD800-\uDFFF]/u;

/** The key, undefined for a call without one, or the reason the call is refused. */
export function isolationKey(init: AnonRequestInit): { key: string | undefined } | { refused: string } {
  if (init.isolationKey !== undefined) return { refused: "isolationKey belongs in anonOptions" };
  const options: unknown = init.anonOptions;
  if (options === undefined) return { key: undefined };
  if (!isRecord(options)) return { refused: "anonOptions must be an object" };
  const key = options.isolationKey;
  if (key === undefined) return { key: undefined };
  if (typeof key !== "string" || key === "" || new TextEncoder().encode(key).length > KEY_BYTES_MAX) {
    return { refused: `anonOptions.isolationKey must be a string of 1 to ${KEY_BYTES_MAX} bytes` };
  }
  if (LONE_SURROGATE.test(key)) return { refused: "anonOptions.isolationKey must be well-formed Unicode" };
  return { key };
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value) && !ArrayBuffer.isView(value) && !(value instanceof ArrayBuffer);
}
