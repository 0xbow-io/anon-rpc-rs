// §12 — errors that cross a harness boundary.
//
// `name` and `code` cross intact, because host logic may branch on `code`;
// `message` crosses for humans and must never be branched on. A worker's
// failed call also carries its error's other plain-valued properties (§8),
// such as tor-js's `torKind`, which host logic may branch on as on `code`.

import { decodePlain, encodePlain, type WirePlain } from "./plain-value.js";

export type SerializedError = { name: string; message: string; code?: string; details?: WirePlain };

/** Properties an error's details never set: those the error has of its own. */
const RESERVED = new Set(["name", "message", "code", "stack"]);

export class RpcError extends Error {
  code?: string;
  constructor(e: SerializedError) {
    super(e.message);
    this.name = e.name;
    this.code = e.code;
    applyDetails(this, e.details);
  }
}

/**
 * Define the serialized `details` on `target` as own properties, leaving out
 * any that would set its name, message, code or stack. Malformed details are
 * dropped: they are diagnostics, and the error itself must still arrive.
 */
export function applyDetails(target: Error, details: WirePlain | undefined): void {
  let decoded: unknown;
  try {
    decoded = details === undefined ? undefined : decodePlain(details);
  } catch {
    return;
  }
  if (decoded === null || typeof decoded !== "object" || Array.isArray(decoded) || ArrayBuffer.isView(decoded)) return;
  for (const [key, value] of Object.entries(decoded)) {
    if (RESERVED.has(key)) continue;
    Object.defineProperty(target, key, { value, writable: true, enumerable: true, configurable: true });
  }
}

/**
 * The one error-marshalling implementation; pair with `new RpcError(...)` to
 * deserialize. `withDetails` carries the error's plain-valued properties too,
 * for a worker's failed call on its way to the host (§8); an error on its way
 * into a worker carries none, so nothing of the host's leaks in.
 */
export function serializeError(err: unknown, withDetails = false): SerializedError {
  const out: SerializedError =
    err instanceof Error
      ? (() => {
          const code = (err as { code?: unknown }).code;
          return { name: err.name, message: err.message, ...(typeof code === "string" ? { code } : {}) };
        })()
      : { name: "Error", message: String(err) };
  if (!withDetails || err === null || typeof err !== "object") return out;
  const details: ["o", ...(string | WirePlain)[]] = ["o"];
  for (const key of Object.keys(err)) {
    if (RESERVED.has(key)) continue;
    try {
      details.push(key, encodePlain((err as Record<string, unknown>)[key]));
    } catch {
      // Not plain (§9.4), or a getter that threw: left out.
    }
  }
  if (details.length > 1) out.details = details;
  return out;
}
