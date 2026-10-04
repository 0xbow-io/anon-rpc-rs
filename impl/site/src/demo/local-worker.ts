// Running a worker that was never published.

import { keccak_256 } from "@noble/hashes/sha3.js";

/* Drop a bundle on the page and it runs, under exactly the §4 rules a
   published one runs under — because the page builds a specifier for it
   rather than skipping the specifier.

   The chain's job in §4 is to say "these bytes, by this hash, are the worker".
   Nothing says a host cannot answer that question itself when it already has
   the bytes: §4 makes the hash the identity and `workerResolvers()` advisory,
   and §4.1 lists `blob:` precisely so a locally built specifier has somewhere
   to point. So the page hashes the dropped file, serves it from a blob: URL,
   and answers the two specifier reads from memory.

   What this is NOT is a way around verification. The harness re-hashes the
   bytes it fetches and compares them with the hash this provider gave it —
   the same code path, the same comparison, no special case. Tamper with the
   blob between drop and boot and the boot fails. */

export type LocalWorker = {
  name: string;
  bytes: Uint8Array;
  /** keccak256 of the bytes: the §4 identity, computed here instead of read. */
  hash: string;
  /** A §4.1 resolver entry this page can serve. Revoked when superseded. */
  url: string;
  /** Synthetic specifier address, derived from the hash — see below. */
  address: string;
};

const toHex = (b: Uint8Array) => Array.from(b, (x) => x.toString(16).padStart(2, "0")).join("");
/** keccak256 of a bundle's bytes, as a 0x-prefixed hex string: the §4 identity. */
export const bundleHash = (bytes: Uint8Array) => "0x" + toHex(keccak_256(bytes));
const selector = (sig: string) => "0x" + toHex(keccak_256(new TextEncoder().encode(sig))).slice(0, 8);

/**
 * A specifier address for a worker that has none.
 *
 * Taken from the bundle hash, so it is stable for the same bytes and distinct
 * for different bytes. That matters beyond tidiness: §11 storage is namespaced
 * per specifier address, so two dropped workers get two storage namespaces,
 * and re-dropping the same file returns to the one it had.
 */
export const localAddress = (hash: string) => "0x" + hash.slice(2, 42);

/** ABI-encode `string[]` as eth_call return data. */
function encodeStringArray(strings: string[]): string {
  const word = (n: number) => n.toString(16).padStart(64, "0");
  let offsets = "";
  let bodies = "";
  let cursor = strings.length * 32;
  for (const str of strings) {
    offsets += word(cursor);
    const b = new TextEncoder().encode(str);
    const padded = Math.ceil(b.length / 32) * 32;
    bodies += word(b.length) + toHex(b).padEnd(padded * 2, "0");
    cursor += 32 + padded;
  }
  return "0x" + word(32) + word(strings.length) + offsets + bodies;
}

/**
 * The §4 half of an `IWorkerSpecifier`, answered from memory.
 *
 * Only `eth_call` to this worker's own address is handled; anything else
 * throws rather than being forwarded, so a local run cannot quietly depend on
 * a chain connection it is supposed to be doing without.
 */
export function localProvider(local: LocalWorker) {
  const HASH = selector("workerHash()");
  const RESOLVERS = selector("workerResolvers()");
  return {
    request: async ({ method, params }: { method: string; params?: unknown[] }) => {
      const call = (params as [{ to?: string; data?: string }] | undefined)?.[0];
      if (method !== "eth_call" || call?.to?.toLowerCase() !== local.address.toLowerCase()) {
        throw new Error(`local worker: no chain to answer ${method}`);
      }
      const sel = (call.data ?? "").slice(0, 10);
      if (sel === HASH) return local.hash;
      if (sel === RESOLVERS) return encodeStringArray([local.url]);
      throw new Error(`local worker: unexpected specifier call ${sel}`);
    },
  };
}
