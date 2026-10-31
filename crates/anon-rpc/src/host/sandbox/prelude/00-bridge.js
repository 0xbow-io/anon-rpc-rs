// The guest platform, part 00: the bridge, plain values and errors. The
// parts in this directory are one script of SOURCE TEXT, joined in order by
// the Rust worker host (`PRELUDE` in crates/anon-rpc/src/host/sandbox/
// thread.rs) and evaluated inside the QuickJS isolate before the worker
// bundle; no part is valid on its own.
//
// A bare QuickJS context has the ECMAScript intrinsics and nothing else: no
// console, no timers, no TextEncoder, no URL, no fetch, no streams (see
// docs/worker-isolation.md). So everything a worker needs to be a
// JS program has to be put here, and the interesting part is what that split
// buys:
//
//   * Everything defined in THIS file is pure computation. It encodes bytes,
//     parses strings, queues chunks. Handing it to the guest grants no
//     authority over anything, so none of it needs a policy decision.
//   * Authority arrives only through the two functions the host installs,
//     `__host_send` and `__host_request`. They are captured by the closure
//     below and then DELETED from the global object, so guest code cannot
//     reach the raw bridge — only the §7 API assembled over it.
//
// That is the property the whole strategy rests on: the guest's global object
// can be enumerated, and every name on it is either something from this file
// (no authority) or a capability the host explicitly chose to install. There
// is no third category, and no ambient platform to audit.
//
// Two host functions are SYNCHRONOUS, because the APIs they back are:
// `__host_random` (crypto.getRandomValues) and `__host_url` (the WHATWG URL
// parser). Both are authority-free — entropy and string parsing — and both are
// delegated rather than reimplemented because matching the platform's exact
// semantics matters more here than purity.

/* eslint-disable no-undef */
(function installPlatform(send, request, hostRandom, hostParseUrl, capabilities) {
  "use strict";

  // Hide the raw bridge. After this the only route out of the isolate is the
  // API built below; a test asserts the names are gone.
  delete globalThis.__host_send;
  delete globalThis.__host_request;
  delete globalThis.__host_random;
  delete globalThis.__host_url;
  delete globalThis.__host_capabilities;

  const def = (name, value) => {
    Object.defineProperty(globalThis, name, {
      value,
      writable: true,
      enumerable: false,
      configurable: true,
    });
  };

  /* --- §9.4 plain values ------------------------------------------------- */

  // The inverse of harness-core's encodePlain (its plain-value.ts defines the
  // format; a change there is a change here, and in calls.rs `plain_json`):
  // forwarded fetch-init entries arrive tagged, because JSON alone would lose
  // undefined, NaN, ±Infinity, -0 and bytes. Keys are defined, not assigned,
  // so a "__proto__" key stays an own property.
  function decodePlain(w) {
    if (!Array.isArray(w)) return w;
    switch (w[0]) {
      case "u":
        return undefined;
      case "n":
        return Number(w[1]); // "-0" parses to -0
      case "b":
        return fromHex(w[1]);
      case "ab":
        return fromHex(w[1]).buffer;
      case "a":
        return w.slice(1).map(decodePlain);
      case "o": {
        const out = {};
        for (let i = 1; i < w.length; i += 2) {
          Object.defineProperty(out, w[i], {
            value: decodePlain(w[i + 1]),
            writable: true,
            enumerable: true,
            configurable: true,
          });
        }
        return out;
      }
    }
    throw new TypeError("malformed plain value from host");
  }

  function fromHex(hex) {
    const out = new Uint8Array(hex.length >> 1);
    for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.substr(i * 2, 2), 16);
    return out;
  }

  // decodePlain's inverse, for values the guest hands the host (a failed
  // call's details, §8), and calls.rs `plain_value` reads it. A value that is
  // not plain (§9.4) throws a TypeError.
  function encodePlain(v, seen = new Set()) {
    switch (typeof v) {
      case "undefined":
        return ["u"];
      case "number":
        if (Number.isNaN(v)) return ["n", "NaN"];
        if (v === Infinity) return ["n", "Infinity"];
        if (v === -Infinity) return ["n", "-Infinity"];
        if (Object.is(v, -0)) return ["n", "-0"];
        return v;
      case "boolean":
      case "string":
        return v;
      case "object":
        break;
      default:
        throw new TypeError("not a plain value");
    }
    if (v === null) return null;
    const proto = Object.getPrototypeOf(v);
    if (proto === Uint8Array.prototype) return ["b", toHex(v)];
    if (proto === ArrayBuffer.prototype) return ["ab", toHex(new Uint8Array(v))];
    if (seen.has(v)) throw new TypeError("a cyclic value is not plain");
    seen.add(v);
    try {
      if (Array.isArray(v)) return ["a", ...Array.from(v, (x) => encodePlain(x, seen))];
      if (proto !== Object.prototype && proto !== null) throw new TypeError("not a plain value");
      const out = ["o"];
      for (const key of Object.keys(v)) out.push(key, encodePlain(v[key], seen));
      return out;
    } finally {
      seen.delete(v);
    }
  }

  function toHex(bytes) {
    let hex = "";
    for (const b of bytes) hex += (b < 16 ? "0" : "") + b.toString(16);
    return hex;
  }

  /* --- errors ------------------------------------------------------------ */

  // §12 error shape. The host sends `{name, message, code}`; rebuild a real
  // Error so guest `catch` blocks and `instanceof Error` behave normally.
  function reviveError(e) {
    const err = new Error((e && e.message) || "worker capability failed");
    if (e && e.name) err.name = e.name;
    if (e && e.code) err.code = e.code;
    return err;
  }

  function codedError(code, message) {
    const e = new Error(message);
    e.code = code;
    return e;
  }

  /* --- the bridge -------------------------------------------------------- */

  // Structure crosses as JSON and bytes cross as an ArrayBuffer, deliberately:
  // it makes the entire host interface two functions with a
  // (string, string, ArrayBuffer?) signature. Nothing else — no host object,
  // no host function, no prototype — is ever handed in, which is what closes
  // the realm escape that `node:vm` leaves open.
  function post(method, args, bytes) {
    send(method, JSON.stringify(args === undefined ? null : args), bytes || null);
  }

  async function ask(method, args, bytes) {
    const raw = await request(method, JSON.stringify(args === undefined ? null : args), bytes || null);
    // [json, bytes] — the host always answers with both slots, either may be null.
    const value = raw[0] === null ? undefined : JSON.parse(raw[0]);
    if (value && value.__error) throw reviveError(value.__error);
    return { value, bytes: raw[1] ? new Uint8Array(raw[1]) : undefined };
  }

  const askValue = async (method, args, bytes) => (await ask(method, args, bytes)).value;

