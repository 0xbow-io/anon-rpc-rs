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

  // `plain`, from 05-plain.g.js: harness-core's own encodePlain, decodePlain
  // and detailsOf, so the guest and every JavaScript harness share one
  // implementation. Forwarded fetch-init entries arrive tagged, because JSON
  // alone would lose undefined, NaN, ±Infinity, -0 and bytes, and a failed
  // call's details (§8) leave the same way.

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

