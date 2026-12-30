// Checks that the module takes every buffer the glue hands it. The module holds at most 64 at
// once, so a kind of event that leaves one behind stops the worker once enough have passed.
// Needs the module (./build.sh). Run: node test/buffers.mjs.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { WasmAbi } from "../../../libs/host-glue/crates/wasm-abi/js/wasm_abi.js";

const GATEWAY = "192.0.2.1:4242:uEiCH0VdbhryzJcMtCfB0vLA4sOvHdQ4hq5w7CopcwU59bQ";
const SEED_LEN = 64;
const HEADERS = new Uint8Array([1, 0, 97, 1, 0, 0, 0, 98]);
const NONE = new Uint8Array(0);

const abi = new WasmAbi({ label: "anon-rpc-tor", initialBytes: 0, maximumBytes: 0 });
await abi.init(await WebAssembly.compile(readFileSync(new URL("../build/anon_rpc_tor_wasm.wasm", import.meta.url))));
const now = Date.now();
const driver = abi.call("tor_bundle_new", (h) => [h.bytes(new Uint8Array(SEED_LEN).fill(7)), h.string(GATEWAY), now], abi.u32);

function freeBuffers() {
  const taken = [];
  for (let ptr; (ptr = abi.exports.wasm_abi_alloc(1) >>> 0) !== 0; ) taken.push(ptr);
  for (const ptr of taken) abi.exports.wasm_abi_free(ptr, 1);
  return taken.length;
}

function event(name, build) {
  abi.call(name, (h) => [driver, now, ...build(h)]);
  while (abi.call("tor_bundle_poll", () => [driver], abi.bytes).length > 0);
}

let call = 0;
const fetchCall = ({ method = "GET", scheme = 1, host = "a.example", port = 443, target = "/", headers = NONE, body = NONE, key }) => (h) => [
  (call += 1), ...h.string(method), scheme, ...h.string(host), port, ...h.string(host), ...h.string(target), ...h.bytes(headers), ...h.bytes(body), key === undefined ? 0 : 1, ...h.string(key ?? ""),
];
const EVENTS = {
  "a call without a key": ["tor_bundle_fetch", fetchCall({})],
  "a call with a key": ["tor_bundle_fetch", fetchCall({ key: "account-1" })],
  "a call with a key outside ASCII": ["tor_bundle_fetch", fetchCall({ key: "caf\u00e9" })],
  "a call with headers and a body": ["tor_bundle_fetch", fetchCall({ method: "POST", headers: HEADERS, body: new Uint8Array(9) })],
  "a call with headers that don't parse": ["tor_bundle_fetch", fetchCall({ headers: new Uint8Array([255, 255, 1]) })],
  "a call to a port out of range": ["tor_bundle_fetch", fetchCall({ port: 70_000 })],
  "a call with an unknown scheme": ["tor_bundle_fetch", fetchCall({ scheme: 9 })],
  "a call without a host": ["tor_bundle_fetch", fetchCall({ host: "" })],
  "a cancel of an unknown call": ["tor_bundle_cancel", () => [9_999]],
  "bytes for an unknown stream": ["tor_bundle_received", (h) => [9_999, ...h.bytes(new Uint8Array(9))]],
  "an absent stored value": ["tor_bundle_loaded", (h) => [...h.string("tor/unknown"), 0, 0, 0]],
  "a stored value": ["tor_bundle_loaded", (h) => [...h.string("tor/unknown"), 1, ...h.bytes(new Uint8Array(9))]],
  "an empty stored value": ["tor_bundle_loaded", (h) => [...h.string("tor/unknown"), 1, ...h.bytes(NONE)]],
  "a failed load": ["tor_bundle_loaded", (h) => [...h.string("tor/unknown"), 2, 0, 0]],
  "a finished store": ["tor_bundle_stored", (h) => [...h.string("tor/unknown"), 1]],
};

const before = freeBuffers();
for (const [name, [entry, build]] of Object.entries(EVENTS)) {
  event(entry, build);
  assert.equal(freeBuffers(), before, `${name} left a buffer with the module`);
}
for (let i = 0; i < 2 * before; i += 1) event(...EVENTS["a call without a key"]);
event(...EVENTS["a call with a key"]);
console.log("ok: the module takes every buffer it is handed");
