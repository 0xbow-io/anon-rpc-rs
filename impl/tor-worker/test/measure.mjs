// Times the directory bootstrap in WebAssembly under Node: zstd, the zip, and
// the Tor client loading the documents: ten authority certificates, the
// consensus and its signatures, and every microdescriptor parsed and matched
// to its digest, until the client is ready. Peak memory is the module's
// linear memory after the run, which never shrinks.
//
//   node test/measure.mjs <module.wasm> [runs]

import { readFileSync } from "node:fs";
import { WasmAbi } from "../../../libs/host-glue/crates/wasm-abi/js/wasm_abi.js";
import { bootstrapArchive, VALID_AFTER_S } from "./fixture.mjs";

// anon_rpc_tor::rng::SEED_LEN.
const SEED_LEN = 64;

const [, , wasmPath, runsArg] = process.argv;
const runs = Number(runsArg ?? 7);
const { zip, packed } = bootstrapArchive();
const times = [];
let peak = 0;
for (let run = 0; run < runs; run += 1) {
  const abi = new WasmAbi({ label: "tor-bundle" });
  abi.initSync(readFileSync(wasmPath));
  const start = performance.now();
  const seed = new Uint8Array(SEED_LEN).fill(run);
  const summary = abi.call(
    "tor_directory_load",
    (h) => [h.bytes(packed), zip.length, h.bytes(seed), (VALID_AFTER_S + 600) * 1000],
    abi.string,
  );
  times.push(performance.now() - start);
  peak = Math.max(peak, abi.memory.buffer.byteLength);
  if (!summary.startsWith(`ready ${zip.length} `)) throw new Error(`loaded ${summary}`);
}
times.sort((a, b) => a - b);
console.log(JSON.stringify({ runs, median_ms: times[runs >> 1], min_ms: times[0], max_ms: times[runs - 1], peak_memory_bytes: peak }));
