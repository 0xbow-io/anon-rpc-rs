// Runs a wasm32-wasip1 program under Node's WASI, for the checks that need a wasm32 build.
// Usage: node wasi_run.mjs [--dir PATH] PROGRAM.wasm [args...]
// `--dir` opens the host directory PATH to the program at the same path, so a test reads its
// vectors through the absolute path it was compiled with.
import { readFile } from "node:fs/promises";
import { argv, exit } from "node:process";
import { WASI } from "node:wasi";

let rest = argv.slice(2);
const preopens = {};
if (rest[0] === "--dir") {
  preopens[rest[1]] = rest[1];
  rest = rest.slice(2);
}
const [path, ...args] = rest;
const wasi = new WASI({
  version: "preview1",
  args: [path, ...args],
  env: {},
  preopens,
  returnOnExit: true,
});
const module = await WebAssembly.compile(await readFile(path));
const instance = await WebAssembly.instantiate(module, wasi.getImportObject());
exit(wasi.start(instance));
