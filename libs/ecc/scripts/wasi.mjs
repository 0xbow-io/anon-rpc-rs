// Runs a wasm32-wasip1 program under Node's WASI, the V8 engine the web build runs on, and exits
// with its status: `node scripts/wasi.mjs <program.wasm> [args...]`.
import { readFile } from 'node:fs/promises';
import { WASI } from 'node:wasi';

const [wasm, ...args] = process.argv.slice(2);
const wasi = new WASI({ version: 'preview1', args: [wasm, ...args], returnOnExit: true });
const module = await WebAssembly.compile(await readFile(wasm));
const instance = await WebAssembly.instantiate(module, wasi.getImportObject());
process.exitCode = wasi.start(instance);
