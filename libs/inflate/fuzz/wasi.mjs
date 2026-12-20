import { readFile } from 'node:fs/promises';
import { argv, exit } from 'node:process';
import { WASI } from 'node:wasi';

const [wasmPath, ...args] = argv.slice(2);
const wasi = new WASI({ version: 'preview1', args: [wasmPath, ...args], returnOnExit: true });
const module = await WebAssembly.compile(await readFile(wasmPath));
exit(wasi.start(await WebAssembly.instantiate(module, wasi.getImportObject())));
