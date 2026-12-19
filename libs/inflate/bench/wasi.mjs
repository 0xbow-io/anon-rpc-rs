import { readFile } from 'node:fs/promises';
import { basename, dirname, resolve } from 'node:path';
import { argv } from 'node:process';
import { WASI } from 'node:wasi';

const [wasmPath, consensusPath] = argv.slice(2);
const wasi = new WASI({
  version: 'preview1',
  args: ['consensus', `/fixture/${basename(consensusPath)}`],
  preopens: { '/fixture': dirname(resolve(consensusPath)) },
});
const module = await WebAssembly.compile(await readFile(wasmPath));
wasi.start(await WebAssembly.instantiate(module, wasi.getImportObject()));
