// Deflates the module for the bundle, which inflates it with the browser's
// DecompressionStream("deflate-raw") and compiles it as it streams. zopfli
// is WebAssembly pinned by impl/bun.lock, so every machine writes the same
// bytes; zlib's output depends on its build and the CPU it runs on.
//
//   node pack.mjs <module.wasm> <module.wasm.deflate>

import { readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";

const { deflate } = createRequire(import.meta.url)("@gfx/zopfli");
const [, , input, output] = process.argv;
const packed = await new Promise((resolve, reject) =>
  deflate(readFileSync(input), {}, (error, bytes) => (error ? reject(error) : resolve(bytes))),
);
writeFileSync(output, packed);
