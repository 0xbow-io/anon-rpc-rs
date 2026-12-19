// Runs sanity.rs built for wasm32-unknown-unknown against the host's crypto.getRandomValues, in
// Node (`node sanity.mjs <sanity.wasm>`) or in a browser (`run(bytes, print)`).

const { TextDecoder, WebAssembly } = globalThis;

export async function run(bytes, print) {
  const module = {};
  const imports = {
    env: {
      fill_random(ptr, len) {
        try {
          globalThis.crypto.getRandomValues(new Uint8Array(module.memory.buffer, ptr, len));
          return 0;
        } catch {
          return 1;
        }
      },
      report(ptr, len) {
        print(new TextDecoder().decode(new Uint8Array(module.memory.buffer, ptr, len)));
      }
    }
  };
  const { instance } = await WebAssembly.instantiate(bytes, imports);
  module.memory = instance.exports.memory;
  return instance.exports.main(0, 0);
}

const { process, console } = globalThis;
if (process?.argv[1]?.endsWith('sanity.mjs')) {
  const { readFile } = await import('node:fs/promises');
  const lines = [];
  await run(await readFile(process.argv[2]), (line) => lines.push(line));
  console.log(lines.join('\n'));
  process.exitCode = lines.some((line) => line.startsWith('FAIL')) ? 1 : 0;
}
