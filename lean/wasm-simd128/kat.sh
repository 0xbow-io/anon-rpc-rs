#!/usr/bin/env bash
# Runs every simd128 intrinsic that x25519's lanes, chacha20-poly1305's ChaCha20
# rounds, sha2-hmac's message schedules and keccak-kmac's permutation call under node, RUNS times
# each (default 100,000) over the examples' fixed operand streams, into
# lean/.lake/wasm-simd128-kat/, then checks the models against all of it with `check.sh --full`.
# Needs node and the wasm32-wasip1 rust-std.
# `kat.sh --sample` rewrites the committed sample under vectors/ instead: 130 runs of each, which
# cover every shift amount.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
if [[ "${1:-}" == --sample ]]; then
  out=$here/vectors
  runs=130
else
  out=$repo/lean/.lake/wasm-simd128-kat
  runs=${1:-100000}
fi
mkdir -p "$out"
cd "$repo"
target=$repo/target/wasm-simd128-kat
# Each entry is a vector file's name and the package whose example writes it.
for entry in x25519:provisional-x25519 chacha20-poly1305:provisional-chacha20-poly1305 sha2-hmac keccak-kmac; do
  crate=${entry%%:*}
  package=${entry#*:}
  example=$(echo "${package#provisional-}" | tr - _)_wasm_kat
  RUSTFLAGS=-Ctarget-feature=+simd128 cargo build --locked --release -q -p "$package" \
    --example "$example" --target wasm32-wasip1 --target-dir "$target"
  {
    echo "# node $(node --version): cargo run -p $package --example $example -- $runs"
    node --no-warnings --input-type=module - \
      "$target/wasm32-wasip1/release/examples/$example.wasm" "$runs" "$example" <<'JS'
import { readFile } from "node:fs/promises";
import { WASI } from "node:wasi";
const [wasm, runs, example] = process.argv.slice(2);
const wasi = new WASI({ version: "preview1", args: [example, runs] });
const { instance } = await WebAssembly.instantiate(await readFile(wasm), wasi.getImportObject());
process.exitCode = wasi.start(instance);
JS
  } >"$out/$crate.txt"
  echo "kat: $(wc -l <"$out/$crate.txt" | tr -d ' ') lines of $crate from node $(node --version) in $out"
done
[[ "${1:-}" == --sample ]] || exec "$here/check.sh" --full
