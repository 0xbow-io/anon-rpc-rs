#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
scratch="$root/target/noble"
mkdir -p "$scratch"
cp "$root/scripts/noble/package.json" "$root/scripts/noble/package-lock.json" \
  "$root/scripts/noble/differential.mjs" "$scratch/"
(cd "$scratch" && npm ci --ignore-scripts --no-audit --no-fund --silent)
cargo run --quiet --release --manifest-path "$root/crates/ml-kem/Cargo.toml" \
  -p provisional-ml-kem --example noble_vectors -- "${CASES:-200}" | node "$scratch/differential.mjs"
