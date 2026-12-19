#!/bin/sh
# @noble/post-quantum's ml_kem768_x25519 is X-Wing.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
scratch="$root/target/noble"
mkdir -p "$scratch"
cp "$root/scripts/noble/package.json" "$root/scripts/noble/package-lock.json" \
  "$root/scripts/noble/differential.mjs" "$scratch/"
(cd "$scratch" && npm ci --ignore-scripts --no-audit --no-fund --silent)
cargo run --quiet --release --manifest-path "$root/Cargo.toml" -p xwing-mlkem \
  --example noble_vectors -- "${CASES:-200}" | node "$scratch/differential.mjs"
