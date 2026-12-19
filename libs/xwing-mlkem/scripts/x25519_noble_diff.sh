#!/bin/sh
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
noble_version=2.4.0
dir="$root/target/x25519-noble"
mkdir -p "$dir"
if [ ! -f "$dir/node_modules/@noble/curves/package.json" ] ||
  ! grep -q "\"version\": \"$noble_version\"" "$dir/node_modules/@noble/curves/package.json"; then
  echo '{"private":true}' >"$dir/package.json"
  (cd "$dir" && npm install --silent --no-audit --no-fund --ignore-scripts \
    "@noble/curves@$noble_version")
fi
cp "$root/scripts/x25519_noble_diff.mjs" "$dir/check.mjs"
(cd "$root" && cargo run -q --release -p xwing-mlkem --example x25519_vectors -- "${1:-2000}") |
  node "$dir/check.mjs"
