#!/bin/sh
# Builds the Tor worker bundle reproducibly and prints its keccak256, the hash
# a specifier pins. The Rust toolchain is the one rust-toolchain.toml pins;
# esbuild is the one impl/bun.lock pins. Paths are remapped and the build
# reads no clock, so the same tree gives the same bytes.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
cargo_home=${CARGO_HOME:-$HOME/.cargo}
rustup_home=${RUSTUP_HOME:-$HOME/.rustup}
target=wasm32-unknown-unknown

cd "$root"
CARGO_ENCODED_RUSTFLAGS=$(printf '%s\037' \
  "-Ctarget-feature=+simd128" \
  "--remap-path-prefix=$root=/anon-rpc-rs" \
  "--remap-path-prefix=$cargo_home=/cargo" \
  "--remap-path-prefix=$(rustc --print sysroot)=/rust" \
  "--remap-path-prefix=$rustup_home=/rustup" | sed 's/\x1f$//') \
  cargo build --locked --release -p anon-rpc-tor-wasm --target "$target" \
  --config 'profile.release.opt-level=3' \
  --config 'profile.release.debug=false' \
  --config 'profile.release.strip=true'

mkdir -p "$here/build"
cp "target/$target/release/anon_rpc_tor_wasm.wasm" "$here/build/anon_rpc_tor_wasm.wasm"

cd "$here"
node build.mjs
node hash.mjs dist/anon-rpc-tor-worker.js
