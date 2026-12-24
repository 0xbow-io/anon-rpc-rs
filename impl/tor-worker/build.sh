#!/bin/sh
# Builds the Tor worker bundle reproducibly and prints its keccak256, the hash
# a specifier pins. The Rust toolchain is the one rust-toolchain.toml pins;
# esbuild is the one impl/bun.lock pins. Paths are remapped and the build
# reads no clock, so the same tree gives the same bytes.
#
# The bundle is downloaded before every first call, so its profile trades
# speed for size where the speed buys little: `s` for the parsers, the
# protocol state machines and the verify-only public-key code, which still
# beats RustCrypto's at 3. The Tor client, its decoders and every crate that
# handles secrets stay at 3; docs/release-profile.md has the measurements.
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
  --config 'profile.release.package.ecc-ecdsa.opt-level="s"' \
  --config 'profile.release.package.ecc-p256.opt-level="s"' \
  --config 'profile.release.package.ecc-p384.opt-level="s"' \
  --config 'profile.release.package.http1.opt-level="s"' \
  --config 'profile.release.package.http2.opt-level="s"' \
  --config 'profile.release.package.inflate-decoder.opt-level="s"' \
  --config 'profile.release.package.ml-dsa-verify.opt-level="s"' \
  --config 'profile.release.package.provisional-json.opt-level="s"' \
  --config 'profile.release.package.rsa-verify.opt-level="s"' \
  --config 'profile.release.package.tls-client.opt-level="s"' \
  --config 'profile.release.package.tls-client-floor.opt-level="s"' \
  --config 'profile.release.package.x509-verify.opt-level="s"' \
  --config 'profile.release.debug=false' \
  --config 'profile.release.strip=true'

mkdir -p "$here/build"
cp "target/$target/release/anon_rpc_tor_wasm.wasm" "$here/build/anon_rpc_tor_wasm.wasm"

cd "$here"
node pack.mjs build/anon_rpc_tor_wasm.wasm build/anon_rpc_tor_wasm.wasm.deflate
node build.mjs
node hash.mjs dist/anon-rpc-tor-worker.js
