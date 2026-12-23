#!/bin/bash
# usage: libs.sh OUT LABEL [--config VALUE]...
#
# Builds the native libraries the release ships, the way release.yml and the
# package scripts build them: the C ABI library for macOS (cdylib), iOS
# (staticlib) and Android (cdylib, NDK clang at API 24), and the Node add-on.
# Extra --config values go to cargo, so a final crate's level can be tried
# with --config 'profile.release.package.anon-rpc-c-abi.opt-level=3'. The
# libraries go to OUT/LABEL and their sizes to OUT/sizes-LABEL.txt.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
out=$1; label=$2; shift 2
dest=$out/$label
mkdir -p "$dest"
ndk_bin=$ANDROID_NDK_HOME/toolchains/llvm/prebuilt/darwin-x86_64/bin
build() {
  (cd "$root" && cargo "$@" >> "$out/build-libs-$label.log" 2>&1)
}
build rustc --release --locked -p anon-rpc-c-abi --target aarch64-apple-darwin --crate-type cdylib "$@"
cp "$root/target/aarch64-apple-darwin/release/libanon_rpc_c_abi.dylib" "$dest/"
build rustc --release --locked -p anon-rpc-c-abi --target aarch64-apple-ios --crate-type staticlib "$@"
cp "$root/target/aarch64-apple-ios/release/libanon_rpc_c_abi.a" "$dest/libanon_rpc_c_abi-ios.a"
CARGO_TARGET_AARCH64_LINUX_ANDROID_LINKER=$ndk_bin/aarch64-linux-android24-clang \
  build rustc --release --locked -p anon-rpc-c-abi --target aarch64-linux-android --crate-type cdylib "$@"
cp "$root/target/aarch64-linux-android/release/libanon_rpc_c_abi.so" "$dest/"
build build --release --locked -p anon-rpc-node --lib "$@"
cp "$root/target/release/libanon_rpc_node.dylib" "$dest/anon-rpc-node.darwin-arm64.node"
"$here/libsize.sh" "$dest"/libanon_rpc_c_abi.dylib "$dest"/libanon_rpc_c_abi.so "$dest"/anon-rpc-node.darwin-arm64.node > "$out/sizes-$label.txt"
printf '%s\tlinked=%s\n' libanon_rpc_c_abi-ios.a "$(wc -c < "$dest/libanon_rpc_c_abi-ios.a" | tr -d ' ')" >> "$out/sizes-$label.txt"
