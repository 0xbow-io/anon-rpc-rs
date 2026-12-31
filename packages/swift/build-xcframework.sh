#!/bin/sh
# Builds Artifacts/AnonRpcC.xcframework, the static C library under the
# AnonRpc package, from crates/anon-rpc-c-abi: a slice for iOS devices
# (arm64), the iOS simulator (arm64 and x86_64) and macOS (arm64 and
# x86_64), or for the Rust targets given as arguments. Targets of one
# platform share its slice. `-o <path>` writes it to <path> instead.
#
# Needs Xcode and the Rust targets it builds (`rustup target add
# aarch64-apple-ios aarch64-apple-ios-sim x86_64-apple-ios
# aarch64-apple-darwin x86_64-apple-darwin`).
set -eu

cd "$(dirname "$0")"
root=$(cd ../.. && pwd)

output=Artifacts/AnonRpcC.xcframework
if [ "${1-}" = -o ]; then
    output=$2
    shift 2
fi

export IPHONEOS_DEPLOYMENT_TARGET=15.0
export MACOSX_DEPLOYMENT_TARGET=13.0

[ $# -gt 0 ] || set -- aarch64-apple-ios aarch64-apple-ios-sim x86_64-apple-ios \
    aarch64-apple-darwin x86_64-apple-darwin

# The xcframework platform a Rust target builds for.
platform() {
    case $1 in
    *-apple-ios-sim | x86_64-apple-ios) echo ios-simulator ;;
    *-apple-ios) echo ios ;;
    *-apple-darwin) echo macos ;;
    *)
        echo "unsupported target: $1" >&2
        exit 2
        ;;
    esac
}

# The standard library's panic messages name its sources, which a toolchain
# with the rust-src component has under the builder's home directory.
sysroot=$(cd "$root" && rustc --print sysroot)
remap="target.'cfg(all())'.rustflags=['--remap-path-prefix=$sysroot=/rust']"

# Each library without its debug information, which is most of its size.
# Building the static library alone lets the release profile's LTO run,
# which Cargo skips while the crate's rlib is built in the same step.
for target in "$@"; do
    cargo rustc --manifest-path "$root/Cargo.toml" --locked --release \
        -p anon-rpc-c-abi --target "$target" --crate-type staticlib --config "$remap"
    mkdir -p ".build/$target"
    xcrun strip -S -o ".build/$target/libanon_rpc_c_abi.a" "$root/target/$target/release/libanon_rpc_c_abi.a"
    if LC_ALL=C grep -qF "$HOME/" ".build/$target/libanon_rpc_c_abi.a"; then
        echo "the $target library holds the path of your home directory; build it without RUSTFLAGS set" >&2
        exit 1
    fi
done

headers=.build/xcframework-headers
rm -rf "$headers"
mkdir -p "$headers"
cp "$root/crates/anon-rpc-c-abi/include/anon_rpc.h" "$headers/"
cat > "$headers/module.modulemap" <<'MODULEMAP'
module AnonRpcC {
    header "anon_rpc.h"
    export *
}
MODULEMAP

# One library per platform, holding each of its targets' architectures.
platforms=
for target in "$@"; do
    p=$(platform "$target")
    case " $platforms " in *" $p "*) ;; *) platforms="$platforms $p" ;; esac
done
for p in $platforms; do
    libraries=
    for target in "$@"; do
        [ "$(platform "$target")" = "$p" ] && libraries="$libraries .build/$target/libanon_rpc_c_abi.a"
    done
    mkdir -p ".build/$p"
    # shellcheck disable=SC2086 # one path per word
    xcrun lipo -create $libraries -output ".build/$p/libanon_rpc_c_abi.a"
done

# Replace the targets in the arguments with each platform's library and
# headers.
set --
for p in $platforms; do
    set -- "$@" -library ".build/$p/libanon_rpc_c_abi.a" -headers "$headers"
done

rm -rf "$output"
xcodebuild -create-xcframework "$@" -output "$output"
