#!/bin/sh
# Builds the native SDKs this package bundles into native/: the AnonRpc pod
# of packages/swift, with an xcframework for iOS devices and the arm64 and
# x86_64 simulator, in native/ios, and the Kotlin SDK of packages/kotlin as
# the Maven artifact io.0xbow:anon-rpc-rs in the repository native/android.
# Pass ios or android to build one. ANON_RPC_ABIS, as "arm64-v8a,x86_64",
# limits the Android ABIs.
#
# Needs what those packages need: Xcode and the Rust iOS targets; Gradle,
# the Android NDK, cargo-ndk and the Rust Android targets.
set -eu

cd "$(dirname "$0")/.."
packages=$(cd .. && pwd)
native=$(pwd)/native
version=$(node -p 'require("./package.json").version')

[ $# -gt 0 ] || set -- ios android

for platform in "$@"; do
    case $platform in
    ios)
        rm -rf "$native/ios"
        mkdir -p "$native/ios"
        cp "$packages/swift/AnonRpc.podspec" "$native/ios/"
        cp -R "$packages/swift/Sources" "$native/ios/"
        "$packages/swift/build-xcframework.sh" -o "$native/ios/Artifacts/AnonRpcC.xcframework" \
            aarch64-apple-ios aarch64-apple-ios-sim x86_64-apple-ios
        ;;
    android)
        rm -rf "$native/android"
        gradle -p "$packages/kotlin" :anon-rpc:publishReleasePublicationToBundleRepository \
            -PanonRpcVersion="$version" -PanonRpcRepository="$native/android" \
            ${ANON_RPC_ABIS:+-PreactNativeArchitectures="$ANON_RPC_ABIS"}
        ;;
    *)
        echo "usage: $0 [ios] [android]" >&2
        exit 2
        ;;
    esac
done
