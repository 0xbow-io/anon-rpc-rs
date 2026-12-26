#!/bin/bash
# usage: kernels.sh OUT LABEL LEVEL [--config VALUE]...
#
# Builds bench/profile/kernels with the root release profile, the final crate
# (the bench binary) at LEVEL and the caller crate at 3, the way anon-rpc and
# anon-rpc-tor sit in the libraries. Extra --config values go to cargo after
# the profile's. The binary goes to OUT/bin/LABEL.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=$1; label=$2; level=$3; shift 3
case $level in z|s) value="\"$level\"" ;; *) value=$level ;; esac
flags=()
while IFS= read -r flag; do flags+=(--config "$flag"); done < <(python3 "$here/shipped_profile.py")
flags+=(--config "profile.release.package.shipped-kernels.opt-level=$value")
flags+=(--config "profile.release.package.shipped-kernels-calls.opt-level=3")
mkdir -p "$out/bin"
(cd "$here/kernels" && cargo build --release --locked "${flags[@]}" "$@" > "$out/build-$label.log" 2>&1)
cp "$here/kernels/target/release/shipped-kernels" "$out/bin/$label"
