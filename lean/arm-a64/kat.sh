#!/usr/bin/env bash
# Runs every intrinsic the SHA-1, SHA-2, SHA-3, AES, GHASH, Adler-32 and CRC-32 kernels call on this
# CPU, RUNS times each (default 100,000) over the examples' fixed operand streams, into
# lean/.lake/arm-a64-kat/, then checks the instruction models against all of it with
# `check.sh --full`. Each `<crate>_arm_kat*` example of the crates below writes one file:
# `<crate>.txt` for `<crate>_arm_kat`, `<crate>-<suffix>.txt` for `<crate>_arm_kat_<suffix>`, where
# `<crate>` is the crate's directory. Needs an aarch64 CPU with FEAT_SHA1, FEAT_SHA256, FEAT_SHA512,
# FEAT_SHA3, FEAT_AES, FEAT_PMULL and FEAT_CRC32. `kat.sh --sample` rewrites the committed sample
# under vectors/ (128 runs each) instead.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
if [[ "${1:-}" == --sample ]]; then
  out=$here/vectors
  runs=128
else
  out=$repo/lean/.lake/arm-a64-kat
  runs=${1:-100000}
fi
mkdir -p "$out"
cd "$repo"
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m)
# Each entry is a crate's directory and its package.
for entry in libs/sha2/crates/sha2-hmac libs/keccak/crates/keccak-kmac \
  libs/aead/crates/aes-gcm:provisional-aes-gcm \
  libs/aead/crates/chacha20-poly1305:provisional-chacha20-poly1305 \
  libs/sha1/crates/sha1:sha1-digest libs/inflate:inflate-decoder; do
  dir=${entry%%:*}
  crate=$(basename "$dir")
  package=$(basename "${entry#*:}")
  for example in "$dir"/examples/*_arm_kat*.rs; do
    example=$(basename "$example" .rs)
    file=$crate${example#*_arm_kat}
    {
      echo "# $cpu: cargo run -p $package --example $example -- $runs"
      cargo run --locked --release -q -p "$package" --example "$example" -- "$runs"
    } >"$out/${file/_/-}.txt"
  done
done
echo "kat: $(cat "$out"/*.txt | wc -l | tr -d ' ') lines from $cpu in $out"
[[ "${1:-}" == --sample ]] || exec "$here/check.sh" --full
