#!/bin/sh
# Lists the conditional branches and select instructions that release codegen emits in the
# decapsulation path of ML-KEM-768, ML-KEM-1024 and MLKEM1024-P384 on aarch64, each with its
# target label, so a compiler change that turns the implicit rejection's masked selection or
# comparison into a branch is visible. The constant-time review records what each one decides.
#
# Expected: in the ML-KEM decapsulations and re-encryptions, only loop back-edges and bounds
# checks on constant offsets; in `ct::eq_mask` and `ct::conditional_copy`, none; in the hybrid
# decapsulation, the explicit rejection of an invalid `ct_T` (public) and the call's error
# returns. The P-384 arithmetic lies in `ecc-p384`, whose own review covers it.
#
# Usage: mlkem_ct_asm.sh [<out>]   (default out: target/mlkem-ct-asm)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/target/mlkem-ct-asm}
target=aarch64-apple-darwin
# The ML-KEM decapsulations are ml-kem's code and the hybrid's is xwing-mlkem's, so the script
# reads both crates' assembly.
for package in provisional-ml-kem xwing-mlkem; do
  (cd "$root" && CARGO_TARGET_DIR="$out" cargo rustc -q --release -p "$package" --lib \
    --target "$target" -- --emit asm -C codegen-units=1 >/dev/null)
done
deps=$out/$target/release/deps
asm="$(ls -t "$deps"/ml_kem-*.s | head -1) $(ls -t "$deps"/xwing_mlkem-*.s | head -1)"
# shellcheck disable=SC2086
awk '
  /^[_$.A-Za-z0-9]*(11decapsulate|7encrypt|7decrypt|7eq_mask|16conditional_copy|12shared_point|8combiner)[_$.A-Za-z0-9]*:$/ {
    fn = $0; n = 0; next
  }
  fn != "" && /^[[:space:]]+(b[.][a-z]+|cbn?z|tbn?z|csel|csinc|csinv|csneg|cset|csetm|cneg|cinc|cinv)[[:space:]]/ {
    n++; lines = lines "\n    " $0
  }
  fn != "" && /\.cfi_endproc/ {
    printf "%s: %d conditional%s\n", fn, n, lines
    fn = ""; lines = ""
  }
' $asm
