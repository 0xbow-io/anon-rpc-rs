#!/bin/sh
# Lists the conditional branches and select instructions that release codegen emits in the
# decapsulation path of ML-KEM-768 and ML-KEM-1024 on aarch64, each with its target label, so a
# compiler change that turns the implicit rejection's masked selection or comparison into a branch
# is visible. The constant-time review records what each one decides.
#
# Expected: in the decapsulations and re-encryptions, only loop back-edges and bounds checks on
# constant offsets; in `ct::eq_mask` and `ct::conditional_copy`, none.
#
# Usage: mlkem_ct_asm.sh [<out>]   (default out: target/mlkem-ct-asm)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
out=${1:-$root/target/mlkem-ct-asm}
target=aarch64-apple-darwin
(cd "$root" && CARGO_TARGET_DIR="$out" cargo rustc -q --release -p provisional-ml-kem --lib \
  --target "$target" -- --emit asm -C codegen-units=1 >/dev/null)
deps=$out/$target/release/deps
asm=$(ls -t "$deps"/ml_kem-*.s | head -1)
# shellcheck disable=SC2086
awk '
  /^[_$.A-Za-z0-9]*(11decapsulate|7encrypt|7decrypt|7eq_mask|16conditional_copy)[_$.A-Za-z0-9]*:$/ {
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
