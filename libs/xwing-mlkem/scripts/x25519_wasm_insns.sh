#!/bin/sh
# Each row runs twice, for LOW and HIGH operations; the difference of the
# process totals reported by `/usr/bin/time -l`, divided by HIGH - LOW,
# cancels Node start-up and compilation. The minimum of three such
# differences is printed.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
mode=${1:-simd128}
[ $# -gt 0 ] && shift
case $mode in
  simd128) flags="-C target-feature=+simd128" ;;
  scalar) flags="" ;;
  *) echo "mode must be simd128 or scalar" >&2; exit 2 ;;
esac
rows=${*:-"x25519 batch/32 dalek/x25519"}
low=${LOW:-256}
high=${HIGH:-1280}
target_dir="$root/target/wasm-insns-$mode"

wasm=$(cd "$root/crates/xwing-mlkem-bench" && RUSTFLAGS="$flags" CARGO_TARGET_DIR="$target_dir" \
  cargo bench -q --bench x25519_insns --target wasm32-wasip1 \
  --no-run --message-format=json |
  node -e 'let s="";process.stdin.on("data",d=>s+=d).on("end",()=>{for(const l of s.split("\n")){if(!l)continue;const m=JSON.parse(l);if(m.executable&&m.target&&m.target.name==="x25519_insns")console.log(m.executable)}})')

count() {
  /usr/bin/time -l node --no-warnings "$root/scripts/x25519_wasi_run.mjs" "$wasm" --run "$1" "$2" 2>&1 >/dev/null |
    awk -v k="$3" '$0 ~ k {print $1}'
}

printf '%-14s %12s %12s\n' row insns/op cycles/op
for row in $rows; do
  best_i=""
  best_c=""
  for _ in 1 2 3; do
    i0=$(count "$row" "$low" "instructions retired")
    i1=$(count "$row" "$high" "instructions retired")
    c0=$(count "$row" "$low" "cycles elapsed")
    c1=$(count "$row" "$high" "cycles elapsed")
    di=$(( (i1 - i0) / (high - low) ))
    dc=$(( (c1 - c0) / (high - low) ))
    if [ -z "$best_i" ] || [ "$di" -lt "$best_i" ]; then best_i=$di; fi
    if [ -z "$best_c" ] || [ "$dc" -lt "$best_c" ]; then best_c=$dc; fi
  done
  printf '%-14s %12s %12s\n' "$row" "$best_i" "$best_c"
done
