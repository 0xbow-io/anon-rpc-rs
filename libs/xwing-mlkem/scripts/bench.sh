#!/bin/sh
# Native counts are instructions retired (/usr/bin/time -l on macOS, perf stat on Linux). The
# wasm counts are wasmtime fuel (executed wasm operators) from crates/xwing-mlkem-bench/wasm-fuel,
# and the wasm wall times are wasmtime's.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
bench_dir="$root/crates/xwing-mlkem-bench"
bench="$bench_dir/Cargo.toml"
which=${1:-all}
[ $# -gt 0 ] && shift

native() {
  cargo build --quiet --release --manifest-path "$bench" -p xwing-mlkem-bench
  echo "### native $(uname -m)"
  "$bench_dir/target/release/measure" "$@"
}

fuel_host() {
  cargo build --quiet --release --manifest-path "$root/crates/xwing-mlkem-bench/wasm-fuel/Cargo.toml"
  echo "$root/crates/xwing-mlkem-bench/wasm-fuel/target/release/wasm-fuel"
}

wasm() {
  name=$1
  flags=$2
  shift 2
  host=$(fuel_host)
  CARGO_TARGET_DIR="$bench_dir/target/$name" RUSTFLAGS="$flags" cargo build --quiet --release \
    --manifest-path "$bench" -p xwing-mlkem-bench --bin ops --target wasm32-wasip1
  cargo build --quiet --release --manifest-path "$bench" -p xwing-mlkem-bench --bin measure
  echo "### $name"
  "$bench_dir/target/release/measure" --wasm "$bench_dir/target/$name/wasm32-wasip1/release/ops.wasm" \
    --fuel-host "$host" --iters 200 --reps 1 "$@"
}

case $which in
  native) native "$@" ;;
  wasm) wasm wasm-scalar "" "$@" ;;
  wasm-simd128) wasm wasm-simd128 "-C target-feature=+simd128" "$@" ;;
  all)
    native "$@"
    wasm wasm-scalar "" "$@"
    wasm wasm-simd128 "-C target-feature=+simd128" "$@"
    ;;
  *) echo "unknown target $which" >&2; exit 2 ;;
esac
