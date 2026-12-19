#!/usr/bin/env bash
# Compiles the WebAssembly simd128 intrinsic models and their lane theorems, audits the theorems'
# axioms, and runs the models on the known answers node gave under vectors/. `kat.sh` records the
# full run under node and `check.sh --full` checks it.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=WasmSimd128
readonly VECTORS=WasmSimd128Kat
readonly VECTOR_RUNS=('vectors')
# kat.sh's output: 100,000 runs of each intrinsic under node.
readonly VECTOR_RUNS_FULL=('../.lake/wasm-simd128-kat')
lean_check "$@"
