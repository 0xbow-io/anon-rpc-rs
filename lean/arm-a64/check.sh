#!/usr/bin/env bash
# Compiles the Arm A64 instruction models and their lane-level theorems, audits the theorems'
# axioms, and runs the models on the CPU's known answers under vectors/. `kat.sh` records the full
# run on this machine's CPU and `check.sh --full` checks it.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=ArmA64
readonly VECTORS=ArmA64Kat
readonly VECTOR_RUNS=('vectors')
# kat.sh's output: 100,000 runs of each intrinsic on the CPU that ran it.
readonly VECTOR_RUNS_FULL=('../.lake/arm-a64-kat')
lean_check "$@"
