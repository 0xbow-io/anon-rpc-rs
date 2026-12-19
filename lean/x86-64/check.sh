#!/usr/bin/env bash
# Compiles the Intel 64 instruction models and their theorems, audits the theorems' axioms, and
# runs the models on the known answers under vectors/. `kat.sh` records the full run and
# `check.sh --full` checks it.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=X86_64
readonly VECTORS=X86_64Kat
readonly VECTOR_RUNS=('vectors')
# kat.sh's output: 100,000 runs of each intrinsic.
readonly VECTOR_RUNS_FULL=('../.lake/x86-64-kat')
lean_check "$@"
