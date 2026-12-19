#!/usr/bin/env bash
# Compiles the Keccak specification and its lane-level permutation, audits the axioms of the
# theorems the compiled code relies on, and runs the specification on every vector file under
# vectors/.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Keccak
readonly VECTORS=KeccakVectors
readonly VECTOR_RUNS=('' 'vectors-official')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=vectors-official/official.py
readonly VECTOR_RUNS_FULL=('' 'vectors-official' 'vectors-full')
lean_check "$@"
