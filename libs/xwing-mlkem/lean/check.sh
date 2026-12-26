#!/usr/bin/env bash
# Compiles the ML-KEM specification, with the Keccak one it requires, and runs it on the vectors
# under ../crates/ml-kem/tests/data.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=XwingMlkem
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=XwingMlkemVectors
# The fast run leaves out the ML-KEM Wycheproof groups, which the full run adds.
readonly VECTOR_RUNS=('../crates ntt mlkem768-acvp mlkem1024-acvp' 'vectors-official')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=vectors-official/official.py
readonly VECTOR_RUNS_FULL=('' 'vectors-official' 'vectors-full')
lean_check "$@"
