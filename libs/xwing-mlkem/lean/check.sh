#!/usr/bin/env bash
# Compiles the ML-KEM, X-Wing and hybrid KEM specification, with the Keccak and P-384 ones it
# requires, and runs it on the vectors under ../crates/ml-kem/tests/data and
# ../crates/xwing-mlkem/tests/data.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=XwingMlkem
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=XwingMlkemVectors
# The fast run leaves out the ML-KEM Wycheproof groups, 1,155 of the full run's 1,348 KEM
# cases and four fifths of its time, and the RFC 7748 1,000,000-iteration X25519 group; the full
# run adds them.
readonly VECTOR_RUNS=('../crates ntt x25519 mlkem768-acvp mlkem1024-acvp xwing hybrid' 'vectors-official')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=vectors-official/official.py
readonly VECTOR_RUNS_FULL=('' 'vectors-official' 'vectors-full')
lean_check "$@"
