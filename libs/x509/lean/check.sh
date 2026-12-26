#!/usr/bin/env bash
# Compiles the DER, X.509 and MTC specification, with the SHA-2, ecc, RSA and ML-DSA ones it
# requires, and runs it on every vector file under vectors/.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=X509
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=X509Vectors
readonly VECTOR_RUNS=('' 'vectors-official')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=vectors-official/official.py
readonly VECTOR_RUNS_FULL=('' 'vectors-official' 'vectors-full')
lean_check "$@"
