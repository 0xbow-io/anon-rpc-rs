#!/usr/bin/env bash
# Compiles the inflate specification and runs it on the crate's known-answer vectors.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Inflate
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=InflateVectors
readonly VECTOR_RUNS=('../vectors/inflate.txt')
lean_check "$@"
