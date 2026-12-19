#!/usr/bin/env bash
# Compiles the P-384 specification, with the Keccak one it requires, and runs it on its vectors
# under vectors/. curves-vectors/check.sh runs the other curves.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Ecc
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=Vectors
lean_check "$@"
