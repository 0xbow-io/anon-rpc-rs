#!/usr/bin/env bash
# Compiles the ML-DSA specification, with the Keccak and SHA-2 ones it requires, and runs it on
# its vectors under vectors/.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=MlDsa
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=MlDsaVectors
readonly VECTOR_RUNS=('vectors zetas rounding exhaustive hint acvp-sigver oracle-verify bounds')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=vectors-official/official.py
readonly VECTOR_RUNS_FULL=(vectors vectors-full)
lean_check "$@"
