#!/usr/bin/env bash
# Compiles the ChaCha20-Poly1305, AES-GCM and AES-GCM-SIV specification and runs it on every
# vector file under vectors/.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Aead
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=AeadVectors
readonly VECTOR_RUNS=('' 'vectors-official')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=vectors-official/official.py
readonly VECTOR_RUNS_FULL=('' 'vectors-official' 'vectors-full')
lean_check "$@"
