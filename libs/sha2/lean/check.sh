#!/usr/bin/env bash
# Compiles the SHA-2, HMAC, HKDF, MGF1, PBKDF2 and scrypt specification and runs it on every
# vector file under vectors/ and vectors-long/, FIPS 180's million-byte and gigabyte messages.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Sha2
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=Sha2Vectors
readonly VECTOR_RUNS=('vectors vectors-long' 'vectors-official')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=vectors-official/official.py
readonly VECTOR_RUNS_FULL=('vectors vectors-long' 'vectors-official' 'vectors-full')
lean_check "$@"
