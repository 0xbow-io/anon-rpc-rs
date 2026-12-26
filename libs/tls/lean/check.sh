#!/usr/bin/env bash
# Compiles the TLS 1.3 client specification, with the SHA-2, AEAD, ecc, X-Wing and ML-KEM, and RSA
# ones it requires, and runs it on every trace and refusal vector under vectors/.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Tls
# The specification states no theorem yet; the escape-hatch scan and the vectors are its check.
readonly AXIOM_AUDIT=false
readonly VECTORS=TlsVectors
readonly VECTOR_RUNS=('' 'vectors-official')
lean_check "$@"
