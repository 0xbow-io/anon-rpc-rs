#!/usr/bin/env bash
# Compiles the P-256, ECDSA, RFC 6979, DER, X25519 and Ed25519 specifications, with
# the SHA-2 one they hash with, and runs them on their vectors under ../vectors/.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=CurvesVectors
# The specifications state no theorem yet; the escape-hatch scan and the vectors are their check.
readonly AXIOM_AUDIT=false
readonly VECTORS=CurvesVectors
# The fast run leaves out ed25519-ring, the two Wycheproof ECDSA suites and ring-ecdsa-der, the
# slowest suites; every curve, encoding and signature scheme keeps a suite.
readonly VECTOR_RUNS=('../vectors p256-params p256-pai p256-cavp p256-nominal p256-hybrid p384-cavp x25519 edwards25519 montgomery der-edges rfc6979 ring-ecdsa-fixed ed25519-stellar' '../vectors-official')
# The full official sets, which official.py writes from the downloads it pins and git ignores.
readonly OFFICIAL=../vectors-official/official.py
readonly VECTOR_RUNS_FULL=('' '../vectors-official' '../vectors-full')
lean_check "$@"
