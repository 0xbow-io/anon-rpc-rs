#!/usr/bin/env bash
# Extracts the portable SHA-1 code with Charon and Aeneas, checks the proofs that it computes
# FIPS 180-4's SHA-1, audits their axioms, and runs the specification on the vectors under
# vectors/ and on NIST's CAVP response files in the crate's tests/data.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
readonly LIB=Sha1
CRATE=$(dirname "$LEAN_PACKAGE")/crates/sha1
# The FEAT_SHA1 kernel is outside the extraction: its intrinsics have no Aeneas model.
readonly START_FROM=(crate::sha1 crate::Sha1 crate::compress crate::portable)
readonly CHARON_ARGS=(--opaque crate::aarch64)
readonly EXTERNAL_FUNS=(aarch64.available aarch64.compress core.slice.Slice.as_chunks
  core.slice.raw.from_ref)
readonly RELATIVE_SOURCES=true
readonly VECTORS=Sha1Vectors
readonly VECTOR_RUNS=('vectors ../crates/sha1/tests/data')
lean_check "$@"
