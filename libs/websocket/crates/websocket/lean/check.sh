#!/usr/bin/env bash
# websocket's Lean development: the Charon and Aeneas extraction of the frame header codec, the
# proof that decoding inverts encoding, and the axiom list, through the workspace's check
# (lean/harness/check.sh names the pinned stack). `./check.sh --regen` rewrites the extraction.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Websocket
CRATE=$(dirname "$LEAN_PACKAGE")
readonly CARGO_ARGS=(--lib --no-default-features)
readonly START_FROM=(crate::header::encode_header crate::header::decode_header)
readonly EXTERNAL_TYPES=()
readonly EXTERNAL_FUNS=()
readonly RELATIVE_SOURCES=true

lean_check "$@"
