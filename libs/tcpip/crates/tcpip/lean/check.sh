#!/usr/bin/env bash
# tcpip-client's Lean development: the Charon and Aeneas extraction of the sequence arithmetic
# (src/seq.rs) and the checksum's folds (src/checksum.rs), every proof and the axiom list, through
# the workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Tcpip
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(
  crate::seq::_::add crate::seq::_::sub crate::seq::_::since
  crate::seq::_::lt crate::seq::_::le crate::seq::_::gt crate::seq::_::ge
  crate::seq::_::within crate::seq::_::max crate::seq::_::min
  crate::checksum::halves crate::checksum::fold32 crate::checksum::fold
  crate::checksum::finish crate::checksum::verifies
)
readonly CARGO_ARGS=(--lib)
readonly EXTERNAL_TYPES=()
readonly EXTERNAL_FUNS=()
readonly RELATIVE_SOURCES=true

lean_check "$@"
