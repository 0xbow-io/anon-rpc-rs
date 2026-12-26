#!/usr/bin/env bash
# os-entropy's Lean development: the Charon and Aeneas extraction of the fill loops every platform
# runs (src/policy.rs), every proof and the axiom list, through the workspace's check
# (lean/harness/check.sh names the pinned stack). The systems' calls are the loops' trait
# arguments, so the theorems hold for every source that meets the model each one states.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=OsEntropy
CRATE=$(dirname "$LEAN_PACKAGE")/crates/os-entropy
# `fuzz` compiles every platform's loop on any host, as it does for the replay.
readonly CARGO_ARGS=(--lib --features fuzz)
readonly START_FROM=(
  crate::policy::chunked crate::policy::counted::until_full crate::policy::counted::until_seeded
  crate::policy::counted::with_fallback crate::policy::GETENTROPY_MAX
  crate::policy::GET_RANDOM_VALUES_MAX crate::MAX_ENTROPY_CALLS
)
readonly RELATIVE_SOURCES=true

lean_check "$@"
