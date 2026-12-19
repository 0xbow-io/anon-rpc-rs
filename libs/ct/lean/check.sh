#!/usr/bin/env bash
# ct-choice's Lean development: the Charon and Aeneas extraction of the safe core (the choice,
# selection, equality and ordering), every proof and the axiom list, through the workspace's check
# (lean/harness/check.sh names the pinned stack). ct-wipe's volatile writes, compiler fence and
# assembly barrier are outside it: its Kani harnesses and scripts/ct_asm.sh check those.
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=Ct
CRATE=$(dirname "$LEAN_PACKAGE")/crates/choice
readonly START_FROM=(
  crate::choice::Choice::from_bit crate::choice::Choice::from_bool crate::choice::Choice::from_mask
  crate::choice::Choice::from_nonzero crate::choice::Choice::from_zero
  crate::choice::Choice::from_eq crate::choice::Choice::from_lt
  crate::choice::Choice::mask crate::choice::Choice::and crate::choice::Choice::or
  crate::choice::Choice::xor crate::choice::Choice::complement crate::choice::Choice::select
  crate::choice::Choice::to_bool
  '{impl crate::traits::CtEq for _}::ct_difference'
  '{impl crate::traits::CtSelect for _}::ct_select'
  '{impl crate::traits::CtOrd for _}::ct_lt'
  crate::traits::CtOrd::ct_gt crate::traits::CtOrd::ct_le crate::traits::CtOrd::ct_ge
  crate::choice
)
# The barrier (src/barrier.rs) is inline assembly, so the extraction keeps it opaque. Choice's
# derived Debug only formats.
readonly CHARON_ARGS=(--opaque crate::barrier --exclude '{impl core::fmt::Debug for _}')
# The functions the extraction may leave external, defined by hand in Ct/FunsExternal.lean: the
# barrier as the identity, and the standard library's as Rust documents them.
readonly EXTERNAL_FUNS=(barrier.hide barrier.hide_in_register core.num.U64.wrapping_neg)
readonly RELATIVE_SOURCES=true

lean_check "$@"
