#!/usr/bin/env bash
# ct-wipe's Lean development: the Charon and Aeneas extraction of every `Wipe` implementation but
# `Vec`'s and `String`'s, whose spare capacity Aeneas's model of a vector doesn't have, and of
# `Secret`; every proof; and the axiom list, through the workspace's check (lean/harness/check.sh
# names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=CtWipe
CRATE=$(dirname "$LEAN_PACKAGE")
readonly CARGO_ARGS=(--no-default-features)
readonly START_FROM=(
  '{impl crate::wipe::Wipe for _}' '{impl crate::wipe::Plain for _}'
  '{impl core::ops::drop::Drop for crate::secret::Secret<_>}'
  '{impl core::clone::Clone for crate::secret::Secret<_>}'
  '{impl core::ops::deref::Deref for crate::secret::Secret<_>}'
  '{impl core::ops::deref::DerefMut for crate::secret::Secret<_>}' crate::secret::_::new
)
# The barrier is inline assembly and the volatile store takes a raw pointer, so both stay opaque.
# So does the constant that says whether the target has the barrier: the proofs hold either way.
readonly CHARON_ARGS=(
  --opaque crate::barrier --opaque crate::fill::volatile_each
)
readonly EXTERNAL_FUNS=(
  Char.Insts.CoreCloneClone.clone Char.Insts.CoreDefaultDefault.default
  MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
  barrier.ASSEMBLY barrier.barrier
  core.mem.size_of core.slice.Slice.as_chunks_mut core.slice.SliceArray.as_flattened_mut
  core.slice.raw.from_mut core.str.Str.as_bytes_mut core.sync.atomic.compiler_fence
  fill.volatile_each
)
readonly RELATIVE_SOURCES=true

lean_check "$@"
