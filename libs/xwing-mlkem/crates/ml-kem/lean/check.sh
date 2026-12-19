#!/usr/bin/env bash
# ml-kem's Lean development: the Charon and Aeneas extraction of the crate (the ML-KEM core for
# both parameter sets), every proof against the specification in libs/xwing-mlkem/lean, and the
# axiom list, through the workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=MlKemCrate
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::mlkem crate::mlkem768 crate::mlkem1024
  crate::mlkem::encode::decompress10_fused)
# No extracted function compares two errors.
readonly CHARON_ARGS=(--opaque keccak_kmac --opaque ct_choice --opaque ct_wipe
  --exclude '{impl core::cmp::PartialEq<_> for crate::mlkem::Error}'
  --exclude '{impl core::cmp::Eq for crate::mlkem::Error}')
readonly EXTERNAL_TYPES=(ct_choice.choice.Choice keccak_kmac.fips202.Sha3_512 keccak_kmac.fips202.Shake128 keccak_kmac.fips202.Shake256
  keccak_kmac.sponge.Domain keccak_kmac.sponge.Squeezing keccak_kmac.x2.SpongeX2)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_choiceTraitsCtSelect.ct_select Array.Insts.Ct_wipeWipeWipe.wipe
  I16.Insts.CoreConvertFromU8.from U8.Insts.Ct_choiceTraitsCtSelect.ct_select
  core.panicking.panic_bounds_check core.slice.Slice.as_chunks core.slice.Slice.last_chunk
  ct_choice.barrier.hide ct_choice.choice.Choice.from_zero ct_choice.traits.CtSelect.ct_assign.default
  ct_wipe.wipe.Wipe.Blanket.wipe
  keccak_kmac.fips202.SHAKE128_RATE keccak_kmac.fips202.Sha3_512.finalize keccak_kmac.fips202.Sha3_512.new
  keccak_kmac.fips202.Sha3_512.update keccak_kmac.fips202.Shake128.finalize
  keccak_kmac.fips202.Shake128.new keccak_kmac.fips202.Shake128.update
  keccak_kmac.fips202.Shake256.finalize keccak_kmac.fips202.Shake256.new
  keccak_kmac.fips202.Shake256.update keccak_kmac.fips202.sha3_256
  keccak_kmac.sponge.Domain.SHAKE keccak_kmac.sponge.Squeezing.squeeze
  keccak_kmac.sponge.Squeezing.squeeze_block keccak_kmac.x2.SpongeX2.absorb_final
  keccak_kmac.x2.SpongeX2.squeeze_blocks)
readonly RELATIVE_SOURCES=true

# xwing-mlkem's and tls-client-floor's packages import this extraction with others that declare an
# `Error`.
extraction_extra() {
  drop_discriminant "$1" mlkem.Error
}

lean_check "$@"
