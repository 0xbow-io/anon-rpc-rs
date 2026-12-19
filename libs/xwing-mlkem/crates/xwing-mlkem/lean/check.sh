#!/usr/bin/env bash
# xwing-mlkem's Lean development: the Charon and Aeneas extraction of the crate (X-Wing and
# MLKEM1024-P384 over ml-kem's extraction), every proof against the specification in
# libs/xwing-mlkem/lean, and the axiom list, through the workspace's check (lean/harness/check.sh
# names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=XwingMlkemCrate
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::mlkem1024_p384 crate::xwing)
# ML-KEM runs through ml-kem's extraction. No extracted function compares two errors.
readonly CHARON_ARGS=(--opaque ml_kem --opaque keccak_kmac --opaque ecc_p384 --opaque x25519
  --opaque ct_wipe --exclude '{impl core::cmp::PartialEq<_> for crate::mlkem1024_p384::Error}'
  --exclude '{impl core::cmp::Eq for crate::mlkem1024_p384::Error}')
readonly EXTERNAL_TYPES=(ecc_field.element.Fe ecc_field.modulus.Modulus ecc_p384.Error
  ecc_p384.field.ScalarField keccak_kmac.fips202.Sha3_256 ml_kem.mlkem.Error
  ml_kem.mlkem.SharedSecret ml_kem.mlkem1024.DecapsulationKey ml_kem.mlkem1024.EncapsulationKey
  ml_kem.mlkem768.DecapsulationKey ml_kem.mlkem768.EncapsulationKey)
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe core.panicking.panic_bounds_check
  core.result.Result.is_err core.slice.Slice.as_chunks core.slice.Slice.first_chunk
  core.slice.Slice.split_first_chunk ct_wipe.barrier.barrier ct_wipe.wipe.Wipe.Blanket.wipe
  ecc_field.element.Fe.ZERO ecc_p384.Error.Insts.CoreFmtDebug.fmt
  ecc_p384.field.ScalarField.Insts.Ecc_fieldElementFieldParams6.MODULUS ecc_p384.hybrid.GENERATOR
  ecc_p384.hybrid.NELEM ecc_p384.hybrid.NSEED ecc_p384.hybrid.element_to_shared_secret
  ecc_p384.hybrid.exp ecc_p384.hybrid.exp_batch ecc_p384.hybrid.random_scalar
  keccak_kmac.fips202.Sha3_256.finalize keccak_kmac.fips202.Sha3_256.new
  keccak_kmac.fips202.Sha3_256.update keccak_kmac.fips202.shake256 ml_kem.mlkem.SEED_LEN
  ml_kem.mlkem.SharedSecret.as_bytes ml_kem.mlkem.SharedSecret.new ml_kem.mlkem1024.CIPHERTEXT_LEN
  ml_kem.mlkem1024.DecapsulationKey.Insts.CoreCloneClone.clone
  ml_kem.mlkem1024.DecapsulationKey.decapsulate ml_kem.mlkem1024.DecapsulationKey.encapsulation_key
  ml_kem.mlkem1024.DecapsulationKey.from_seed ml_kem.mlkem1024.ENCAPSULATION_KEY_LEN
  ml_kem.mlkem1024.EncapsulationKey.Insts.CoreCloneClone.clone
  ml_kem.mlkem1024.EncapsulationKey.as_bytes ml_kem.mlkem1024.EncapsulationKey.encapsulate_derand
  ml_kem.mlkem1024.EncapsulationKey.from_bytes ml_kem.mlkem768.CIPHERTEXT_LEN
  ml_kem.mlkem768.DecapsulationKey.Insts.CoreCloneClone.clone
  ml_kem.mlkem768.DecapsulationKey.decapsulate ml_kem.mlkem768.DecapsulationKey.encapsulation_key
  ml_kem.mlkem768.DecapsulationKey.from_seed ml_kem.mlkem768.ENCAPSULATION_KEY_LEN
  ml_kem.mlkem768.EncapsulationKey.Insts.CoreCloneClone.clone
  ml_kem.mlkem768.EncapsulationKey.as_bytes ml_kem.mlkem768.EncapsulationKey.encapsulate_derand
  ml_kem.mlkem768.EncapsulationKey.from_bytes x25519.x25519 x25519.x25519_base)
readonly RELATIVE_SOURCES=true

# A package may import this extraction with others that declare an `Error`.
extraction_extra() {
  drop_discriminant "$1" mlkem1024_p384.Error
}

lean_check "$@"
