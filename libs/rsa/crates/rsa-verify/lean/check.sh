#!/usr/bin/env bash
# rsa-verify's Lean development: the Charon and Aeneas extraction of the whole crate, every proof
# against the RSA specification in libs/rsa/lean, and the axiom list, through the workspace's
# check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"

readonly LIB=RsaVerify
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::asn1 crate::hash_id crate::integer crate::public_key crate::pkcs1
  crate::primitive crate::pss crate::verify crate::tls crate::x509)
# Formatting reaches core's formatter, which Aeneas can't read, and no verdict depends on it. The
# derived `PartialEq` of a type that holds borrows doesn't extract either; no function of the
# crate compares two such values, only a caller's or a test's code.
CHARON_ARGS=(--exclude '{impl core::fmt::Debug for _}' --exclude '{impl core::fmt::Display for _}'
  --exclude '{impl core::error::Error for _}')
for borrowing in asn1::SimpleParameters asn1::HashAlgorithm asn1::MaskGenParameters \
  asn1::MaskGenAlgorithm asn1::RsassaPssParams asn1::AlgorithmParameters \
  asn1::AlgorithmIdentifier public_key::PublicKey x509::PssParamsId x509::KeyAlgorithm \
  x509::SignatureAlgorithm tls::PssScheme tls::Pkcs1Scheme; do
  CHARON_ARGS+=(--exclude "{impl core::cmp::PartialEq<_> for crate::$borrowing}"
    --exclude "{impl core::cmp::Eq for crate::$borrowing}")
done
readonly CHARON_ARGS
# ecc-field's modulus and sha2-hmac's hashers are other crates' types.
# RsaVerify/TypesExternal.lean and FunsExternal.lean take them from those crates' own extractions
# (libs/ecc/crates/field/lean and libs/sha2/crates/sha2-hmac/lean), where they are proved
# equal to modular arithmetic and to FIPS 180-4.
readonly EXTERNAL_TYPES=(ecc_field.modulus.Modulus sha2_hmac.sha256.Sha224 sha2_hmac.sha256.Sha256
  sha2_hmac.sha512.Sha384 sha2_hmac.sha512.Sha512 sha2_hmac.sha512.Sha512_224
  sha2_hmac.sha512.Sha512_256)
readonly EXTERNAL_FUNS=(ecc_field.public.MAX_PUBLIC_LIMBS ecc_field.public.Modulus.new_public
  ecc_field.public.Modulus.pow_public sha2_hmac.sha256.Sha224.finalize
  sha2_hmac.sha256.Sha224.new sha2_hmac.sha256.Sha224.update sha2_hmac.sha256.Sha256.finalize
  sha2_hmac.sha256.Sha256.new sha2_hmac.sha256.Sha256.update sha2_hmac.sha512.Sha384.finalize
  sha2_hmac.sha512.Sha384.new sha2_hmac.sha512.Sha384.update sha2_hmac.sha512.Sha512.finalize
  sha2_hmac.sha512.Sha512.new sha2_hmac.sha512.Sha512.update
  sha2_hmac.sha512.Sha512_224.finalize sha2_hmac.sha512.Sha512_224.new
  sha2_hmac.sha512.Sha512_224.update sha2_hmac.sha512.Sha512_256.finalize
  sha2_hmac.sha512.Sha512_256.new sha2_hmac.sha512.Sha512_256.update)
readonly RELATIVE_SOURCES=true

lean_check "$@"
