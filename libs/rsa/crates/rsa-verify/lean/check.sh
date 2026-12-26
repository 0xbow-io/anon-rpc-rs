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
# sha2-hmac's hashers are another crate's types.
# RsaVerify/TypesExternal.lean and FunsExternal.lean take them, and ecc-field's `pow_vartime`, from
# those crates' own extractions (libs/ecc/crates/field/lean and libs/sha2/crates/sha2-hmac/lean),
# where they are proved equal to modular arithmetic and to FIPS 180-4.
readonly EXTERNAL_TYPES=(sha2_hmac.sha256.Sha224 sha2_hmac.sha256.Sha256
  sha2_hmac.sha512.Sha384 sha2_hmac.sha512.Sha512 sha2_hmac.sha512.Sha512_224
  sha2_hmac.sha512.Sha512_256)
readonly EXTERNAL_FUNS=(ecc_field.public.MAX_PUBLIC_LIMBS ecc_field.wide.pow_vartime
  sha2_hmac.sha256.Sha224.finalize
  sha2_hmac.sha256.Sha224.new sha2_hmac.sha256.Sha224.update sha2_hmac.sha256.Sha256.finalize
  sha2_hmac.sha256.Sha256.new sha2_hmac.sha256.Sha256.update sha2_hmac.sha512.Sha384.finalize
  sha2_hmac.sha512.Sha384.new sha2_hmac.sha512.Sha384.update sha2_hmac.sha512.Sha512.finalize
  sha2_hmac.sha512.Sha512.new sha2_hmac.sha512.Sha512.update
  sha2_hmac.sha512.Sha512_224.finalize sha2_hmac.sha512.Sha512_224.new
  sha2_hmac.sha512.Sha512_224.update sha2_hmac.sha512.Sha512_256.finalize
  sha2_hmac.sha512.Sha512_256.new sha2_hmac.sha512.Sha512_256.update)
readonly RELATIVE_SOURCES=true

# The other targets' extractions: the crate has no `#[cfg]`, but it calls ecc-field's
# `wide::pow_vartime` and sha2-hmac's hashers, which each target compiles from code of its own, so
# each extraction binds them to those crates' builds for the target (RsaVerify/<N>/FunsExternal.lean):
# wasm32 with `simd128`, as the browser worker ships it, Android's armv7 and i686, and x86_64, where
# ecc-field compiles the host's code. Their namespaces are `rsa_verify.wasm32`, `rsa_verify.armv7`,
# `rsa_verify.i686` and `rsa_verify.x86`, and every type is the host's. Charon's toolchain has no
# rust-std for armv7 or i686, so cargo builds core and alloc from its rust-src.
readonly EXTRACTIONS=(Wasm32 Armv7 I686 X86)
readonly SHARED_TYPES=(asn1.Oid asn1.Integer asn1.SimpleParameters asn1.HashAlgorithm
  asn1.MaskGenParameters asn1.MaskGenAlgorithm asn1.RsassaPssParams asn1.AlgorithmParameters
  asn1.AlgorithmIdentifier hash_id.HashId hash_id.Hashes hash_id.Sha2 pkcs1.EncodeError
  primitive.OutOfRange public_key.PublicKey pss.PssParams pss.Inconsistent public_key.KeyError
  tls.KeyOid tls.PssScheme x509.PssParamsId verify.representative.closure verify.Refusal
  x509.UseError x509.SignatureAlgorithm x509.KeyAlgorithm tls.Pkcs1Scheme verify.Output
  x509.ParamsError x509.AlgorithmError)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly X86_TARGET=x86_64-apple-darwin
for target in Wasm32 Armv7 I686 X86; do
  eval "readonly ${target}_START_FROM=(\"\${START_FROM[@]}\")"
  eval "readonly ${target}_CHARON_ARGS=(\"\${CHARON_ARGS[@]}\")"
  eval "readonly ${target}_HOST_TYPES=(\"\${SHARED_TYPES[@]}\")"
  eval "readonly ${target}_EXTERNAL_TYPES=(\"\${EXTERNAL_TYPES[@]}\")"
  eval "readonly ${target}_EXTERNAL_FUNS=(\"\${EXTERNAL_FUNS[@]}\")"
done

lean_check "$@"
