#!/usr/bin/env bash
# x509-verify's Lean development: the Charon and Aeneas extraction of the DER core, certificate and
# extension decoding, names, the signature dispatch, Merkle Tree certificates and the path search,
# every proof against the specification in libs/x509/lean, and the axiom list, through the
# workspace's check (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$REPO/lean/harness/shared-types.sh"

readonly LIB=X509Verify
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=(crate::der::decode_tag crate::der::decode_length crate::der::read_tlv
  crate::der::decode_boolean crate::der::check_integer crate::der::integer_to_u128
  crate::der::decode_bit_string crate::der::BitString::octets crate::der::BitString::bit
  crate::der::BitString::named_bits_minimal crate::der::decode_null crate::der::check_oid
  crate::der::check_relative_oid crate::der::decode_utc_time crate::der::decode_generalized_time
  crate::der::DateTime::seconds crate::der::check_string crate::der::padded_le
  crate::generic::decode crate::generic::decode_element crate::cert::Certificate::decode
  crate::path::verify_server crate::path::validate_path crate::path::TrustAnchor::from_certificate
  crate::path::TrustAnchor::from_mtc_ca crate::path::TrustAnchor::with_applied_constraints
  crate::extensions::NameConstraints::decode crate::mtc::MtcCa::from_certificate
  crate::mtc::verify_consistency_proof crate::mtc::covering_subtrees)
# rsa-verify's identifier types are extracted with the crate, because it builds and matches them.
# Its identifier functions are that crate's own extraction.
readonly CHARON_ARGS=(--include rsa_verify::x509 --include rsa_verify::asn1
  --include rsa_verify::hash_id --opaque rsa_verify::x509::key_algorithm
  --opaque rsa_verify::x509::signature_algorithm --opaque rsa_verify::x509::signature_allowed
  --opaque rsa_verify::x509::pkcs1v15_hash_of --opaque rsa_verify::asn1::_::equals
  --opaque sha2_hmac)
# X509Verify/TypesExternal.lean takes it from sha2-hmac's own extraction.
readonly EXTERNAL_TYPES=(sha2_hmac.sha256.Sha256)
# X509Verify/FunsExternal.lean defines each: SHA-256 as sha2-hmac's extraction defines it,
# rsa-verify's identifier functions as its extraction defines them, and the standard library's as
# Rust documents them.
readonly EXTERNAL_FUNS=(U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
  U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from
  Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from core.num.U64.checked_next_power_of_two
  core.num.U8.is_ascii_alphanumeric core.num.U8.is_ascii_digit core.num.Usize.saturating_mul
  core.ops.range.RangeInclusive.contains
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch
  core.result.Result.is_ok_and core.result.Result.ok core.slice.Slice.last
  core.slice.Slice.split_first core.slice.ascii.SliceU8.is_ascii
  rsa_verify.asn1.Integer.equals rsa_verify.x509.key_algorithm rsa_verify.x509.pkcs1v15_hash_of
  rsa_verify.x509.signature_algorithm rsa_verify.x509.signature_allowed
  sha2_hmac.sha256.Sha256.finalize sha2_hmac.sha256.Sha256.new
  sha2_hmac.sha256.Sha256.update)
readonly RELATIVE_SOURCES=true
# The wasm32 extraction, with `simd128` as the browser worker builds it: the same code, which has no
# `#[cfg]`, over rsa-verify's and sha2-hmac's wasm32 builds. It shares every type with the host, and
# X509Verify/Proofs/Wasm32.lean proves each function equal to the host's with sha2-hmac's `carry`.
readonly EXTRACTIONS=(Wasm32 Armv7 I686 X86)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_NAMESPACE=x509_verify.wasm32
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Wasm32_HOST_TYPES=(rsa_verify.asn1.Oid rsa_verify.asn1.Integer rsa_verify.asn1.SimpleParameters
  rsa_verify.asn1.HashAlgorithm rsa_verify.asn1.MaskGenParameters
  rsa_verify.asn1.MaskGenAlgorithm rsa_verify.asn1.RsassaPssParams
  rsa_verify.asn1.AlgorithmParameters rsa_verify.asn1.AlgorithmIdentifier
  rsa_verify.hash_id.HashId
  rsa_verify.x509.PssParamsId rsa_verify.x509.UseError rsa_verify.x509.SignatureAlgorithm
  rsa_verify.x509.KeyAlgorithm rsa_verify.x509.ParamsError rsa_verify.x509.AlgorithmError
  der.Class der.Tag reader.Element cert.AlgorithmIdentifier reader.Reader der.DerError error.Error
  der.Tlv der.DateTime der.BitString generic.Primitive generic.Visitor generic.Frame
  generic.Stack generic.Check cert.Attribute cert.Name cert.SetOrder cert.RdnAttribute
  scan.Component cert.Rdn cert.Validity cert.Spki cert.Extension cert.Extensions
  cert.KeepExtension scan.ElementStep reader.Elements cert.Seen scan.Test cert.KeptId
  extensions.Values cert.Identifiers cert.ListedExtension cert.TbsCertificate cert.Certificate
  extensions.BasicConstraints extensions.KeyPurpose extensions.GeneralName extensions.AltName
  extensions.Subtree extensions.NameConstraints extensions.Decoded extensions.Collect
  mtc.Message mtc.Tls mtc.Cosignature mtc.MtcProof mtc.Cosigner mtc.TrustedSubtree
  mtc.CosignerPolicy mtc.MtcCa mtc.HasId mtc.CosignedBy signature.Scheme signature.MlDsaSet
  signature.SignatureAlgorithm signature.Curve signature.PublicKey signature.Verifier
  mtc.Missing mtc.Cosigned names.Prepared names.MatchesAttribute scan.ElementTest
  names.Unmatched path.AnchorKey path.TrustAnchor path.Parsed path.Permit path.Permitted
  path.Exclude path.PermitBy scan.Step path.ExcludeBy path.CheckNames path.Constrained
  path.Validate path.PathState path.ReferenceId path.Presents path.Certs path.Intermediates
  path.Graph path.Anchors path.Issues path.Encoded path.Relate path.Frame path.Chain path.Search
  path.Left path.Tried path.IssuerEku path.TryAnchor path.Reached path.TryAnchors path.Position)
readonly Wasm32_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Wasm32_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

# rsa-verify's extraction declares the identifier types, and its functions and proofs apply to them.
extraction_extra() {
  share_types "$1" rsa_verify "$REPO/libs/rsa/crates/rsa-verify/lean/RsaVerify/Types.lean"
}

# The 32-bit ARM, i686 and x86_64 extractions: the crate as those targets compile it, over its
# dependencies' extractions for the same target, with the WebAssembly extraction's settings.
# Charon's toolchain has no rust-std for 32-bit ARM or i686, so cargo builds core and alloc from
# its rust-src. X509Verify/Proofs/<Target>.lean proves each function equal to the host's.
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=x509_verify.armv7
readonly Armv7_START_FROM=("${Wasm32_START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=x509_verify.i686
readonly I686_START_FROM=("${Wasm32_START_FROM[@]}")
readonly I686_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=x509_verify.x86
readonly X86_START_FROM=("${Wasm32_START_FROM[@]}")
readonly X86_CHARON_ARGS=("${Wasm32_CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${Wasm32_EXTERNAL_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${Wasm32_EXTERNAL_FUNS[@]}")
lean_check "$@"
