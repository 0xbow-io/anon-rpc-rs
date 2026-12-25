#!/usr/bin/env bash
# tls-client-floor's Lean development: the Charon and Aeneas extraction of the first-party
# provider, the proofs that each primitive it gives tls-client meets that client's laws, and the
# client's end-to-end theorem for the provider, through the workspace's check
# (lean/harness/check.sh names the pinned stack).
set -euo pipefail
source "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)/lean/harness/check.sh"
source "$LEAN_HARNESS/shared-types.sh"

readonly LIB=TlsClientFloor
CRATE=$(dirname "$LEAN_PACKAGE")
readonly START_FROM=('{impl tls_client::provider::Provider for tls_client_floor::Floor<_>}'
  '{impl tls_client::prf::PrfProvider for tls_client_floor::Floor<_>}')
# The provider calls the primitives and tls-client through their own extractions. The included
# items are tls-client's and ml-dsa-verify's enums, which the provider matches on, and
# `PrfError`, which its `PrfProvider` returns.
readonly CHARON_ARGS=(--opaque sha2_hmac --opaque aead_ciphers --opaque aes_gcm
  --opaque chacha20_poly1305 --opaque ecc_p256 --opaque ecc_p384 --opaque x25519 --opaque ed25519
  --opaque rsa_verify --opaque ml_dsa_verify --opaque ml_kem --opaque ct_wipe
  --opaque tls_client --include tls_client::suite::HashAlg --include tls_client::suite::Aead
  --include tls_client::group::Ecdh --include tls_client::group::MlKem
  --include tls_client::provider::ProviderError --include tls_client::prf::PrfError
  --include ml_dsa_verify::params::ParameterSet)
# TlsClientFloor/TypesExternal.lean and FunsExternal.lean take each from its library's extraction,
# or define it as the Rust documents it.
readonly EXTERNAL_TYPES=(aead_ciphers.error.Error aes_gcm.gcm.Aes128Gcm aes_gcm.gcm.Aes256Gcm
  chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305 ecc_p256.Error ecc_p256.ecdsa.Signature
  ecc_p256.keys.PublicKey ecc_p256.keys.SecretKey ecc_p256.keys.SharedSecret
  ecc_p256.sec1.AffinePoint ecc_p384.Error ecc_p384.ecdh.PublicKey ecc_p384.ecdh.SecretKey
  ecc_p384.ecdh.SharedSecret ecc_p384.ecdsa.Signature ecc_p384.sec1.AffinePoint ed25519.Error
  ml_dsa_verify.error.KeyError ml_dsa_verify.error.Refusal ml_dsa_verify.verify.VerifyingKey
  ml_kem.mlkem.SharedSecret ml_kem.mlkem1024.DecapsulationKey ml_kem.mlkem1024.EncapsulationKey
  ml_kem.mlkem768.DecapsulationKey ml_kem.mlkem768.EncapsulationKey rsa_verify.public_key.KeyError
  rsa_verify.public_key.PublicKey rsa_verify.tls.Pkcs1Scheme rsa_verify.tls.PssScheme
  rsa_verify.verify.Refusal rsa_verify.x509.AlgorithmError rsa_verify.x509.UseError
  sha2_hmac.hmac.Hmac sha2_hmac.sha256.Sha256 sha2_hmac.sha512.Sha384 x509_verify.reader.Reader)
# The harness reads the names that share a line with their `axiom`. Aeneas wraps longer ones, which
# FunsExternal.lean must define all the same: Funs.lean doesn't compile without them.
readonly EXTERNAL_FUNS=(Array.Insts.Ct_wipeWipeWipe.wipe aes_gcm.gcm.Aes128Gcm.new
  aes_gcm.gcm.Aes128Gcm.open_in_place_detached aes_gcm.gcm.Aes128Gcm.seal_in_place_detached
  aes_gcm.gcm.Aes256Gcm.new aes_gcm.gcm.Aes256Gcm.open_in_place_detached
  aes_gcm.gcm.Aes256Gcm.seal_in_place_detached
  chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.new
  chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.open_in_place_detached
  chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached
  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
  core.option.Option.Insts.CoreOpsTry_traitTry.branch core.result.Result.ok
  ct_wipe.wipe.Wipe.Blanket.wipe ecc_p256.ecdsa.Signature.from_der
  ecc_p256.keys.PublicKey.from_sec1 ecc_p256.keys.PublicKey.point
  ecc_p256.keys.SecretKey.diffie_hellman ecc_p256.keys.SecretKey.from_bytes
  ecc_p256.keys.SecretKey.public_key ecc_p256.keys.SharedSecret.as_bytes
  ecc_p256.sec1.AffinePoint.to_uncompressed ecc_p256.vartime.verify_prehash
  ecc_p384.ecdh.PublicKey.from_sec1 ecc_p384.ecdh.PublicKey.point
  ecc_p384.ecdh.SecretKey.diffie_hellman
  ecc_p384.ecdh.SecretKey.from_bytes ecc_p384.ecdh.SecretKey.public_key
  ecc_p384.ecdh.SharedSecret.as_bytes ecc_p384.ecdsa.Signature.from_der
  ecc_p384.sec1.AffinePoint.to_uncompressed ecc_p384.vartime.verify_prehash ed25519.verify
  ml_dsa_verify.verify.VerifyingKey.decode ml_dsa_verify.verify.VerifyingKey.verify
  ml_kem.mlkem.SharedSecret.as_bytes ml_kem.mlkem1024.DecapsulationKey.decapsulate
  ml_kem.mlkem1024.DecapsulationKey.encapsulation_key ml_kem.mlkem1024.DecapsulationKey.from_seed
  ml_kem.mlkem1024.EncapsulationKey.as_bytes ml_kem.mlkem768.DecapsulationKey.decapsulate
  ml_kem.mlkem768.DecapsulationKey.encapsulation_key ml_kem.mlkem768.DecapsulationKey.from_seed
  ml_kem.mlkem768.EncapsulationKey.as_bytes rsa_verify.public_key.PublicKey.new
  rsa_verify.tls.Pkcs1Scheme.verify rsa_verify.tls.PssScheme.verify rsa_verify.tls.RSA_PKCS1_SHA256
  rsa_verify.tls.RSA_PKCS1_SHA384 rsa_verify.tls.RSA_PKCS1_SHA512
  rsa_verify.tls.RSA_PSS_RSAE_SHA256 rsa_verify.tls.RSA_PSS_RSAE_SHA384
  rsa_verify.tls.RSA_PSS_RSAE_SHA512 sha2_hmac.hmac.Hmac.finalize sha2_hmac.hmac.Hmac.new
  sha2_hmac.hmac.Hmac.update sha2_hmac.sha256.Sha256.Insts.CoreCloneClone.clone
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize_unwiped
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.new
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update_unwiped
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state
  sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
  sha2_hmac.sha256.Sha256.finalize sha2_hmac.sha256.Sha256.new sha2_hmac.sha256.Sha256.update
  sha2_hmac.sha256.sha256 sha2_hmac.sha512.Sha384.Insts.CoreCloneClone.clone
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.BLOCK_LEN
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.OUTPUT_LEN
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.finalize
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.finalize_unwiped
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.new
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.update
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.update_unwiped
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.zero_digest
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_tail
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.wipe_state
  sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs
  sha2_hmac.sha512.Sha384.finalize sha2_hmac.sha512.Sha384.new sha2_hmac.sha512.Sha384.update
  sha2_hmac.sha512.sha384 tls_client.prf.PrfProvider.prf.default tls_client.prf.prf
  tls_client.schedule.ct_equal tls_client.suite.TAG_LEN x25519.x25519
  x25519.x25519_base x509_verify.der.SEQUENCE x509_verify.reader.Reader.finish
  x509_verify.reader.Reader.new x509_verify.reader.Reader.only x509_verify.reader.integer)
readonly RELATIVE_SOURCES=true

# The wasm32 extraction, with `simd128` as the browser worker builds it. The crate has no `#[cfg]`,
# so the code is the host's; each primitive and tls-client are their own wasm32 extractions
# (TlsClientFloor/Wasm32/TypesExternal.lean and FunsExternal.lean).
readonly EXTRACTIONS=(Wasm32 X86 Armv7 I686)
readonly Wasm32_TARGET=wasm32-unknown-unknown
readonly Wasm32_RUSTC_ARGS=(-Ctarget-feature=+simd128)
readonly Wasm32_NAMESPACE=tls_client_floor.wasm32
readonly Wasm32_START_FROM=("${START_FROM[@]}")
readonly Wasm32_CHARON_ARGS=("${CHARON_ARGS[@]}")
# Every type but the record key, which holds the AEADs' wasm32 keys, is the host's.
readonly Wasm32_HOST_TYPES=(ct_wipe.wipe.Wipe ct_wipe.wipe.Plain ml_dsa_verify.params.ParameterSet
  sha2_hmac.hash.sealed.Sealed sha2_hmac.hash.HashFunction tls_client.group.Ecdh
  tls_client.group.MlKem tls_client.prf.PrfError tls_client.suite.HashAlg
  x509_verify.signature.Scheme x509_verify.signature.Verifier tls_client.suite.Aead
  tls_client.provider.ProviderError tls_client.provider.KemSecret tls_client.provider.EcdhSecret
  tls_client.provider.RecordKey tls_client.provider.TranscriptHash tls_client.provider.Provider
  tls_client.prf.PrfProvider x509_verify.der.DerError x509_verify.der.Class x509_verify.der.Tag
  x509_verify.error.Error x509_verify.reader.Element hash.Hash kex.EcdhKey Entropy kex.Scalar
  kex.EcdhSecretEcdhKey.agree.closure_4 kex.EcdhSecretEcdhKey.agree.closure_3
  kex.EcdhSecretEcdhKey.agree.closure_2 kex.EcdhSecretEcdhKey.agree.closure_1
  kex.EcdhSecretEcdhKey.agree.closure kex.KemKey kex.KemKey.generate.closure
  kex.KemSecretKemKey.decapsulate.closure_1 kex.KemSecretKemKey.decapsulate.closure Floor
  verify.Digest record.RecordKeyKey.open.closure_1 record.RecordKeyKey.open.closure
  record.RecordKeyKey.seal.closure record.array.closure)
readonly Wasm32_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Wasm32_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

# The x86_64 extraction. As on wasm32, the code is the host's, and each primitive and tls-client are
# their own x86_64 extractions (TlsClientFloor/X86/TypesExternal.lean and FunsExternal.lean).
readonly X86_TARGET=x86_64-apple-darwin
readonly X86_NAMESPACE=tls_client_floor.x86
readonly X86_START_FROM=("${START_FROM[@]}")
readonly X86_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly X86_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly X86_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly X86_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

# Android's 32-bit ARM and i686 extractions, the same over each crate's extraction for the target
# (TlsClientFloor/<Target>/TypesExternal.lean and FunsExternal.lean). Charon's toolchain has no
# rust-std for either, so cargo builds core and alloc from its rust-src.
readonly Armv7_TARGET=armv7-linux-androideabi
readonly Armv7_BUILD_STD=core,alloc
readonly Armv7_NAMESPACE=tls_client_floor.armv7
readonly Armv7_START_FROM=("${START_FROM[@]}")
readonly Armv7_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly Armv7_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly Armv7_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly Armv7_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")
readonly I686_TARGET=i686-linux-android
readonly I686_BUILD_STD=core,alloc
readonly I686_NAMESPACE=tls_client_floor.i686
readonly I686_START_FROM=("${START_FROM[@]}")
readonly I686_CHARON_ARGS=("${CHARON_ARGS[@]}")
readonly I686_HOST_TYPES=("${Wasm32_HOST_TYPES[@]}")
readonly I686_EXTERNAL_TYPES=("${EXTERNAL_TYPES[@]}")
readonly I686_EXTERNAL_FUNS=("${EXTERNAL_FUNS[@]}")

# These crates' extractions declare their types, so their functions and proofs apply to the
# provider's values.
extraction_extra() {
  share_types "$1" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Types.lean" \
    keys_in_pairs first_block_pair
  share_instances "$1" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Funs.lean"
  share_instances "$1/Wasm32" sha2_hmac \
    "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Simd128/Funs.lean"
  share_instances "$1/X86" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/X86/Funs.lean"
  share_instances "$1/Armv7" sha2_hmac \
    "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Armv7/Funs.lean"
  share_instances "$1/I686" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/I686/Funs.lean"
  # No function reads the record key's discriminant, whose instance the wasm32 extraction's
  # `record.Key` already names in the root namespace, so the other targets' drop it.
  drop_discriminant "$1/X86" record.Key
  drop_discriminant "$1/Armv7" record.Key
  drop_discriminant "$1/I686" record.Key
  share_types "$1" tls_client "$REPO/libs/tls/crates/tls-client/lean/TlsClient/Types.lean"
  share_types "$1" x509_verify "$REPO/libs/x509/crates/x509-verify/lean/X509Verify/Types.lean"
  share_types "$1" ml_dsa_verify "$REPO/libs/ml-dsa/crates/ml-dsa-verify/lean/MlDsaVerify/Types.lean"
}

lean_check "$@"
