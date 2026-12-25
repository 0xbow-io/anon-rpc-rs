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

# These crates' extractions declare their types, so their functions and proofs apply to the
# provider's values.
extraction_extra() {
  share_types "$1" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Types.lean" \
    keys_in_pairs first_block_pair
  share_instances "$1" sha2_hmac "$REPO/libs/sha2/crates/sha2-hmac/lean/Sha2Hmac/Funs.lean"
  share_types "$1" tls_client "$REPO/libs/tls/crates/tls-client/lean/TlsClient/Types.lean"
  share_types "$1" x509_verify "$REPO/libs/x509/crates/x509-verify/lean/X509Verify/Types.lean"
  share_types "$1" ml_dsa_verify "$REPO/libs/ml-dsa/crates/ml-dsa-verify/lean/MlDsaVerify/Types.lean"
}

lean_check "$@"
