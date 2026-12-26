/-
The functions the wasm32 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- Each primitive is its crate's wasm32 extraction with `simd128`, as the browser worker builds it:
  sha2-hmac's `Simd128` and ed25519's `Simd128` extractions, and the other crates' `Wasm32` ones.
  Where the host's binding (`TlsClientFloor.FunsExternal`) evaluates a constant or names a method
  differently, the definition below does the same with the wasm32 extraction's.
- tls-client's `prf::prf` and the `PrfProvider` trait's default `prf` are tls-client's own wasm32
  extraction's.
- Every other name, `core`'s, ct-wipe's and tls-client's `ct_equal` and `TAG_LEN`, has no `#[cfg]`,
  so it resolves, inside the namespace `tls_client_floor.wasm32`, to the host's definition.
-/
module
public import TlsClientFloor.Wasm32.Types
public import TlsClientFloor.FunsExternal
public import TlsClient.Wasm32.Funs
public import AesGcm.Wasm32.Funs
public import Chacha20Poly1305.Wasm32.Funs
public import EccP256.Wasm32.Funs
public import EccP384.Wasm32.Funs
public import Ed25519.Simd128.Funs
public import MlDsaVerify.Wasm32.Funs
public import MlKemCrate.Wasm32.Funs
public import RsaVerify.Wasm32.Funs
public import Sha2Hmac.Simd128.Funs
public import X25519.Wasm32.Funs
public import X509Verify.Wasm32.Funs
@[expose] public section

open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace tls_client_floor.wasm32

@[reducible] def aes_gcm.gcm.Aes128Gcm.new :=
  @_root_.aes_gcm.wasm32.gcm.Aes128Gcm.new
@[reducible] def aes_gcm.gcm.Aes128Gcm.open_in_place_detached :=
  @_root_.aes_gcm.wasm32.gcm.Aes128Gcm.open_in_place_detached
@[reducible] def aes_gcm.gcm.Aes128Gcm.seal_in_place_detached :=
  @_root_.aes_gcm.wasm32.gcm.Aes128Gcm.seal_in_place_detached
@[reducible] def aes_gcm.gcm.Aes256Gcm.new :=
  @_root_.aes_gcm.wasm32.gcm.Aes256Gcm.new
@[reducible] def aes_gcm.gcm.Aes256Gcm.open_in_place_detached :=
  @_root_.aes_gcm.wasm32.gcm.Aes256Gcm.open_in_place_detached
@[reducible] def aes_gcm.gcm.Aes256Gcm.seal_in_place_detached :=
  @_root_.aes_gcm.wasm32.gcm.Aes256Gcm.seal_in_place_detached
@[reducible] def chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.new :=
  @_root_.chacha20_poly1305.wasm32.chacha20poly1305.ChaCha20Poly1305.new
@[reducible] def chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.open_in_place_detached :=
  @_root_.chacha20_poly1305.wasm32.chacha20poly1305.ChaCha20Poly1305.open_in_place_detached
@[reducible] def chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached :=
  @_root_.chacha20_poly1305.wasm32.chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached
@[reducible] def ecc_p256.ecdsa.Signature.from_der :=
  @_root_.ecc_p256.wasm32.ecdsa.Signature.from_der
@[reducible] def ecc_p256.keys.PublicKey.from_sec1 :=
  @_root_.ecc_p256.wasm32.keys.PublicKey.from_sec1
@[reducible] def ecc_p256.keys.PublicKey.point := @_root_.ecc_p256.wasm32.keys.PublicKey.impl.point
@[reducible] def ecc_p256.keys.SecretKey.diffie_hellman :=
  @_root_.ecc_p256.wasm32.keys.SecretKey.diffie_hellman
@[reducible] def ecc_p256.keys.SecretKey.from_bytes :=
  @_root_.ecc_p256.wasm32.keys.SecretKey.from_bytes
@[reducible] def ecc_p256.keys.SecretKey.public_key :=
  @_root_.ecc_p256.wasm32.keys.SecretKey.public_key
@[reducible] def ecc_p256.keys.SharedSecret.as_bytes :=
  @_root_.ecc_p256.wasm32.keys.SharedSecret.as_bytes
@[reducible] def ecc_p256.sec1.AffinePoint.to_uncompressed :=
  @_root_.ecc_p256.wasm32.sec1.AffinePoint.to_uncompressed
@[reducible] def ecc_p256.vartime.verify_prehash :=
  @_root_.ecc_p256.wasm32.vartime.verify_prehash
@[reducible] def ecc_p384.ecdh.PublicKey.from_sec1 :=
  @_root_.ecc_p384.wasm32.ecdh.PublicKey.from_sec1
@[reducible] def ecc_p384.ecdh.PublicKey.point := @_root_.ecc_p384.wasm32.ecdh.PublicKey.impl.point
@[reducible] def ecc_p384.ecdh.SecretKey.diffie_hellman :=
  @_root_.ecc_p384.wasm32.ecdh.SecretKey.diffie_hellman
@[reducible] def ecc_p384.ecdh.SecretKey.from_bytes :=
  @_root_.ecc_p384.wasm32.ecdh.SecretKey.from_bytes
@[reducible] def ecc_p384.ecdh.SecretKey.public_key :=
  @_root_.ecc_p384.wasm32.ecdh.SecretKey.public_key
@[reducible] def ecc_p384.ecdh.SharedSecret.as_bytes :=
  @_root_.ecc_p384.wasm32.ecdh.SharedSecret.as_bytes
@[reducible] def ecc_p384.ecdsa.Signature.from_der :=
  @_root_.ecc_p384.wasm32.ecdsa.Signature.from_der
@[reducible] def ecc_p384.sec1.AffinePoint.to_uncompressed :=
  @_root_.ecc_p384.wasm32.sec1.AffinePoint.to_uncompressed
@[reducible] def ecc_p384.vartime.verify_prehash :=
  @_root_.ecc_p384.wasm32.vartime.verify_prehash
@[reducible] def ed25519.verify :=
  @_root_.ed25519.wasm32.simd128.verify
@[reducible] def ml_dsa_verify.verify.VerifyingKey.decode :=
  @_root_.ml_dsa_verify.wasm32.verify.VerifyingKey.decode
@[reducible] def ml_dsa_verify.verify.VerifyingKey.verify :=
  @_root_.ml_dsa_verify.wasm32.verify.VerifyingKey.verify
@[reducible] def ml_kem.mlkem.SharedSecret.as_bytes :=
  @_root_.ml_kem.wasm32.mlkem.SharedSecret.as_bytes
@[reducible] def ml_kem.mlkem1024.DecapsulationKey.decapsulate :=
  @_root_.ml_kem.wasm32.mlkem1024.DecapsulationKey.decapsulate
@[reducible] def ml_kem.mlkem1024.DecapsulationKey.encapsulation_key :=
  @_root_.ml_kem.wasm32.mlkem1024.DecapsulationKey.encapsulation_key
@[reducible] def ml_kem.mlkem1024.DecapsulationKey.from_seed :=
  @_root_.ml_kem.wasm32.mlkem1024.DecapsulationKey.from_seed
@[reducible] def ml_kem.mlkem1024.EncapsulationKey.as_bytes :=
  @_root_.ml_kem.wasm32.mlkem1024.EncapsulationKey.as_bytes
@[reducible] def ml_kem.mlkem768.DecapsulationKey.decapsulate :=
  @_root_.ml_kem.wasm32.mlkem768.DecapsulationKey.decapsulate
@[reducible] def ml_kem.mlkem768.DecapsulationKey.encapsulation_key :=
  @_root_.ml_kem.wasm32.mlkem768.DecapsulationKey.encapsulation_key
@[reducible] def ml_kem.mlkem768.DecapsulationKey.from_seed :=
  @_root_.ml_kem.wasm32.mlkem768.DecapsulationKey.from_seed
@[reducible] def ml_kem.mlkem768.EncapsulationKey.as_bytes :=
  @_root_.ml_kem.wasm32.mlkem768.EncapsulationKey.as_bytes
@[reducible] def rsa_verify.public_key.PublicKey.new :=
  @_root_.rsa_verify.wasm32.public_key.PublicKey.new
@[reducible] def rsa_verify.tls.Pkcs1Scheme.verify :=
  @_root_.rsa_verify.wasm32.tls.Pkcs1Scheme.verify
@[reducible] def rsa_verify.tls.PssScheme.verify :=
  @_root_.rsa_verify.wasm32.tls.PssScheme.verify
@[reducible] def rsa_verify.tls.RSA_PKCS1_SHA256 : Result _root_.rsa_verify.tls.Pkcs1Scheme :=
  ok _root_.rsa_verify.wasm32.tls.RSA_PKCS1_SHA256
@[reducible] def rsa_verify.tls.RSA_PKCS1_SHA384 : Result _root_.rsa_verify.tls.Pkcs1Scheme :=
  ok _root_.rsa_verify.wasm32.tls.RSA_PKCS1_SHA384
@[reducible] def rsa_verify.tls.RSA_PKCS1_SHA512 : Result _root_.rsa_verify.tls.Pkcs1Scheme :=
  ok _root_.rsa_verify.wasm32.tls.RSA_PKCS1_SHA512
@[reducible] def rsa_verify.tls.RSA_PSS_RSAE_SHA256 : Result _root_.rsa_verify.tls.PssScheme :=
  ok _root_.rsa_verify.wasm32.tls.RSA_PSS_RSAE_SHA256
@[reducible] def rsa_verify.tls.RSA_PSS_RSAE_SHA384 : Result _root_.rsa_verify.tls.PssScheme :=
  ok _root_.rsa_verify.wasm32.tls.RSA_PSS_RSAE_SHA384
@[reducible] def rsa_verify.tls.RSA_PSS_RSAE_SHA512 : Result _root_.rsa_verify.tls.PssScheme :=
  ok _root_.rsa_verify.wasm32.tls.RSA_PSS_RSAE_SHA512
@[reducible] def sha2_hmac.hmac.Hmac.finalize :=
  @_root_.sha2_hmac.simd128.hmac.Hmac.finalize
@[reducible] def sha2_hmac.hmac.Hmac.new :=
  @_root_.sha2_hmac.simd128.hmac.Hmac.new
@[reducible] def sha2_hmac.hmac.Hmac.update :=
  @_root_.sha2_hmac.simd128.hmac.Hmac.update
@[reducible] def sha2_hmac.sha256.Sha256.Insts.CoreCloneClone.clone :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.CoreCloneClone.clone
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize_unwiped :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize_unwiped
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.new :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.new
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update_unwiped :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update_unwiped
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
@[reducible] def sha2_hmac.sha256.Sha256.finalize :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.finalize
@[reducible] def sha2_hmac.sha256.Sha256.new :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.new
@[reducible] def sha2_hmac.sha256.Sha256.update :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.update
@[reducible] def sha2_hmac.sha256.sha256 :=
  @_root_.sha2_hmac.simd128.sha256.sha256
@[reducible] def sha2_hmac.sha512.Sha384.Insts.CoreCloneClone.clone :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.CoreCloneClone.clone
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.BLOCK_LEN :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.BLOCK_LEN
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.OUTPUT_LEN :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.OUTPUT_LEN
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.finalize :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.finalize
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.finalize_unwiped :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.finalize_unwiped
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.new :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.new
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.update :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.update
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.update_unwiped :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.update_unwiped
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.zero_digest :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648.zero_digest
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.after_first_block
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.counter_pairs_available
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_second_block
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_tail :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.finish_tail
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.first_block
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.wipe_state :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.wipe_state
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648.xor_counter_pairs
@[reducible] def sha2_hmac.sha512.Sha384.finalize :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.finalize
@[reducible] def sha2_hmac.sha512.Sha384.new :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.new
@[reducible] def sha2_hmac.sha512.Sha384.update :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.update
@[reducible] def sha2_hmac.sha512.sha384 :=
  @_root_.sha2_hmac.simd128.sha512.sha384
@[reducible] def x25519.x25519 :=
  @_root_.x25519.wasm32.x25519
@[reducible] def x25519.x25519_base :=
  @_root_.x25519.wasm32.x25519_base
@[reducible] def x509_verify.der.SEQUENCE : Result _root_.x509_verify.der.Tag :=
  ok _root_.x509_verify.wasm32.der.SEQUENCE
@[reducible] def x509_verify.reader.Reader.finish :=
  @_root_.x509_verify.wasm32.reader.Reader.finish
@[reducible] def x509_verify.reader.Reader.new :=
  @_root_.x509_verify.wasm32.reader.Reader.new
@[reducible] def x509_verify.reader.Reader.only :=
  @_root_.x509_verify.wasm32.reader.Reader.only
@[reducible] def x509_verify.reader.integer :=
  @_root_.x509_verify.wasm32.reader.integer

/-! sha2-hmac's trait implementations, which `check.sh` drops from the extraction as for the host. -/

@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328 :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328
@[reducible] def sha2_hmac.sha256.Sha256.Insts.CoreCloneClone :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.CoreCloneClone
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328 :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648 :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashSealedSealedArrayU648
@[reducible] def sha2_hmac.sha512.Sha384.Insts.CoreCloneClone :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.CoreCloneClone
@[reducible] def sha2_hmac.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648 :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.Insts.Sha2_hmacHashHashFunctionArrayU848ArrayU648

@[trait_default, rust_fun "tls_client::prf::PrfProvider::prf"]
def tls_client.prf.PrfProvider.prf.default {Self Hash RecordKey Ecdh Kem : Type _}
    (inst : _root_.tls_client.prf.PrfProvider Self Hash RecordKey Ecdh Kem) :
    Self → _root_.tls_client.suite.HashAlg → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Slice Std.U8 →
      Result ((core.result.Result Unit _root_.tls_client.prf.PrfError) × (Slice Std.U8)) :=
  _root_.tls_client.wasm32.prf.PrfProvider.prf.default inst

@[rust_fun "tls_client::prf::prf"]
def tls_client.prf.prf {P Hash RecordKey Ecdh Kem : Type _}
    (inst : _root_.tls_client.provider.Provider P Hash RecordKey Ecdh Kem) :
    P → _root_.tls_client.suite.HashAlg → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Slice Std.U8 →
      Result ((core.result.Result Unit _root_.tls_client.prf.PrfError) × (Slice Std.U8)) :=
  _root_.tls_client.wasm32.prf.prf inst

end tls_client_floor.wasm32
