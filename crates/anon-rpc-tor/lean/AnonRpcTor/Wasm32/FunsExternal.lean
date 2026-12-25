/-
The functions the Wasm32 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.
- Each library function is that crate's Wasm32 extraction's, bound here under the name the code
  uses; where the host's binding (`AnonRpcTor.FunsExternal` and `AnonRpcTor.External`) wraps a value
  in `ok` or passes sha2-hmac's instance through `toLib`, the definition below does the same with
  the Wasm32 extraction's.
- ecc-field's `dit::no_dit::Guard::set` does nothing on a target without DIT.
- Every other name, `core`'s, ct-choice's, ct-wipe's, ct-base64's and the crate's own hand-written
  ones, has no `#[cfg]` that Wasm32 meets differently, so it resolves, inside the namespace
  `anon_rpc_tor.wasm32`, to the host's definition.
-/
module
public import Aeneas
public import AnonRpcTor.Wasm32.Types
public import AnonRpcTor.FunsExternal
public import AesGcm.Wasm32.Funs
public import Ecc25519.Wasm32.Funs
public import Ed25519.Simd128.Funs
public import KeccakKmac.Wasm32.Funs
public import RsaVerify.Wasm32.Funs
public import Sha1.Wasm32.Funs
public import Sha2Hmac.Simd128.Funs
public import X25519.Wasm32.Funs
public import X509Verify.Wasm32.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace anon_rpc_tor.wasm32

@[reducible] def aes_gcm.block.Aes128Dec.decrypt := @_root_.aes_gcm.wasm32.block.Aes128Dec.decrypt
@[reducible] def aes_gcm.block.Aes128Dec.new := @_root_.aes_gcm.wasm32.block.Aes128Dec.new
@[reducible] def aes_gcm.block.Aes128Enc.encrypt := @_root_.aes_gcm.wasm32.block.Aes128Enc.encrypt
@[reducible] def aes_gcm.block.Aes128Enc.new := @_root_.aes_gcm.wasm32.block.Aes128Enc.new
@[reducible] def aes_gcm.ctr.Ctr.apply := @_root_.aes_gcm.wasm32.ctr.Ctr.apply
@[reducible] def aes_gcm.ctr.Ctr.restart := @_root_.aes_gcm.wasm32.ctr.Ctr.restart
@[reducible] def aes_gcm.ctr.Ctr11.new := @_root_.aes_gcm.wasm32.ctr.Ctr11.new
@[reducible] def aes_gcm.ctr.Ctr15.new := @_root_.aes_gcm.wasm32.ctr.Ctr15.new
@[reducible] def aes_gcm.polyval.Uhf.hash_one := @_root_.aes_gcm.wasm32.polyval.Uhf.hash_one
@[reducible] def aes_gcm.polyval.Uhf.hash_padded := @_root_.aes_gcm.wasm32.polyval.Uhf.hash_padded
@[reducible] def aes_gcm.polyval.Uhf.new := @_root_.aes_gcm.wasm32.polyval.Uhf.new
@[reducible] def ecc_25519.edwards.EdwardsPoint.compress := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.compress
@[reducible] def ecc_25519.edwards.EdwardsPoint.decompress := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.decompress
@[reducible] def ecc_25519.edwards.EdwardsPoint.mul := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.mul
@[reducible] def ecc_25519.field.FieldElement.invert := @_root_.ecc_25519.wasm32.field.FieldElement.invert
@[reducible] def ecc_25519.field.FieldElement.is_zero := @_root_.ecc_25519.wasm32.field.FieldElement.is_zero
@[reducible] def ecc_25519.field.radix25.FieldElement.ONE := (ok _root_.ecc_25519.wasm32.field.radix25.FieldElement.ONE : Result _)
@[reducible] def ecc_25519.field.radix25.FieldElement.add := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.add
@[reducible] def ecc_25519.field.radix25.FieldElement.from_bytes := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.from_bytes
@[reducible] def ecc_25519.field.radix25.FieldElement.mul := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.mul
@[reducible] def ecc_25519.field.radix25.FieldElement.sub := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.sub
@[reducible] def ecc_25519.field.radix25.FieldElement.to_bytes := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.to_bytes
@[reducible] def ecc_25519.scalar.from_bytes_reduced := @_root_.ecc_25519.wasm32.scalar.from_bytes_reduced
@[reducible] def ecc_25519.scalar.to_bytes := @_root_.ecc_25519.wasm32.scalar.to_bytes
@[reducible] def ed25519.verify_strict := @_root_.ed25519.wasm32.simd128.verify_strict
@[reducible] def keccak_kmac.fips202.SHA3_256_RATE := (ok _root_.keccak_kmac.wasm32.fips202.SHA3_256_RATE : Result _)
@[reducible] def keccak_kmac.fips202.Sha3_256.finalize := @_root_.keccak_kmac.wasm32.fips202.Sha3_256.finalize
@[reducible] def keccak_kmac.fips202.Sha3_256.new := @_root_.keccak_kmac.wasm32.fips202.Sha3_256.new
@[reducible] def keccak_kmac.fips202.Sha3_256.update := @_root_.keccak_kmac.wasm32.fips202.Sha3_256.update
@[reducible] def keccak_kmac.fips202.Shake256.finalize := @_root_.keccak_kmac.wasm32.fips202.Shake256.finalize
@[reducible] def keccak_kmac.fips202.Shake256.new := @_root_.keccak_kmac.wasm32.fips202.Shake256.new
@[reducible] def keccak_kmac.fips202.Shake256.update := @_root_.keccak_kmac.wasm32.fips202.Shake256.update
@[reducible] def keccak_kmac.permutation.keccak_f1600 := @_root_.keccak_kmac.wasm32.permutation.keccak_f1600
@[reducible] def keccak_kmac.sponge.Domain.SHA3 := (ok _root_.keccak_kmac.wasm32.sponge.Domain.SHA3 : Result _)
@[reducible] def keccak_kmac.sponge.Domain.byte := @_root_.keccak_kmac.wasm32.sponge.Domain.byte
@[reducible] def keccak_kmac.sponge.Squeezing.squeeze := @_root_.keccak_kmac.wasm32.sponge.Squeezing.squeeze
@[reducible] def rsa_verify.public_key.PublicKey.new := @_root_.rsa_verify.wasm32.public_key.PublicKey.new
@[reducible] def rsa_verify.verify.verify_pkcs1v15_unprefixed := @_root_.rsa_verify.wasm32.verify.verify_pkcs1v15_unprefixed
@[reducible] def sha1.Sha1.Insts.CoreCloneClone.clone := @_root_.sha1.wasm32.Sha1.Insts.CoreCloneClone.clone
@[reducible] def sha1.Sha1.finalize := @_root_.sha1.wasm32.Sha1.finalize
@[reducible] def sha1.Sha1.update := @_root_.sha1.wasm32.Sha1.update
@[reducible] def sha1.sha1 := @_root_.sha1.wasm32.sha1
@[reducible] def sha2_hmac.sha256.Sha256.Insts.CoreCloneClone.clone := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.CoreCloneClone.clone
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN := (ok _root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN : Result _)
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN := (ok _root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN : Result _)
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize_unwiped := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.finalize_unwiped
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.new := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.new
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update_unwiped := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.update_unwiped
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.zero_digest
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.after_first_block
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state
@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs := @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
@[reducible] def sha2_hmac.sha256.Sha256.finalize := @_root_.sha2_hmac.simd128.sha256.Sha256.finalize
@[reducible] def sha2_hmac.sha256.Sha256.new := @_root_.sha2_hmac.simd128.sha256.Sha256.new
@[reducible] def sha2_hmac.sha256.Sha256.update := @_root_.sha2_hmac.simd128.sha256.Sha256.update
@[reducible] def sha2_hmac.sha256.sha256 := @_root_.sha2_hmac.simd128.sha256.sha256
@[reducible] def x25519.is_contributory := @_root_.x25519.wasm32.is_contributory
@[reducible] def x25519.x25519 := @_root_.x25519.wasm32.x25519
@[reducible] def x25519.x25519_base := @_root_.x25519.wasm32.x25519_base
@[reducible] def x509_verify.der.BIT_STRING := @_root_.x509_verify.wasm32.der.BIT_STRING
@[reducible] def x509_verify.der.BitString.octets := @_root_.x509_verify.wasm32.der.BitString.octets
@[reducible] def x509_verify.der.INTEGER := @_root_.x509_verify.wasm32.der.INTEGER
@[reducible] def x509_verify.der.OID := @_root_.x509_verify.wasm32.der.OID
@[reducible] def x509_verify.der.SEQUENCE := (ok _root_.x509_verify.wasm32.der.SEQUENCE : Result _)
@[reducible] def x509_verify.der.decode_bit_string := @_root_.x509_verify.wasm32.der.decode_bit_string
@[reducible] def x509_verify.reader.Reader.any := @_root_.x509_verify.wasm32.reader.Reader.any
@[reducible] def x509_verify.reader.Reader.element := @_root_.x509_verify.wasm32.reader.Reader.element
@[reducible] def x509_verify.reader.Reader.finish := @_root_.x509_verify.wasm32.reader.Reader.finish
@[reducible] def x509_verify.reader.Reader.new := @_root_.x509_verify.wasm32.reader.Reader.new
@[reducible] def sha1.Sha1.new := @_root_.sha1.wasm32.Sha1.new

@[rust_fun "ecc_field::dit::no_dit::{ecc_field::dit::no_dit::Guard}::set"]
def ecc_field.dit.no_dit.Guard.set : Result ecc_field.dit.no_dit.Guard :=
  ok ()

/-- The host's `Sealed.toLib` (`AnonRpcTor.External.Auth`), with the trait's default
`keys_in_pairs` the Wasm32 build's. -/
def sha2_hmac.hash.sealed.Sealed.toLib {H : Type _} {S : Type _}
    (s : sha2_hmac.hash.sealed.Sealed H S) : _root_.sha2_hmac.hash.sealed.Sealed H S where
  coremarkerCopyInst := s.coremarkerCopyInst
  first_block := s.first_block
  after_first_block := s.after_first_block
  finish_second_block := s.finish_second_block
  wipe_state := s.wipe_state
  keys_in_pairs := _root_.sha2_hmac.simd128.hash.sealed.Sealed.keys_in_pairs.default H S
  first_block_pair := fun a b => do
    let t ← s.first_block a
    let t1 ← s.first_block b
    ok (t, t1)
  counter_pairs_available := s.counter_pairs_available
  finish_tail := s.finish_tail
  xor_counter_pairs := s.xor_counter_pairs

/-- The host's `HashFunction.toLib`, through this `Sealed.toLib`. -/
def sha2_hmac.hash.HashFunction.toLib {H : Type _} {D : Type _} {S : Type _}
    (i : sha2_hmac.hash.HashFunction H D S) : _root_.sha2_hmac.hash.HashFunction H D S where
  BLOCK_LEN := i.BLOCK_LEN
  OUTPUT_LEN := i.OUTPUT_LEN
  corecloneCloneInst := i.corecloneCloneInst
  sealedSealedInst := sha2_hmac.hash.sealed.Sealed.toLib i.sealedSealedInst
  coremarkerCopyInst := i.coremarkerCopyInst
  coreconvertAsRefSelf_DigestSliceU8Inst := i.coreconvertAsRefSelf_DigestSliceU8Inst
  coreconvertAsMutSelf_DigestSliceU8Inst := i.coreconvertAsMutSelf_DigestSliceU8Inst
  corefmtDebugInst := i.corefmtDebugInst
  corecmpPartialEqInst := i.corecmpPartialEqInst
  corecmpEqInst := i.corecmpEqInst
  new := i.new
  update := i.update
  finalize := i.finalize
  zero_digest := i.zero_digest
  update_unwiped := i.update_unwiped
  finalize_unwiped := i.finalize_unwiped

/-- sha2-hmac's own `finalize` as the Wasm32 build compiles it, on the library's record
of the instance. -/
@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::finalize"]
def sha2_hmac.hmac.Hmac.finalize
  {H : Type _} {Clause0_Digest : Type _} {Clause0_Clause1_State : Type _}
  (hashHashFunctionInst : sha2_hmac.hash.HashFunction H Clause0_Digest Clause0_Clause1_State)
  (mac : _root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) :
  Result Clause0_Digest :=
  _root_.sha2_hmac.simd128.hmac.Hmac.finalize
    (sha2_hmac.hash.HashFunction.toLib hashHashFunctionInst) mac

/-- sha2-hmac's own `new` as the Wasm32 build compiles it, on the library's record
of the instance. -/
@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::new"]
def sha2_hmac.hmac.Hmac.new
  {H : Type _} {Clause0_Digest : Type _} {Clause0_Clause1_State : Type _}
  (hashHashFunctionInst : sha2_hmac.hash.HashFunction H Clause0_Digest Clause0_Clause1_State)
  (key : Slice Std.U8) :
  Result (_root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) :=
  _root_.sha2_hmac.simd128.hmac.Hmac.new
    (sha2_hmac.hash.HashFunction.toLib hashHashFunctionInst) key

/-- sha2-hmac's own `update` as the Wasm32 build compiles it, on the library's record
of the instance. -/
@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::update"]
def sha2_hmac.hmac.Hmac.update
  {H : Type _} {Clause0_Digest : Type _} {Clause0_Clause1_State : Type _}
  (hashHashFunctionInst : sha2_hmac.hash.HashFunction H Clause0_Digest Clause0_Clause1_State)
  (mac : _root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) (data : Slice Std.U8) :
  Result (_root_.sha2_hmac.hmac.Hmac H Clause0_Digest Clause0_Clause1_State) :=
  _root_.sha2_hmac.simd128.hmac.Hmac.update
    (sha2_hmac.hash.HashFunction.toLib hashHashFunctionInst) mac data

end anon_rpc_tor.wasm32
