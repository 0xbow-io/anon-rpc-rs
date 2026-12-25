/-
The functions the wasm32 with `simd128` extraction leaves external, written by hand. `check.sh`
fails when the extraction needs any other.
- sha2-hmac's are that crate's own extraction for the target (`Sha2Hmac.Simd128.Funs`), passed on as
  `EccEcdsa.FunsExternal` passes on the host's. Its `Proofs/Simd128.lean` proves the HMAC laws of
  its SHA-256 there (`lawful_sha256`).
- Every other name, the wipes and the conversions of the trait instances to sha2-hmac's among them,
  has no `#[cfg]`, so it resolves, inside the namespace `ecc_ecdsa.wasm32`, to the host's
  definition.
-/
module
public import Aeneas
public import EccEcdsa.Wasm32.Types
public import EccEcdsa.FunsExternal
public import Sha2Hmac.Simd128.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace ecc_ecdsa.wasm32

@[rust_const
  "sha2_hmac::hash::{sha2_hmac::hash::HashFunction<sha2_hmac::sha256::Sha256, [u8; 32], [u32; 8]>}::BLOCK_LEN"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN :
    Result Std.Usize :=
  ok _root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN

@[rust_const
  "sha2_hmac::hash::{sha2_hmac::hash::HashFunction<sha2_hmac::sha256::Sha256, [u8; 32], [u32; 8]>}::OUTPUT_LEN"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN :
    Result Std.Usize :=
  ok _root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN

@[rust_fun
  "sha2_hmac::sha256::{sha2_hmac::hash::sealed::Sealed<sha2_hmac::sha256::Sha256, [u32; 8]>}::counter_pairs_available"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available :
    Result Bool :=
  _root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available

@[rust_fun
  "sha2_hmac::sha256::{sha2_hmac::hash::sealed::Sealed<sha2_hmac::sha256::Sha256, [u32; 8]>}::finish_tail"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
    (inner : _root_.sha2_hmac.sha256.Sha256) (outer : Array Std.U32 8#usize) (out : Slice Std.U8) :
    Result (Bool × Slice Std.U8) :=
  _root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail inner outer out

@[rust_fun
  "sha2_hmac::sha256::{sha2_hmac::hash::sealed::Sealed<sha2_hmac::sha256::Sha256, [u32; 8]>}::xor_counter_pairs"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
    (hasher : _root_.sha2_hmac.sha256.Sha256) (data : Slice Std.U8) : Result (Slice Std.U8) :=
  _root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
    hasher data

section
variable {H D S : Type _} (inst : sha2_hmac.hash.HashFunction H D S)

@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::new_unwiped"]
def sha2_hmac.hmac.Hmac.new_unwiped (key : Slice Std.U8) :
    Result (_root_.sha2_hmac.hmac.Hmac H D S) :=
  _root_.sha2_hmac.simd128.hmac.Hmac.new_unwiped inst.toSha2 key

@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::update_unwiped"]
def sha2_hmac.hmac.Hmac.update_unwiped (mac : _root_.sha2_hmac.hmac.Hmac H D S)
    (data : Slice Std.U8) : Result (_root_.sha2_hmac.hmac.Hmac H D S) :=
  _root_.sha2_hmac.simd128.hmac.Hmac.update_unwiped inst.toSha2 mac data

@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::finalize_unwiped"]
def sha2_hmac.hmac.Hmac.finalize_unwiped (mac : _root_.sha2_hmac.hmac.Hmac H D S) : Result D :=
  _root_.sha2_hmac.simd128.hmac.Hmac.finalize_unwiped inst.toSha2 mac

end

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

@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_second_block

@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.first_block

@[reducible] def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.wipe_state

@[reducible] def sha2_hmac.sha256.Sha256.Insts.CoreCloneClone.clone :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.Insts.CoreCloneClone.clone

end ecc_ecdsa.wasm32
