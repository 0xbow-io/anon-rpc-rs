/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- sha2-hmac's `Hmac` and its SHA-256 come from that crate's own extraction (`Sha2Hmac.Funs`),
  where `Sha2Hmac.HmacP.new_spec` and its siblings prove them. Its methods take an instance of
  the `HashFunction` trait, and this crate's extraction declares its own copy of that trait. The
  definitions under `ecc_ecdsa` below pass the same functions on to sha2-hmac's, and the
  extracted code finds them first because it lives in the `ecc_ecdsa` namespace.
- `HashFunction`'s constants are values in sha2-hmac's extraction and computations in this one,
  so they are wrapped in `ok`.
- This crate's extraction leaves out `Sealed`'s two provided methods, `keys_in_pairs` and
  `first_block_pair`. SHA-256 overrides neither, so `toSha2` gives them their default bodies.
- the wipes overwrite a value with its wiped state (`ct_wipe::Wipe`): a `Plain` type's default
  value, and every item of an array; nothing reads a wiped value afterwards. `wipe_frames`
  (`src/wipe.rs`) zeroes the stack below its caller's frame, which holds no value of the model's,
  so it returns unit.
-/
module
public import Aeneas
public import EccEcdsa.Types
public import Sha2Hmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace ecc_ecdsa

@[rust_const
  "sha2_hmac::hash::{sha2_hmac::hash::HashFunction<sha2_hmac::sha256::Sha256, [u8; 32], [u32; 8]>}::BLOCK_LEN"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN :
    Result Std.Usize :=
  ok _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN

@[rust_const
  "sha2_hmac::hash::{sha2_hmac::hash::HashFunction<sha2_hmac::sha256::Sha256, [u8; 32], [u32; 8]>}::OUTPUT_LEN"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN :
    Result Std.Usize :=
  ok _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN

@[rust_fun
  "sha2_hmac::sha256::{sha2_hmac::hash::sealed::Sealed<sha2_hmac::sha256::Sha256, [u32; 8]>}::counter_pairs_available"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available :
    Result Bool :=
  _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.counter_pairs_available

@[rust_fun
  "sha2_hmac::sha256::{sha2_hmac::hash::sealed::Sealed<sha2_hmac::sha256::Sha256, [u32; 8]>}::finish_tail"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail
    (inner : _root_.sha2_hmac.sha256.Sha256) (outer : Array Std.U32 8#usize) (out : Slice Std.U8) :
    Result (Bool × Slice Std.U8) :=
  _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.finish_tail inner outer out

@[rust_fun
  "sha2_hmac::sha256::{sha2_hmac::hash::sealed::Sealed<sha2_hmac::sha256::Sha256, [u32; 8]>}::hmac_chain"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.hmac_chain
    (inner : _root_.sha2_hmac.sha256.Sha256) (outer : Array Std.U32 8#usize) (u t : Slice Std.U8)
    (count : Std.U32) : Result (Bool × Slice Std.U8 × Slice Std.U8) :=
  _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.hmac_chain
    inner outer u t count

@[rust_fun
  "sha2_hmac::sha256::{sha2_hmac::hash::sealed::Sealed<sha2_hmac::sha256::Sha256, [u32; 8]>}::xor_counter_pairs"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
    (hasher : _root_.sha2_hmac.sha256.Sha256) (data : Slice Std.U8) : Result (Slice Std.U8) :=
  _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashSealedSealedArrayU328.xor_counter_pairs
    hasher data

section
variable {H D S : Type _}

/-- This crate's `Sealed` instance as sha2-hmac's: the same functions, and the provided methods'
default bodies. -/
def sha2_hmac.hash.sealed.Sealed.toSha2 (inst : sha2_hmac.hash.sealed.Sealed H S) :
    _root_.sha2_hmac.hash.sealed.Sealed H S :=
  { coremarkerCopyInst := inst.coremarkerCopyInst
    first_block := inst.first_block
    after_first_block := inst.after_first_block
    finish_second_block := inst.finish_second_block
    finish_tail := inst.finish_tail
    wipe_state := inst.wipe_state
    keys_in_pairs := ok false
    first_block_pair := fun a b => do
      let s ← inst.first_block a
      let s1 ← inst.first_block b
      ok (s, s1)
    counter_pairs_available := inst.counter_pairs_available
    hmac_chain := inst.hmac_chain
    xor_counter_pairs := inst.xor_counter_pairs }

/-- This crate's `HashFunction` instance as sha2-hmac's: the same functions. -/
def sha2_hmac.hash.HashFunction.toSha2 (inst : sha2_hmac.hash.HashFunction H D S) :
    _root_.sha2_hmac.hash.HashFunction H D S :=
  { BLOCK_LEN := inst.BLOCK_LEN
    OUTPUT_LEN := inst.OUTPUT_LEN
    corecloneCloneInst := inst.corecloneCloneInst
    sealedSealedInst := inst.sealedSealedInst.toSha2
    coremarkerCopyInst := inst.coremarkerCopyInst
    coreconvertAsRefSelf_DigestSliceU8Inst := inst.coreconvertAsRefSelf_DigestSliceU8Inst
    coreconvertAsMutSelf_DigestSliceU8Inst := inst.coreconvertAsMutSelf_DigestSliceU8Inst
    corefmtDebugInst := inst.corefmtDebugInst
    corecmpPartialEqInst := inst.corecmpPartialEqInst
    corecmpEqInst := inst.corecmpEqInst
    new := inst.new
    update := inst.update
    update_unwiped := inst.update_unwiped
    finalize := inst.finalize
    finalize_unwiped := inst.finalize_unwiped
    zero_digest := inst.zero_digest }

variable (inst : sha2_hmac.hash.HashFunction H D S)

@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::new_unwiped"]
def sha2_hmac.hmac.Hmac.new_unwiped (key : Slice Std.U8) :
    Result (_root_.sha2_hmac.hmac.Hmac H D S) :=
  _root_.sha2_hmac.hmac.Hmac.new_unwiped inst.toSha2 key

@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::update_unwiped"]
def sha2_hmac.hmac.Hmac.update_unwiped (mac : _root_.sha2_hmac.hmac.Hmac H D S)
    (data : Slice Std.U8) : Result (_root_.sha2_hmac.hmac.Hmac H D S) :=
  _root_.sha2_hmac.hmac.Hmac.update_unwiped inst.toSha2 mac data

@[rust_fun
  "sha2_hmac::hmac::{sha2_hmac::hmac::Hmac<@H, @Clause0_Digest, @Clause0_Clause1_State>}::finalize_unwiped"]
def sha2_hmac.hmac.Hmac.finalize_unwiped (mac : _root_.sha2_hmac.hmac.Hmac H D S) : Result D :=
  _root_.sha2_hmac.hmac.Hmac.finalize_unwiped inst.toSha2 mac

end

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_x : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

/-- `wipe_frames` writes only stack the model has no value in. -/
def wipe.wipe_frames : Result Unit := ok ()

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let items ← a.val.mapM WipeInst.wipe
  if h : items.length = N.val then ok (Array.make N items h) else fail .panic

end ecc_ecdsa
