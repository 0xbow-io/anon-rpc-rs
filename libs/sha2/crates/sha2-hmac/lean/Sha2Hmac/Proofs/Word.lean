import Sha2Hmac.Funs
import Sha2Hmac.Proofs.Model

/-!
# Words: the extraction's scalars as the specification's

The extraction's `Std.U32` and `Std.U64` and the specification's `UInt32` and `UInt64` all wrap a
`BitVec`, so `w32` and `w64` rewrap the bits. Each lemma here says that one Rust operation on the
wrapped bits is the specification's operation on the rewrapped ones.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec

namespace Sha2Hmac

/-- `wipe_frames` after a compression leaves its result: it writes only stack the model has no
value in. -/
theorem bind_wipe_frames {α : Type} (x : Result α) :
    ((do let a ← x; sha2_hmac.wipe.wipe_frames; ok a) : Result α) = x := by
  simp only [sha2_hmac.wipe.wipe_frames, bind_ok, Std.bind_pure]

/-- As `bind_wipe_frames`, for a paired compression whose states the caller destructures. -/
theorem bind_wipe_frames_pair {α β : Type} (x : Result (α × β)) :
    ((do let (a, b) ← x; sha2_hmac.wipe.wipe_frames; ok (a, b)) : Result (α × β)) = x := by
  conv_rhs => rw [← Std.bind_pure x]
  congr 1
  funext p
  cases p
  simp only [Std.uncurry_apply_pair, sha2_hmac.wipe.wipe_frames, bind_ok]

/-- A Rust `u32` as the specification's 32-bit word. -/
def w32 (x : Std.U32) : UInt32 := UInt32.ofBitVec x.bv

/-- A Rust `u64` as the specification's 64-bit word. -/
def w64 (x : Std.U64) : UInt64 := UInt64.ofBitVec x.bv

theorem w32_inj {x y : Std.U32} (h : w32 x = w32 y) : x = y := by
  cases x; cases y; simp_all [w32]

theorem w64_inj {x y : Std.U64} (h : w64 x = w64 y) : x = y := by
  cases x; cases y; simp_all [w64]

@[simp] theorem w32_wrapping_add (x y : Std.U32) :
    w32 (core.num.U32.wrapping_add x y) = w32 x + w32 y := rfl

@[simp] theorem w64_wrapping_add (x y : Std.U64) :
    w64 (core.num.U64.wrapping_add x y) = w64 x + w64 y := rfl

@[simp] theorem w32_xor (x y : Std.U32) : w32 (x ^^^ y) = w32 x ^^^ w32 y := rfl
@[simp] theorem w64_xor (x y : Std.U64) : w64 (x ^^^ y) = w64 x ^^^ w64 y := rfl
@[simp] theorem w32_and (x y : Std.U32) : w32 (x &&& y) = w32 x &&& w32 y := rfl
@[simp] theorem w64_and (x y : Std.U64) : w64 (x &&& y) = w64 x &&& w64 y := rfl
@[simp] theorem w32_not (x : Std.U32) : w32 (~~~x) = ~~~w32 x := rfl
@[simp] theorem w64_not (x : Std.U64) : w64 (~~~x) = ~~~w64 x := rfl

theorem w32_rotate_right (x : Std.U32) (n : Std.U32) (h0 : 0 < n.val) (h : n.val < 32) :
    w32 (core.num.U32.rotate_right x n) = rotr32 (UInt32.ofNat n.val) (w32 x) := by
  apply UInt32.toBitVec_inj.mp
  have e1 : ((UInt32.ofNat n.val).toBitVec % 32).toNat = n.val := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((32 - UInt32.ofNat n.val).toBitVec % 32).toNat = 32 - n.val := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub, UInt32.toBitVec_sub]; omega
  have e3 : UScalarTy.U32.numBits = 32 := rfl
  simp only [w32, core.num.U32.rotate_right, UScalar.rotate_right, rotr32,
    UInt32.toBitVec_ofBitVec, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_shiftLeft, BitVec.rotateRight_def, BitVec.ushiftRight_eq',
    BitVec.shiftLeft_eq', e1, e2, e3, Nat.mod_eq_of_lt h]

theorem w64_rotate_right (x : Std.U64) (n : Std.U32) (h0 : 0 < n.val) (h : n.val < 64) :
    w64 (core.num.U64.rotate_right x n) = rotr64 (UInt64.ofNat n.val) (w64 x) := by
  apply UInt64.toBitVec_inj.mp
  have e1 : ((UInt64.ofNat n.val).toBitVec % 64).toNat = n.val := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((64 - UInt64.ofNat n.val).toBitVec % 64).toNat = 64 - n.val := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub, UInt64.toBitVec_sub]; omega
  have e3 : UScalarTy.U64.numBits = 64 := rfl
  simp only [w64, core.num.U64.rotate_right, UScalar.rotate_right, rotr64,
    UInt64.toBitVec_ofBitVec, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_shiftLeft, BitVec.rotateRight_def, BitVec.ushiftRight_eq',
    BitVec.shiftLeft_eq', e1, e2, e3, Nat.mod_eq_of_lt h]

/-- The specification's 32-bit word as a Rust `u32`. -/
def u32 (y : UInt32) : Std.U32 := ⟨y.toBitVec⟩

/-- The specification's 64-bit word as a Rust `u64`. -/
def u64 (y : UInt64) : Std.U64 := ⟨y.toBitVec⟩

@[simp] theorem w32_u32 (y : UInt32) : w32 (u32 y) = y := rfl
@[simp] theorem w64_u64 (y : UInt64) : w64 (u64 y) = y := rfl
@[simp] theorem u32_w32 (x : Std.U32) : u32 (w32 x) = x := rfl
@[simp] theorem u64_w64 (x : Std.U64) : u64 (w64 x) = x := rfl

theorem shr_u32 (x : Std.U32) (s : Std.I32) (n : Nat) (hs : s.val = n) (h : n < 32) :
    x >>> s = ok (u32 (shr32 (UInt32.ofNat n) (w32 x))) := by
  have e1 : ((UInt32.ofNat n).toBitVec % 32).toNat = n := by
    simp [BitVec.toNat_umod]; omega
  have hn : s.toNat = n := by simp [hs]
  have h1 : s.toNat < UScalarTy.U32.numBits := by rw [hn]; exact h
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight,
    hs, Int.natCast_nonneg, ite_true, h1]
  simp only [u32, w32, shr32, UInt32.toBitVec_shiftRight,
    BitVec.ushiftRight_eq', e1, hn]
  rfl

theorem shr_u64 (x : Std.U64) (s : Std.I32) (n : Nat) (hs : s.val = n) (h : n < 64) :
    x >>> s = ok (u64 (shr64 (UInt64.ofNat n) (w64 x))) := by
  have e1 : ((UInt64.ofNat n).toBitVec % 64).toNat = n := by
    simp [BitVec.toNat_umod]; omega
  have hn : s.toNat = n := by simp [hs]
  have h1 : s.toNat < UScalarTy.U64.numBits := by rw [hn]; exact h
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight,
    hs, Int.natCast_nonneg, ite_true, h1]
  simp only [u64, w64, shr64, UInt64.toBitVec_shiftRight,
    BitVec.ushiftRight_eq', e1, hn]
  rfl

/-- Section 4.1.2's `Maj` as the Rust computes it, from `a ⊕ b` and the previous round's
`b ⊕ c`. -/
theorem maj32 (a b c : UInt32) :
    ((a ^^^ b) &&& (b ^^^ c)) ^^^ b = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getElem_xor, BitVec.getElem_and]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

theorem maj64 (a b c : UInt64) :
    ((a ^^^ b) &&& (b ^^^ c)) ^^^ b = (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c) := by
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, BitVec.getElem_xor, BitVec.getElem_and]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> rfl

/-- A Rust `u8` as the specification's byte. -/
def w8 (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv

@[simp] theorem w8_toNat (x : Std.U8) : (w8 x).toNat = x.val := by
  simp [w8, UInt8.toNat]

/-- The integer a little-endian byte list represents. -/
def leNat : List Byte → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leNat l

theorem leNat_lt (l : List Byte) : leNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leNat]
  | cons b l ih =>
    have hb := b.isLt
    simp only [leNat, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    have : leNat l + 1 ≤ 2 ^ (8 * l.length) := ih
    have : 256 * (leNat l + 1) ≤ 2 ^ (8 * l.length) * 256 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 256 this
    omega

theorem fromLEBytes_toNat (l : List Byte) : (BitVec.fromLEBytes l).toNat = leNat l := by
  induction l with
  | nil => simp [BitVec.fromLEBytes, leNat]
  | cons b l ih =>
    have hb := b.isLt
    have hl := leNat_lt l
    have hp : 2 ^ (8 * l.length) * 256 = 2 ^ (8 * (b :: l).length) := by
      simp [Nat.mul_add, Nat.pow_add]
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, ih]
    have h1 : b.toNat % 2 ^ (8 * (b :: l).length) = b.toNat := by
      apply Nat.mod_eq_of_lt; rw [← hp]
      have : 1 ≤ 2 ^ (8 * l.length) := Nat.one_le_two_pow
      have : (2 : Nat) ^ 8 = 256 := rfl
      omega
    have h2 : leNat l % 2 ^ (8 * (b :: l).length) = leNat l := by
      apply Nat.mod_eq_of_lt; rw [← hp]; omega
    have h3 : (leNat l <<< 8) % 2 ^ (8 * (b :: l).length) = leNat l <<< 8 := by
      apply Nat.mod_eq_of_lt; rw [← hp, Nat.shiftLeft_eq]
      have : (2 : Nat) ^ 8 = 256 := rfl
      rw [this]; omega
    rw [h1, h2, h3, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb),
      Nat.shiftLeft_eq, leNat]
    simp only [Nat.reducePow]
    rw [Nat.add_comm, Nat.mul_comm]

theorem beNat_eq_leNat (l : List Std.U8) :
    Model.beNat (l.map w8) = leNat (l.reverse.map U8.bv) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    simp only [Model.beNat, List.map_append, List.foldl_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append] at ih ⊢
    rw [ih, leNat, w8_toNat, U8.bv_toNat]
    omega

theorem w32_from_be_bytes (a : Array Std.U8 4#usize) :
    w32 (core.num.U32.from_be_bytes a) = UInt32.ofNat (Model.beNat (a.val.map w8)) := by
  apply UInt32.toNat_inj.mp
  have hlen : a.val.length = 4 := by simp
  have hlt := leNat_lt (a.val.reverse.map U8.bv)
  simp only [List.length_map, List.length_reverse, hlen] at hlt
  rw [UInt32.toNat_ofNat', beNat_eq_leNat, Nat.mod_eq_of_lt (by simpa using hlt)]
  simp only [w32, core.num.U32.from_be_bytes, UInt32.toNat, UInt32.toBitVec_ofBitVec,
    BitVec.fromBEBytes, List.map_reverse]
  rw [← fromLEBytes_toNat]
  rfl

theorem w64_from_be_bytes (a : Array Std.U8 8#usize) :
    w64 (core.num.U64.from_be_bytes a) = UInt64.ofNat (Model.beNat (a.val.map w8)) := by
  apply UInt64.toNat_inj.mp
  have hlen : a.val.length = 8 := by simp
  have hlt := leNat_lt (a.val.reverse.map U8.bv)
  simp only [List.length_map, List.length_reverse, hlen] at hlt
  rw [UInt64.toNat_ofNat', beNat_eq_leNat, Nat.mod_eq_of_lt (by simpa using hlt)]
  simp only [w64, core.num.U64.from_be_bytes, UInt64.toNat, UInt64.toBitVec_ofBitVec,
    BitVec.fromBEBytes, List.map_reverse]
  rw [← fromLEBytes_toNat]
  rfl

@[simp, scalar_tac_simps] theorem usize_cast_u64 (x : Std.Usize) :
    (UScalar.cast .U64 x).val = x.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this ⊢ <;>
    omega

end Sha2Hmac
