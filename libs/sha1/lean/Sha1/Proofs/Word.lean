import Sha1.Funs
import Sha1.Spec
import Sha2Hmac.Proofs.Model

/-!
# Words and bytes: the extraction's scalars as the specification's

The extraction's `Std.U8` and `Std.U32` and the specification's `UInt8` and `UInt32` all wrap a
`BitVec`, so `w8` and `w32` rewrap the bits. Each lemma here says that one Rust operation on the
wrapped bits is the specification's operation on the rewrapped ones. The byte-list model of
FIPS 180-4's preprocessing (`Sha2Hmac.Model`: big-endian words, blocks and section 5.1.1's
padding as bytes) comes from sha2-hmac's development, where `Sha2Hmac.SpecBytes` proves it equal
to the bit-string specification.
-/

open Aeneas Aeneas.Std Result

namespace Sha1

/-- A Rust `u32` as the specification's 32-bit word. -/
def w32 (x : Std.U32) : UInt32 := UInt32.ofBitVec x.bv

theorem w32_inj {x y : Std.U32} (h : w32 x = w32 y) : x = y := by
  cases x; cases y; simp_all [w32]

@[simp] theorem w32_wrapping_add (x y : Std.U32) :
    w32 (core.num.U32.wrapping_add x y) = w32 x + w32 y := rfl

@[simp] theorem w32_xor (x y : Std.U32) : w32 (x ^^^ y) = w32 x ^^^ w32 y := rfl
@[simp] theorem w32_and (x y : Std.U32) : w32 (x &&& y) = w32 x &&& w32 y := rfl
@[simp] theorem w32_or (x y : Std.U32) : w32 (x ||| y) = w32 x ||| w32 y := rfl
@[simp] theorem w32_not (x : Std.U32) : w32 (~~~x) = ~~~w32 x := rfl

theorem w32_rotate_left (x : Std.U32) (n : Std.U32) (h0 : 0 < n.val) (h : n.val < 32) :
    w32 (core.num.U32.rotate_left x n) = Spec.rotl32 (UInt32.ofNat n.val) (w32 x) := by
  apply UInt32.toBitVec_inj.mp
  have e1 : ((UInt32.ofNat n.val).toBitVec % 32).toNat = n.val := by
    simp [BitVec.toNat_umod]; omega
  have e2 : ((32 - UInt32.ofNat n.val).toBitVec % 32).toNat = 32 - n.val := by
    simp [BitVec.toNat_umod, BitVec.toNat_sub, UInt32.toBitVec_sub]; omega
  have e3 : UScalarTy.U32.numBits = 32 := rfl
  simp only [w32, core.num.U32.rotate_left, UScalar.rotate_left, Spec.rotl32,
    UInt32.toBitVec_ofBitVec, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_shiftLeft, BitVec.rotateLeft_def, BitVec.ushiftRight_eq',
    BitVec.shiftLeft_eq', e1, e2, e3, Nat.mod_eq_of_lt h]

/-- The specification's 32-bit word as a Rust `u32`. -/
def u32 (y : UInt32) : Std.U32 := ⟨y.toBitVec⟩

@[simp] theorem w32_u32 (y : UInt32) : w32 (u32 y) = y := rfl
@[simp] theorem u32_w32 (x : Std.U32) : u32 (w32 x) = x := rfl

/-- Equation 4.1's `Ch` as the Rust computes it, with an OR: the two sides of `∨` never share a
set bit. -/
theorem ch_or (x y z : UInt32) : (x &&& y) ||| (~~~x &&& z) = Spec.Ch x y z := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp only [Spec.Ch, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or,
    UInt32.toBitVec_not, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or,
    BitVec.getElem_not]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases z.toBitVec[i] <;> rfl

/-- Equation 4.1's `Maj` as the Rust computes it, with ORs: a bit is set in the majority exactly
when it is set in at least two of the three words. -/
theorem maj_or (x y z : UInt32) : (x &&& y) ||| (x &&& z) ||| (y &&& z) = Spec.Maj x y z := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  simp only [Spec.Maj, UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_or,
    BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases z.toBitVec[i] <;> rfl

/-- A Rust `u8` as the specification's byte. -/
def w8 (x : Std.U8) : UInt8 := UInt8.ofBitVec x.bv

@[simp] theorem w8_toNat (x : Std.U8) : (w8 x).toNat = x.val := by
  simp [w8, UInt8.toNat]

theorem w8_inj {x y : Std.U8} (h : w8 x = w8 y) : x = y := by
  cases x; cases y; simp_all [w8]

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
    Sha2Hmac.Model.beNat (l.map w8) = leNat (l.reverse.map U8.bv) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    simp only [Sha2Hmac.Model.beNat, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append] at ih ⊢
    rw [ih, leNat, w8_toNat, U8.bv_toNat]
    omega

theorem w32_from_be_bytes (a : Array Std.U8 4#usize) :
    w32 (core.num.U32.from_be_bytes a) = UInt32.ofNat (Sha2Hmac.Model.beNat (a.val.map w8)) := by
  apply UInt32.toNat_inj.mp
  have hlen : a.val.length = 4 := by simp
  have hlt := leNat_lt (a.val.reverse.map U8.bv)
  simp only [List.length_map, List.length_reverse, hlen] at hlt
  rw [UInt32.toNat_ofNat', beNat_eq_leNat, Nat.mod_eq_of_lt (by simpa using hlt)]
  simp only [w32, core.num.U32.from_be_bytes, UInt32.toNat, UInt32.toBitVec_ofBitVec,
    BitVec.fromBEBytes, List.map_reverse]
  rw [← fromLEBytes_toNat]
  rfl

theorem toLEBytes_toNat (w : Nat) (b : BitVec w) :
    b.toLEBytes.map BitVec.toNat =
      (List.range ((w + 7) / 8)).map fun i => b.toNat / 256 ^ i % 256 := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    unfold BitVec.toLEBytes
    by_cases hw : w > 0
    · simp only [hw, ↓reduceIte, List.map_cons]
      have hlt : w - 8 < w := by omega
      rw [ih (w - 8) hlt]
      have hr : (w + 7) / 8 = (w - 8 + 7) / 8 + 1 := by omega
      rw [hr, List.range_succ_eq_map, List.map_cons, List.map_map]
      have hb := b.isLt
      congr 1
      · simp [BitVec.toNat_setWidth]
      · apply List.map_congr_left
        intro i _
        simp only [Function.comp, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow]
        have hd : b.toNat / 2 ^ 8 < 2 ^ (w - 8) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 8), ← Nat.pow_add]
          calc b.toNat < 2 ^ w := hb
            _ ≤ 2 ^ (w - 8 + 8) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.mod_eq_of_lt hd, Nat.div_div_eq_div_mul, Nat.pow_succ]
        congr 2
        rw [Nat.mul_comm]; exact (Nat.pow_succ 256 i).symm
    · have : w = 0 := by omega
      subst this
      simp

/-- `to_be_bytes` splits the bit vector with `BitVec.toBEBytes`; the model writes the bytes of
`x mod 256^w` with `beBytes`. The two agree byte for byte. -/
theorem be_bytes_w8 {ty : UScalarTy} (x : UScalar ty) (k : Nat) (hk : ty.numBits = 8 * k) :
    (x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)).map w8 = Sha2Hmac.Model.beBytes k x.val := by
  have hle := toLEBytes_toNat _ x.bv
  have hn : (ty.numBits + 7) / 8 = k := by omega
  rw [hn] at hle
  have hlen : x.bv.toLEBytes.length = k := by rw [BitVec.toLEBytes_length]; omega
  apply List.ext_getElem
  · simp [BitVec.toBEBytes, hlen, Sha2Hmac.Model.beBytes]
  · intro i h1 h2
    have hi : i < k := by simpa [BitVec.toBEBytes, hlen] using h1
    apply UInt8.toNat_inj.mp
    have hj := congrArg (fun l => l[k - 1 - i]?) hle
    simp only [List.getElem?_map, List.getElem?_range (by omega : k - 1 - i < k),
      Option.map_some] at hj
    rw [List.getElem?_eq_getElem (by omega)] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    have hv : x.bv.toNat = x.val := rfl
    rw [hv] at hj
    simp [BitVec.toBEBytes, Sha2Hmac.Model.beBytes, w8, List.getElem_reverse, hlen]
    exact hj

end Sha1
