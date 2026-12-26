import Chacha20Poly1305.Funs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Poly1305 in two 64-bit limbs

`Limbs64::block` (`src/poly1305/limbs64.rs`) multiplies the accumulator `h0 + h1 · 2^64 + h2 ·
2^128` by the clamped `r` modulo `p = 2^130 - 5`, partly reduced. Its `assert!(h[2] <= H2_MAX)`
holds on every call: `new` starts `h2` at zero, and from any `h2 ≤ 4` a block returns
`h2 = (d2 & 3) + carry ≤ 4` (`block_spec`). Every 128-bit and 64-bit operation stays in range on
the way, so the block returns normally, and the result is congruent to section 2.5.1's
`(acc + n) · r` modulo `p`.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305

namespace Chacha20Poly1305.Limbs64

/-- RFC 8439 section 2.5.1's prime, `2^130 - 5`. -/
def P : Nat := 2 ^ 130 - 5

/-! ## The arithmetic of one block -/

/-- The block's multiplication and partial reduction on numbers: from the sum `h0 + h1 · 2^64 +
h2 · 2^128` and `r0 + r1 · 2^64` with `r1 = 4 k` and `s1 = 5 k`, the limbs `block` writes. -/
structure Mul where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  r0 : Nat
  k : Nat

namespace Mul

def r1 (m : Mul) : Nat := 4 * m.k
def s1 (m : Mul) : Nat := 5 * m.k
def d0 (m : Mul) : Nat := m.h0 * m.r0 + m.h1 * m.s1
def d1 (m : Mul) : Nat := m.h0 * m.r1 + m.h1 * m.r0 + m.h2 * m.s1 + m.d0 / 2 ^ 64
def d2 (m : Mul) : Nat := m.h2 * m.r0 + m.d1 / 2 ^ 64 % 2 ^ 64
def fold (m : Mul) : Nat := 4 * (m.d2 / 4) + m.d2 / 4
def sum2 (m : Mul) : Nat := m.d0 % 2 ^ 64 + m.fold
def sum3 (m : Mul) : Nat := m.d1 % 2 ^ 64 + m.sum2 / 2 ^ 64
def out0 (m : Mul) : Nat := m.sum2 % 2 ^ 64
def out1 (m : Mul) : Nat := m.sum3 % 2 ^ 64
def out2 (m : Mul) : Nat := m.d2 % 4 + m.sum3 / 2 ^ 64 % 2 ^ 64

/-- The bounds `block` keeps: limbs below `2^64`, `h2` below 8, `r0` and `r1` below `2^60`. -/
structure Bounded (m : Mul) : Prop where
  h0 : m.h0 < 2 ^ 64
  h1 : m.h1 < 2 ^ 64
  h2 : m.h2 < 8
  r0 : m.r0 < 2 ^ 60
  k : m.k < 2 ^ 58

theorem d0_lt (m : Mul) (b : m.Bounded) : m.d0 < 2 ^ 126 := by
  have e1 : m.h0 * m.r0 < 2 ^ 124 := by
    calc m.h0 * m.r0 < 2 ^ 64 * 2 ^ 60 := Nat.mul_lt_mul'' b.h0 b.r0
      _ = 2 ^ 124 := by norm_num
  have e2 : m.h1 * m.s1 ≤ 2 ^ 64 * (5 * 2 ^ 58) := by
    unfold s1; exact Nat.mul_le_mul (Nat.le_of_lt b.h1) (by have := b.k; omega)
  unfold d0; norm_num at e2 ⊢; omega

theorem d1_lt (m : Mul) (b : m.Bounded) : m.d1 < 2 ^ 126 := by
  have e1 : m.h0 * m.r1 ≤ 2 ^ 64 * (4 * 2 ^ 58) := by
    unfold r1; exact Nat.mul_le_mul (Nat.le_of_lt b.h0) (by have := b.k; omega)
  have e2 : m.h1 * m.r0 ≤ 2 ^ 64 * 2 ^ 60 :=
    Nat.mul_le_mul (Nat.le_of_lt b.h1) (Nat.le_of_lt b.r0)
  have e3 : m.h2 * m.s1 ≤ 8 * (5 * 2 ^ 58) := by
    unfold s1; exact Nat.mul_le_mul (Nat.le_of_lt b.h2) (by have := b.k; omega)
  have e4 := m.d0_lt b
  have e5 : m.d0 / 2 ^ 64 < 2 ^ 62 := by
    apply Nat.div_lt_of_lt_mul; norm_num at e4 ⊢; omega
  unfold d1; norm_num at e1 e2 e3 e5 ⊢; omega

theorem d2_lt (m : Mul) (b : m.Bounded) : m.d2 < 2 ^ 63 + 2 ^ 62 := by
  have e1 : m.h2 * m.r0 ≤ 7 * 2 ^ 60 :=
    Nat.mul_le_mul (by have := b.h2; omega) (Nat.le_of_lt b.r0)
  have e4 := m.d1_lt b
  have e5 : m.d1 / 2 ^ 64 < 2 ^ 62 := by
    apply Nat.div_lt_of_lt_mul; norm_num at e4 ⊢; omega
  have e6 : m.d1 / 2 ^ 64 % 2 ^ 64 ≤ m.d1 / 2 ^ 64 := Nat.mod_le _ _
  unfold d2; norm_num at e1 e5 e6 ⊢; omega

/-- The limbs `block` writes hold `D`, the product with its parts at and above `2^130` folded
back times 5. -/
theorem out_eq (m : Mul) (b : m.Bounded) :
    m.out0 + 2 ^ 64 * m.out1 + 2 ^ 128 * m.out2 =
      m.d0 % 2 ^ 64 + 2 ^ 64 * (m.d1 % 2 ^ 64) + 2 ^ 128 * (m.d2 % 4) + 5 * (m.d2 / 4) := by
  have hd2 := m.d2_lt b
  have hd0 := Nat.mod_lt m.d0 (show 2 ^ 64 > 0 by norm_num)
  have hd1 := Nat.mod_lt m.d1 (show 2 ^ 64 > 0 by norm_num)
  have a2 := Nat.div_add_mod m.sum2 (2 ^ 64)
  have a3 := Nat.div_add_mod m.sum3 (2 ^ 64)
  have hs2 : m.sum2 / 2 ^ 64 < 4 := by
    apply Nat.div_lt_of_lt_mul; unfold sum2 fold; norm_num at hd0 hd2 ⊢; omega
  have hs3 : m.sum3 / 2 ^ 64 < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul; unfold sum3; norm_num at hd1 hs2 ⊢; omega
  unfold out0 out1 out2
  rw [Nat.mod_eq_of_lt hs3]
  unfold sum3 at a3 ⊢
  unfold sum2 at a2 ⊢
  unfold fold at a2 ⊢
  omega

/-- `h2` after a block: the two low bits of `d2` and a carry. -/
theorem out2_le (m : Mul) (b : m.Bounded) : m.out2 ≤ 4 := by
  have hd2 := m.d2_lt b
  have hd0 := Nat.mod_lt m.d0 (show 2 ^ 64 > 0 by norm_num)
  have hd1 := Nat.mod_lt m.d1 (show 2 ^ 64 > 0 by norm_num)
  have hs2 : m.sum2 / 2 ^ 64 < 4 := by
    apply Nat.div_lt_of_lt_mul; unfold sum2 fold; norm_num at hd0 hd2 ⊢; omega
  have hs3 : m.sum3 / 2 ^ 64 ≤ 1 := by
    apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul; unfold sum3; norm_num at hd1 hs2 ⊢
    omega
  unfold out2
  have : m.d2 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have : m.sum3 / 2 ^ 64 % 2 ^ 64 ≤ m.sum3 / 2 ^ 64 := Nat.mod_le _ _
  omega

/-- The product `(h0 + h1 · 2^64 + h2 · 2^128) · (r0 + r1 · 2^64)` is `D` plus multiples of
`p`: `2^130 ≡ 5`, so the part at `2^128 · r1 = 2^130 · k` folds to `5 k = s1`, and `d2`'s part
past bit 130 to 5 times it. -/
theorem product_eq (m : Mul) (b : m.Bounded) :
    (m.h0 + 2 ^ 64 * m.h1 + 2 ^ 128 * m.h2) * (m.r0 + 2 ^ 64 * m.r1) =
      m.d0 % 2 ^ 64 + 2 ^ 64 * (m.d1 % 2 ^ 64) + 2 ^ 128 * (m.d2 % 4) + 5 * (m.d2 / 4) +
        P * (m.d2 / 4 + m.k * (m.h1 + 2 ^ 64 * m.h2)) := by
  have hd1 := m.d1_lt b
  have q1 : m.d1 / 2 ^ 64 < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul; norm_num at hd1 ⊢; omega
  have a0 := Nat.div_add_mod m.d0 (2 ^ 64)
  have a1 := Nat.div_add_mod m.d1 (2 ^ 64)
  have a2 := Nat.div_add_mod m.d2 4
  have e2 : m.d2 = m.h2 * m.r0 + m.d1 / 2 ^ 64 := by
    unfold d2; rw [Nat.mod_eq_of_lt q1]
  have e1 : m.d1 = m.h0 * m.r1 + m.h1 * m.r0 + m.h2 * m.s1 + m.d0 / 2 ^ 64 := rfl
  have e0 : m.d0 = m.h0 * m.r0 + m.h1 * m.s1 := rfl
  unfold r1 s1 at *
  unfold P
  zify at *
  linear_combination -(2 ^ 128 : Int) * e2 - (2 ^ 64 : Int) * e1 - e0 - a0 - (2 ^ 64 : Int) * a1
    - (2 ^ 128 : Int) * a2

end Mul


/-! ## Octets as numbers -/

/-- A little-endian octet string as a number. -/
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

/-- The octets of a Rust slice as a number, least significant first. -/
abbrev leNum (l : List Std.U8) : Nat := leNat (l.map U8.bv)

@[step] theorem lift_from_u64_bool (b : Bool) :
    lift (core.convert.num.FromU64Bool.from b) ⦃ y => y.val = if b then 1 else 0 ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromU64Bool.from, WP.spec_ok]

theorem u64_from_le_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leNum a.val := by
  rw [← UScalar.bv_toNat]
  simp only [core.num.U64.from_le_bytes, BitVec.toNat_cast]
  exact fromLEBytes_toNat _

@[step] theorem lift_from_u128_u64 (x : Std.U64) :
    lift (core.convert.num.FromU128U64.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromU128U64.from_val_eq]

/-! ## The extracted helpers -/

@[step] theorem low64_spec (x : Std.U128) :
    poly1305.limbs64.low64 x ⦃ r => r.val = x.val % 2 ^ 64 ⦄ := by
  unfold poly1305.limbs64.low64
  simp [WP.spec_ok, UScalar.cast_val_eq]

@[step] theorem wide_spec (a b : Std.U64) :
    poly1305.limbs64.wide a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold poly1305.limbs64.wide
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have : a.val * b.val < 2 ^ 128 := by
    calc a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by norm_num
  step*

@[step] theorem le64_spec (bytes : Slice Std.U8) (at_ : Std.Usize)
    (h : at_.val + 8 ≤ bytes.length) :
    poly1305.limbs64.le64 bytes at_ ⦃ w => w.val = leNum (bytes.val.slice at_.val (at_.val + 8)) ⦄ := by
  unfold poly1305.limbs64.le64
  step*
  have hl : s2.val.length = 8 := by rw [s2_post, s1_post]; simp [List.slice]; scalar_tac
  rw [to_slice_mut_back_post, u64_from_le_bytes_val, Array.from_slice_val _ _ hl, s2_post, s1_post,
    i_post]


/-! ## One block -/

/-- The accumulator `h0 + h1 · 2^64 + h2 · 2^128`. -/
def hval (h : Array Std.U64 3#usize) : Nat :=
  h.val[0]!.val + 2 ^ 64 * h.val[1]!.val + 2 ^ 128 * h.val[2]!.val

/-- The clamped `r0 + r1 · 2^64`. -/
def rval (st : poly1305.limbs64.Limbs64) : Nat := st.r.val[0]!.val + 2 ^ 64 * st.r.val[1]!.val

/-- What `new` sets up and every `block` keeps: `r` clamped (each half below `2^60`, `r1` a
multiple of 4), `s1 = r1 + r1 / 4`, and `h2` at most `H2_MAX = 4`. -/
structure Inv (st : poly1305.limbs64.Limbs64) : Prop where
  r0 : st.r.val[0]!.val < 2 ^ 60
  r1 : st.r.val[1]!.val < 2 ^ 60
  r1_mod : st.r.val[1]!.val % 4 = 0
  s1 : st.s1.val = st.r.val[1]!.val + st.r.val[1]!.val / 4
  h2 : st.h.val[2]!.val ≤ 4

theorem not_val (x : Std.U64) : (~~~x).val = 2 ^ 64 - 1 - x.val := by
  simp only [UScalar.val, UScalar.bv_not, BitVec.toNat_not]
  rfl

theorem and_not3 (d : Nat) (h : d < 2 ^ 64) : d &&& (2 ^ 64 - 4) = 4 * (d / 4) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e4 : (4 : Nat) = 2 ^ 2 := by norm_num
  have e3 : (2 : Nat) ^ 64 - 4 = 2 ^ 64 - (3 + 1) := by norm_num
  rw [Nat.testBit_and, e3, Nat.testBit_two_pow_sub_succ (by norm_num), e4, Nat.testBit_two_pow_mul,
    Nat.testBit_div_two_pow]
  rcases (by omega : i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i < 64) ∨ 64 ≤ i) with hi | hi | hi | hi
  · subst hi; simp [show Nat.testBit 3 0 = true by decide]
  · subst hi; simp [show Nat.testBit 3 1 = true by decide]
  · have : i - 2 + 2 = i := by omega
    rw [this]
    have h3 : Nat.testBit 3 i = false := by
      apply Nat.testBit_lt_two_pow
      calc 3 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi.1
    simp [h3, hi.1, hi.2]
  · have hd : d.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
    have : i - 2 + 2 = i := by omega
    rw [this, hd]
    simp

theorem u64_lt (x : Std.U64) : x.val < 2 ^ 64 := x.hBounds

theorem leNat_append (a b : List Byte) : leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b := by
  induction a with
  | nil => simp [leNat]
  | cons x a ih => simp only [List.cons_append, leNat, ih, List.length_cons, Nat.pow_succ]; ring

theorem slice_split (l : List Std.U8) (a : Nat) (h : a + 16 ≤ l.length) :
    l.slice a (a + 16) = l.slice a (a + 8) ++ (l.slice a (a + 16)).slice 8 16 ∧
      (l.slice a (a + 16)).slice 0 8 = l.slice a (a + 8) := by
  simp only [List.slice]
  constructor
  · rw [show a + 16 - a = 8 + 8 by omega, show a + 8 - a = 8 by omega, List.take_add,
      show 16 - 8 = 8 by omega]
    have hl : (List.take 8 (List.drop a l)).length = 8 := by simp; omega
    have hl' : (List.take 8 (List.drop 8 (List.drop a l))).length = 8 := by simp; omega
    rw [List.drop_left' hl]
    simp [List.drop_drop, List.take_take]
  · simp [show a + 16 - a = 16 by omega, show a + 8 - a = 8 by omega, List.take_take]

set_option maxRecDepth 8192 in
/-- `block(data, at, full)` from a state that meets `Inv`: it returns normally, keeps `r`, `s1`
and `s`, meets `Inv` again (so its `h2` assertion holds on the next call), and its accumulator is
`(h + n + full · 2^128) · r` modulo `p`, `n` the 16 octets from `at`. -/
theorem block_spec (st : poly1305.limbs64.Limbs64) (inv : Inv st) (data : Slice Std.U8)
    (at_ : Std.Usize) (full : Bool) (hat : at_.val + 16 ≤ data.length) :
    poly1305.limbs64.Limbs64.block st data at_ full ⦃ st' =>
      Inv st' ∧ st'.r = st.r ∧ st'.s1 = st.s1 ∧ st'.s = st.s ∧
      hval st'.h % P =
        (hval st.h + leNum (data.val.slice at_.val (at_.val + 16)) + (if full then 2 ^ 128 else 0))
          * rval st % P ⦄ := by
  unfold poly1305.limbs64.Limbs64.block
  have hH : poly1305.limbs64.H2_MAX = 4#u64 := by simp [poly1305.limbs64.H2_MAX]
  have hB : poly1305.BLOCK_BYTES = 16#usize := by simp [poly1305.BLOCK_BYTES]
  simp only [hH, hB]
  have hrl : st.r.val.length = 2 := by simp
  have hhl : st.h.val.length = 3 := by simp
  step as ⟨i, hi⟩
  have hiv : i.val = st.h.val[2]!.val := by rw [hi]; simp [getElem!_pos, hhl]
  step
  · have := inv.h2; scalar_tac
  step as ⟨i1, hi1⟩
  step as ⟨blk, hblk, hblk1⟩
  have hblkl : blk.length = 16 := by scalar_tac
  step as ⟨r0, hr0⟩
  step as ⟨r1, hr1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨sum, hsum⟩
  step as ⟨h0, hh0⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11, _⟩
  step as ⟨sum1, hsum1⟩
  step as ⟨h1, hh1⟩
  step as ⟨i12, hi12, _⟩
  step as ⟨i13, hi13⟩
  have hi13le : i13.val ≤ 1 := by
    have : sum1.val < 2 * 2 ^ 64 := by scalar_tac
    have : i12.val ≤ 1 := by
      rw [hi12]; simp only [Nat.shiftRight_eq_div_pow]; omega
    scalar_tac
  have := inv.h2
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  have hi15le : i15.val ≤ 1 := by rw [hi15]; cases full <;> simp
  step as ⟨h2, hh2⟩
  -- The multiplication, on the numbers `Mul` names.
  have hr0v : r0.val = st.r.val[0]!.val := by rw [hr0]; simp [getElem!_pos, hrl]
  have hr1v : r1.val = st.r.val[1]!.val := by rw [hr1]; simp [getElem!_pos, hrl]
  have hr1k : r1.val = 4 * (r1.val / 4) := by have := inv.r1_mod; rw [← hr1v] at this; omega
  have hs1k : st.s1.val = 5 * (r1.val / 4) := by rw [inv.s1, ← hr1v]; omega
  obtain ⟨m, hm⟩ : ∃ m : Mul, m = ⟨h0.val, h1.val, h2.val, r0.val, r1.val / 4⟩ := ⟨_, rfl⟩
  have mh0 : m.h0 = h0.val := by rw [hm]
  have mh1 : m.h1 = h1.val := by rw [hm]
  have mh2 : m.h2 = h2.val := by rw [hm]
  have mr0 : m.r0 = r0.val := by rw [hm]
  have mk : m.k = r1.val / 4 := by rw [hm]
  have bh0 : h0.val < 2 ^ 64 := by rw [hh0]; exact Nat.mod_lt _ (by norm_num)
  have bh1 : h1.val < 2 ^ 64 := by rw [hh1]; exact Nat.mod_lt _ (by norm_num)
  have bh2 : h2.val < 8 := by omega
  have br0 : r0.val < 2 ^ 60 := by rw [hr0v]; exact inv.r0
  have br1 : r1.val < 2 ^ 60 := by rw [hr1v]; exact inv.r1
  have mb : m.Bounded := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mh0, mh1, mh2, mr0, mk] <;> omega
  have hd0 := m.d0_lt mb
  have hd1 := m.d1_lt mb
  have hd2 := m.d2_lt mb
  have md0 : m.d0 = h0.val * r0.val + h1.val * st.s1.val := by
    simp only [Mul.d0, Mul.s1, mh0, mh1, mr0, mk, hs1k]
  have md1 : m.d1 = h0.val * r1.val + h1.val * r0.val + h2.val * st.s1.val + m.d0 / 2 ^ 64 := by
    simp only [Mul.d1, Mul.r1, Mul.s1, mh0, mh1, mh2, mr0, mk, hs1k]; rw [← hr1k]
  have md2 : m.d2 = h2.val * r0.val + m.d1 / 2 ^ 64 % 2 ^ 64 := by
    simp only [Mul.d2, mh2, mr0]
  step as ⟨i16, hi16⟩
  step as ⟨i17, hi17⟩
  have e0 : i16.val + i17.val = m.d0 := by rw [hi16, hi17, md0]
  step as ⟨d0, hd0'⟩
  step as ⟨i18, hi18⟩
  step as ⟨i19, hi19⟩
  have b18 : i18.val ≤ 2 ^ 64 * 2 ^ 60 := by
    rw [hi18]; exact Nat.mul_le_mul (Nat.le_of_lt bh0) (Nat.le_of_lt br1)
  have b19 : i19.val ≤ 2 ^ 64 * 2 ^ 60 := by
    rw [hi19]; exact Nat.mul_le_mul (Nat.le_of_lt bh1) (Nat.le_of_lt br0)
  step as ⟨i20, hi20⟩
  step as ⟨i21, hi21⟩
  have b21 : i21.val ≤ 8 * (5 * 2 ^ 58) := by
    rw [hi21, hs1k]; exact Nat.mul_le_mul (Nat.le_of_lt bh2) (by omega)
  step as ⟨i22, hi22⟩
  step as ⟨i23, hi23, _⟩
  have e1 : i22.val + i23.val = m.d1 := by
    rw [hi22, hi20, hi18, hi19, hi21, hi23, hd0', e0, Nat.shiftRight_eq_div_pow, md1]
  step as ⟨d1, hd1'⟩
  have b24 : h2.val * r0.val < 2 ^ 63 := by
    calc h2.val * r0.val < 8 * 2 ^ 60 := Nat.mul_lt_mul'' bh2 br0
      _ = 2 ^ 63 := by norm_num
  step as ⟨i24, hi24⟩
  step as ⟨i25, hi25, _⟩
  step as ⟨i26, hi26⟩
  have e2 : i24.val + i26.val = m.d2 := by
    rw [hi24, hi26, hi25, hd1', e1, Nat.shiftRight_eq_div_pow, md2]
  step as ⟨d2, hd2'⟩
  step as ⟨i27, hi27⟩
  step as ⟨i28, hi28⟩
  step as ⟨i29, hi29, _⟩
  have ed2 : d2.val = m.d2 := by rw [hd2', e2]
  have e30 : i28.val + i29.val = m.fold := by
    rw [hi28, UScalar.val_and, hi27, hi29, Nat.shiftRight_eq_div_pow, not_val, ed2]
    have : m.d2 < 2 ^ 64 := by omega
    rw [show (2 : Nat) ^ 64 - 1 - (3#u64).val = 2 ^ 64 - 4 by simp, and_not3 _ this]
    simp [Mul.fold]
  have hfold : m.fold < 2 ^ 64 := by unfold Mul.fold; omega
  step as ⟨i30, hi30⟩
  step as ⟨fold, hfold'⟩
  step as ⟨i31, hi31⟩
  step as ⟨i32, hi32⟩
  have ed0 : d0.val = m.d0 := by rw [hd0', e0]
  have ed1 : d1.val = m.d1 := by rw [hd1', e1]
  have hs2 : m.sum2 < 2 ^ 66 := by
    unfold Mul.sum2; have := Nat.mod_lt m.d0 (show 2 ^ 64 > 0 by norm_num); omega
  have e32 : i32.val + fold.val = m.sum2 := by rw [hi32, hi31, hfold', hi30, e30, ed0]; rfl
  step as ⟨sum2, hsum2⟩
  step as ⟨h01, hh01⟩
  step as ⟨i33, hi33⟩
  step as ⟨i34, hi34⟩
  step as ⟨i35, hi35, _⟩
  have hs3 : m.sum3 < 2 ^ 65 := by
    unfold Mul.sum3; have := Nat.mod_lt m.d1 (show 2 ^ 64 > 0 by norm_num)
    have : m.sum2 / 2 ^ 64 < 4 := by apply Nat.div_lt_of_lt_mul; omega
    omega
  have e35 : i34.val + i35.val = m.sum3 := by
    rw [hi34, hi33, hi35, hsum2, e32, ed1, Nat.shiftRight_eq_div_pow]; rfl
  step as ⟨sum3, hsum3⟩
  step as ⟨h11, hh11⟩
  step as ⟨i36, hi36⟩
  step as ⟨i37, hi37, _⟩
  step as ⟨i38, hi38⟩
  have o2 := m.out2_le mb
  have e39 : i36.val + i38.val = m.out2 := by
    rw [hi36, UScalar.val_and, ed2, hi38, hi37, hsum3, e35, Nat.shiftRight_eq_div_pow]
    simp only [Mul.out2]
    rw [show (3#u64).val = 2 ^ 2 - 1 by simp, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨i39, hi39⟩
  -- The result.
  have eo0 : h01.val = m.out0 := by rw [hh01, hsum2, e32]; rfl
  have eo1 : h11.val = m.out1 := by rw [hh11, hsum3, e35]; rfl
  have eo2 : i39.val = m.out2 := by rw [hi39, e39]
  have hnew : ∀ (h : ([h01, h11, i39] : List Std.U64).length = (3#usize).val),
      hval (Array.make 3#usize [h01, h11, i39] h) = m.out0 + 2 ^ 64 * m.out1 + 2 ^ 128 * m.out2 := by
    intro h; simp [hval, Array.make, eo0, eo1, eo2]
  refine ⟨⟨inv.r0, inv.r1, inv.r1_mod, inv.s1, ?_⟩, ?_⟩
  · simp [Array.make, eo2, o2]
  -- The message block as two little-endian halves.
  have hsplit := slice_split data.val at_.val hat
  have hblkv : blk.val = data.val.slice at_.val (at_.val + 16) := by rw [hblk, hi1]
  have hlo : i4.val = leNum (data.val.slice at_.val (at_.val + 8)) := by
    rw [hi4, hblkv, ← hsplit.2]
  have hhi : i8.val = leNum ((data.val.slice at_.val (at_.val + 16)).slice 8 16) := by
    rw [hi8, hblkv]
  have hdl : at_.val + 16 ≤ data.val.length := hat
  have hlen8 : ((data.val.slice at_.val (at_.val + 8)).map U8.bv).length = 8 := by
    simp [List.slice]; omega
  have hmsg : leNum (data.val.slice at_.val (at_.val + 16)) = i4.val + 2 ^ 64 * i8.val := by
    rw [hlo, hhi]
    conv_lhs => rw [hsplit.1]
    simp only [leNum, List.map_append]
    rw [leNat_append, hlen8]; norm_num
  have hH0 : i2.val = st.h.val[0]!.val := by rw [hi2, getElem!_pos st.h.val 0 (by omega)]
  have hH1 : i6.val = st.h.val[1]!.val := by rw [hi6, getElem!_pos st.h.val 1 (by omega)]
  -- The sum the multiplication reads.
  have hc1 : (i6.val + i8.val + (i2.val + i4.val) / 2 ^ 64) / 2 ^ 64 < 2 ^ 64 := by
    have : i2.val < 2 ^ 64 := u64_lt i2
    have : i4.val < 2 ^ 64 := u64_lt i4
    have : i6.val < 2 ^ 64 := u64_lt i6
    have : i8.val < 2 ^ 64 := u64_lt i8
    omega
  have eh0 : m.h0 = (i2.val + i4.val) % 2 ^ 64 := by rw [mh0, hh0, hsum, hi3, hi5]
  have eh1 : m.h1 = (i6.val + i8.val + (i2.val + i4.val) / 2 ^ 64) % 2 ^ 64 := by
    rw [mh1, hh1, hsum1, hi10, hi11, hi7, hi9, hsum, hi3, hi5, Nat.shiftRight_eq_div_pow]
  have eh2 : m.h2 = i.val + (i6.val + i8.val + (i2.val + i4.val) / 2 ^ 64) / 2 ^ 64 +
      (if full then 1 else 0) := by
    rw [mh2, hh2, hi14, hi15, hi13, hi12, hsum1, hi10, hi11, hi7, hi9, hsum, hi3, hi5,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hc1]
  have ehv : hval st.h = i2.val + 2 ^ 64 * i6.val + 2 ^ 128 * i.val := by
    unfold hval; rw [hiv, hH0, hH1]
  have hcarry : m.h0 + 2 ^ 64 * m.h1 + 2 ^ 128 * m.h2 =
      hval st.h + leNum (data.val.slice at_.val (at_.val + 16)) +
        (if full then 2 ^ 128 else 0) := by
    rw [eh0, eh1, eh2, ehv, hmsg]
    have q := Nat.div_add_mod (i2.val + i4.val) (2 ^ 64)
    have q' := Nat.div_add_mod (i6.val + i8.val + (i2.val + i4.val) / 2 ^ 64) (2 ^ 64)
    generalize (i2.val + i4.val) / 2 ^ 64 = c at q q' ⊢
    generalize (i6.val + i8.val + c) / 2 ^ 64 = c' at q' ⊢
    cases full <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hr : rval st = m.r0 + 2 ^ 64 * m.r1 := by
    simp only [rval, Mul.r1, mr0, mk, ← hr0v, ← hr1v]; rw [← hr1k]
  rw [hnew, m.out_eq mb, ← hcarry, hr, m.product_eq mb, Nat.add_mul_mod_self_left]

end Chacha20Poly1305.Limbs64
