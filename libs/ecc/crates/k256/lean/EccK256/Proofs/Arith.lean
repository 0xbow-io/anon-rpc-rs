/-
The machine operations of `src/base_field.rs`, each as arithmetic on natural numbers with a
bound on its result, so that a column sum's range follows from the ranges of its terms.
-/
import EccK256.Funs
import EccField.Proofs.Bytes
import EccField.Proofs.Choice
import Mathlib

open Aeneas Aeneas.Std Result WP

namespace ecc_k256.Arith

theorem u64_size : U64.size = 2^64 := by simp [U64.size, U64.numBits]

theorem u64_lt (x : Std.U64) : x.val < 2^64 := by scalar_tac

theorem add64 {x y : Std.U64} {A B : Nat} (hx : x.val < A) (hy : y.val < B)
    (h : A + B ≤ 2^64 + 1) : x + y ⦃ z => z.val = x.val + y.val ∧ z.val < A + B ⦄ := by
  step as ⟨z, hz⟩
  omega

theorem add128 {x y : Std.U128} {A B : Nat} (hx : x.val < A) (hy : y.val < B)
    (h : A + B ≤ 2^128 + 1) : x + y ⦃ z => z.val = x.val + y.val ∧ z.val < A + B ⦄ := by
  step as ⟨z, hz⟩
  omega

theorem mul64 {x y : Std.U64} {A B : Nat} (hx : x.val < A) (hy : y.val < B)
    (h : A * B ≤ 2^64) : x * y ⦃ z => z.val = x.val * y.val ∧ z.val < A * B ⦄ := by
  have := Nat.mul_lt_mul'' hx hy
  step as ⟨z, hz⟩
  omega

theorem shr64 {x : Std.U64} {A k : Nat} {s : Std.I32} (hs : s.val = k) (hk : k < 64)
    (hx : x.val < A) : x >>> s ⦃ z => z.val = x.val / 2^k ∧ z.val < A / 2^k + 1 ⦄ := by
  step as ⟨z, hz⟩
  have hk' : s.val.toNat = k := by rw [hs]; rfl
  rw [Nat.shiftRight_eq_div_pow, hk'] at hz
  exact ⟨hz, by rw [hz]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hx))⟩

theorem shr128 {x : Std.U128} {A k : Nat} {s : Std.I32} (hs : s.val = k) (hk : k < 128)
    (hx : x.val < A) : x >>> s ⦃ z => z.val = x.val / 2^k ∧ z.val < A / 2^k + 1 ⦄ := by
  step as ⟨z, hz⟩
  have hk' : s.val.toNat = k := by rw [hs]; rfl
  rw [Nat.shiftRight_eq_div_pow, hk'] at hz
  exact ⟨hz, by rw [hz]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hx))⟩

/-- A left shift that loses the bits from 64 up. -/
theorem shl64 {x : Std.U64} {k : Nat} {s : Std.I32} (hs : s.val = k) (hk : k < 64) :
    x <<< s ⦃ z => z.val = x.val * 2^k % 2^64 ⦄ := by
  step as ⟨z, hz⟩
  have hk' : s.val.toNat = k := by rw [hs]; rfl
  rw [hz, Nat.shiftLeft_eq, hk', u64_size]

/-- The same as a multiple of `2^k`. -/
theorem shl64' {x : Std.U64} {k : Nat} {s : Std.I32} (hs : s.val = k) (hk : k < 64) :
    x <<< s ⦃ z => z.val = x.val % 2^(64 - k) * 2^k ⦄ := by
  apply spec_mono (shl64 hs hk)
  intro z hz
  rw [hz, show (2:Nat)^64 = 2^(64-k) * 2^k by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right]

/-- A left shift that loses nothing. -/
theorem shl64_exact {x : Std.U64} {A k : Nat} {s : Std.I32} (hs : s.val = k) (hk : k < 64)
    (hx : x.val < A) (h : A * 2^k ≤ 2^64) :
    x <<< s ⦃ z => z.val = x.val * 2^k ∧ z.val < A * 2^k ⦄ := by
  apply spec_mono (shl64 hs hk)
  intro z hz
  have : x.val * 2^k < A * 2^k := Nat.mul_lt_mul_of_pos_right hx (by positivity)
  rw [Nat.mod_eq_of_lt (by omega)] at hz
  omega

/-- The or of a multiple of `2^k` and a value below `2^k` is their sum. -/
theorem or_spec {x y : Std.U64} {A k m : Nat} (hx : x.val = m * 2^k) (hy : y.val < 2^k)
    (hA : x.val < A) : lift (x ||| y) ⦃ z => z.val = x.val + y.val ∧ z.val < A + 2^k ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_or]
  rw [hx, mul_comm m, ← Nat.two_pow_add_eq_or_of_lt hy, ← mul_comm m, ← hx]
  omega

/-- The or of a value below `2^k` and a multiple of `2^k` is their sum. -/
theorem or_spec' {x y : Std.U64} {k m : Nat} (hx : x.val < 2^k) (hy : y.val = m * 2^k) :
    lift (x ||| y) ⦃ z => z.val = x.val + y.val ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_or]
  rw [Nat.or_comm, hy, mul_comm m, ← Nat.two_pow_add_eq_or_of_lt hx]
  omega

/-- The or of two bits is set when either is. -/
theorem or_bits (x y : Std.U64) (hx : x.val ≤ 1) (hy : y.val ≤ 1) :
    lift (x ||| y) ⦃ z => z.val = max x.val y.val ∧ z.val ≤ 1 ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_or]
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h <;>
    rcases (by omega : y.val = 0 ∨ y.val = 1) with h' | h' <;> rw [h, h'] <;> decide

/-- The low bit of a mask. -/
theorem and_one {c : Std.U64} (hc : _root_.ecc_field.IsMask c) :
    lift (c &&& 1#u64) ⦃ z => z.val = if c.val = 0 then 0 else 1 ⦄ := by
  simp only [lift, WP.spec_ok]
  rw [_root_.ecc_field.mask_and c _ hc]; rfl

/-- The borrow flag of a subtraction. -/
theorem overflowing_sub_borrow (x y : Std.U64) :
    lift (core.num.U64.overflowing_sub x y) ⦃ r => r.2 = decide (x.val < y.val) ⦄ := by
  simp only [lift, WP.spec_ok]
  have h := core.num.U64.overflowing_sub_eq x y
  split at h <;> simp_all

theorem from_bool_spec (b : Bool) :
    lift (core.convert.num.FromU64Bool.from b) ⦃ z => z.val = if b then 1 else 0 ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromU64Bool.from, WP.spec_ok]

theorem m52_val : base_field.M52.val = 2^52 - 1 := by unfold base_field.M52; rfl

theorem m48_val : base_field.M48.val = 2^48 - 1 := by unfold base_field.M48; rfl

theorem c_val : base_field.C.val = 4294968273 := by unfold base_field.C; rfl

theorem and52 (x : Std.U64) : lift (x &&& base_field.M52) ⦃ z => z.val = x.val % 2^52 ∧
    z.val < 2^52 ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_and, m52_val, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨trivial, Nat.mod_lt _ (by norm_num)⟩

theorem and48 (x : Std.U64) : lift (x &&& base_field.M48) ⦃ z => z.val = x.val % 2^48 ∧
    z.val < 2^48 ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.val_and, m48_val, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨trivial, Nat.mod_lt _ (by norm_num)⟩

theorem low_spec (x : Std.U128) : base_field.low x ⦃ z => z.val = x.val % 2^52 ∧
    z.val < 2^52 ⦄ := by
  unfold base_field.low
  simp only [lift, bind_ok, WP.spec_ok, UScalar.val_and, m52_val, Nat.and_two_pow_sub_one_eq_mod,
    UScalar.cast_val_eq]
  have : (2:Nat)^UScalarTy.U64.numBits = 2^64 := by simp
  rw [this]
  exact ⟨by omega, Nat.mod_lt _ (by norm_num)⟩

theorem cast64 (x : Std.U128) : lift (UScalar.cast .U64 x) ⦃ z => z.val = x.val % 2^64 ∧
    z.val < 2^64 ⦄ := by
  simp only [lift, WP.spec_ok, UScalar.cast_val_eq]
  exact ⟨by simp, Nat.mod_lt _ (by norm_num)⟩

theorem cast64_exact {x : Std.U128} {A : Nat} (hx : x.val < A) (h : A ≤ 2^64) :
    lift (UScalar.cast .U64 x) ⦃ z => z.val = x.val ∧ z.val < A ⦄ := by
  apply spec_mono (cast64 x)
  intro z hz
  omega

theorem cast128 {x : Std.U64} {A : Nat} (hx : x.val < A) :
    lift (UScalar.cast .U128 x) ⦃ z => z.val = x.val ∧ z.val < A ⦄ := by
  simp only [lift, WP.spec_ok]
  have : (UScalar.cast .U128 x : Std.U128).val = x.val := by simp
  omega

/-- `wide` is the product, which 128 bits hold. -/
theorem wide_spec {a b : Std.U64} {A B : Nat} (ha : a.val < A) (hb : b.val < B) :
    base_field.wide a b ⦃ z => z.val = a.val * b.val ∧ z.val < A * B ⦄ := by
  unfold base_field.wide
  have h := Nat.mul_lt_mul'' ha hb
  have h64 := Nat.mul_lt_mul'' (u64_lt a) (u64_lt b)
  step with cast128 ha as ⟨x, hx, _⟩
  step with cast128 hb as ⟨y, hy, _⟩
  step as ⟨z, hz⟩
  rw [hz, hx, hy]
  exact ⟨rfl, h⟩

theorem r_spec : base_field.R ⦃ z => z.val = 4294968273 * 2^4 ∧ z.val < 2^37 ⦄ := by
  unfold base_field.R
  apply spec_mono (shl64_exact (A := 2^33) (k := 4) (by rfl) (by norm_num)
    (by rw [c_val]; norm_num) (by norm_num))
  intro z hz
  rw [c_val] at hz
  omega

end ecc_k256.Arith
