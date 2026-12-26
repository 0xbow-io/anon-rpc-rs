/-
The value of a limb array: the low `k` 64-bit limbs of a list, little-endian. These definitions
and lemmas restate u256num's (`U256num/Proofs/Value.lean`), because the `ecc_field_lean` package
doesn't require u256num's Lean package.
-/
import EccField.Funs
import Mathlib

open Aeneas Aeneas.Std Result

namespace ecc_field

/-- The value of the low `k` limbs of `l`, little-endian, 64 bits each. -/
def limbSum (l : List Std.U64) (k : Nat) : Nat :=
  ∑ j ∈ Finset.range k, (l.getD j 0#u64).val * 2^(64*j)

/-- The value of a limb array. -/
def val {N : Std.Usize} (a : Array Std.U64 N) : Nat := limbSum a.val N.val

theorem limbSum_zero (l : List Std.U64) : limbSum l 0 = 0 := by simp [limbSum]

theorem limbSum_succ (l : List Std.U64) (k : Nat) :
    limbSum l (k+1) = limbSum l k + (l.getD k 0#u64).val * 2^(64*k) := by
  simp [limbSum, Finset.sum_range_succ]

theorem limbSum_lt (l : List Std.U64) (k : Nat) : limbSum l k < 2^(64*k) := by
  induction k with
  | zero => simp [limbSum]
  | succ k ih =>
    rw [limbSum_succ]
    have hx : (l.getD k 0#u64).val + 1 ≤ 2^64 := by scalar_tac
    have h1 := Nat.mul_le_mul_right (2^(64*k)) hx
    have h2 : 2^(64*(k+1)) = 2^64 * 2^(64*k) := by ring
    rw [h2]
    nlinarith

theorem val_lt {N : Std.Usize} (a : Array Std.U64 N) : val a < 2^(64*N.val) := limbSum_lt _ _

theorem limbSum_set_lt (l : List Std.U64) (k i : Nat) (x : Std.U64) (h : k ≤ i) :
    limbSum (l.set i x) k = limbSum l k := by
  unfold limbSum
  apply Finset.sum_congr rfl
  intro j hj
  simp at hj
  simp [List.getD_eq_getElem?_getD, show i ≠ j by omega]

theorem limbSum_set (l : List Std.U64) (k : Nat) (x : Std.U64) (h : k < l.length) :
    limbSum (l.set k x) (k+1) = limbSum l k + x.val * 2^(64*k) := by
  rw [limbSum_succ, limbSum_set_lt _ _ _ _ (le_refl _)]
  simp [List.getD_eq_getElem?_getD, h]

theorem limbSum_congr (l l' : List Std.U64) (k : Nat)
    (h : ∀ j < k, l.getD j 0#u64 = l'.getD j 0#u64) : limbSum l k = limbSum l' k := by
  unfold limbSum
  apply Finset.sum_congr rfl
  intro j hj
  simp at hj
  rw [h j hj]

theorem getElem_eq_getD (l : List Std.U64) (k : Nat) (h : k < l.length) :
    l[k] = l.getD k 0#u64 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem bne_zero (c : Std.U64) : (c != 0#u64) = decide (c.val ≠ 0) := by
  have : (c = 0#u64) ↔ c.val = 0 := by
    constructor
    · intro h; simp [h]
    · intro h; apply UScalar.eq_of_val_eq; simp [h]
  by_cases h : c.val = 0 <;> simp [h, this.mpr, bne_iff_ne]

theorem u64_lt (x : Std.U64) : x.val < 2^64 := by scalar_tac

theorem eq_zero_iff_val (c : Std.U64) : c = 0#u64 ↔ c.val = 0 := by
  constructor
  · intro h; simp [h]
  · intro h; apply UScalar.eq_of_val_eq; simp [h]

@[simp] theorem cast_u128_val (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)]

@[step] theorem lift_cast_u128 (x : Std.U64) :
    lift (UScalar.cast .U128 x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift]

end ecc_field
