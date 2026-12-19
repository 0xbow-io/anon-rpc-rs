/-
`MlDsa.Spec.toZq` as a ring homomorphism from `Int` onto `ℤ_q`, for moving the extraction's
`i32` arithmetic into the specification's `Fin q` arithmetic.
-/
import MlDsa.Spec.Params
import Mathlib.Tactic.NormNum

open MlDsa.Spec

namespace MlDsaVerify

theorem toZq_val (x : Int) : ((toZq x).val : Int) = x % 8380417 := by
  simp only [toZq, q, Nat.cast_ofNat]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))

theorem toZq_eq_iff (a b : Int) : toZq a = toZq b ↔ (a - b) % 8380417 = 0 := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, toZq_val, toZq_val]
  omega

theorem toZq_natCast (z : Zq) : toZq (z.val : Int) = z := by
  apply Fin.ext
  have h := toZq_val (z.val : Int)
  have hz := z.isLt
  simp only [q] at hz
  omega

theorem toZq_add (a b : Int) : toZq (a + b) = toZq a + toZq b := by
  apply Fin.ext
  rw [Fin.val_add, ← Int.ofNat_inj, toZq_val, Int.natCast_emod, Int.natCast_add, toZq_val,
    toZq_val]
  simp only [q, Nat.cast_ofNat]
  omega

theorem toZq_sub (a b : Int) : toZq (a - b) = toZq a - toZq b := by
  apply Fin.ext
  rw [Fin.val_sub, ← Int.ofNat_inj, toZq_val, Int.natCast_emod, Int.natCast_add, toZq_val]
  have hb := toZq_val b
  have hbl := (toZq b).isLt
  simp only [q, Nat.cast_ofNat] at hbl ⊢
  rw [Int.natCast_sub (by omega), hb]
  omega

theorem toZq_mul (a b : Int) : toZq (a * b) = toZq a * toZq b := by
  apply Fin.ext
  rw [Fin.val_mul, ← Int.ofNat_inj, toZq_val, Int.natCast_emod, Int.natCast_mul, toZq_val,
    toZq_val]
  simp only [q, Nat.cast_ofNat]
  rw [Int.mul_emod]

theorem toZq_neg (a : Int) : toZq (-a) = 0 - toZq a := by
  rw [show -a = 0 - a by omega, toZq_sub]; rfl
