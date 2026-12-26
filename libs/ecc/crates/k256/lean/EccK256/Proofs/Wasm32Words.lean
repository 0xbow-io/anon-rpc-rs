/-
The one function of this crate that WebAssembly compiles from other source, proven by hand:
`base_field::wide`, which multiplies 32-bit halves as ecc-field's `limbs::mac` does there.
`Wasm32Carried.lean` carries every other theorem of the host over on top of it.
-/
import EccK256.Wasm32.Transport

open Aeneas Aeneas.Std Result WP
open ecc_field.wasm32 (halves and_low half_mul)

namespace ecc_k256.wasm32.Arith

/-- `wide` is the product, which 128 bits hold. -/
theorem wide_spec {a b : Std.U64} {A B : Nat} (ha : a.val < A) (hb : b.val < B) :
    base_field.wide a b ⦃ z => z.val = a.val * b.val ∧ z.val < A * B ⦄ := by
  have hAB := Nat.mul_lt_mul'' ha hb
  have h := halves a.val b.val
  have hb : a.val < 2 ^ 64 := by scalar_tac
  have hc : b.val < 2 ^ 64 := by scalar_tac
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max_eq]
  have hbc : a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h00 := half_mul (Nat.mod_lt a.val (by norm_num : 0 < 2 ^ 32)) (Nat.mod_lt b.val (by norm_num : 0 < 2 ^ 32))
  have h01 := half_mul (Nat.mod_lt a.val (by norm_num : 0 < 2 ^ 32)) (show b.val / 2 ^ 32 < 2 ^ 32 by omega)
  have h10 := half_mul (show a.val / 2 ^ 32 < 2 ^ 32 by omega) (Nat.mod_lt b.val (by norm_num : 0 < 2 ^ 32))
  have h11 := half_mul (show a.val / 2 ^ 32 < 2 ^ 32 by omega) (show b.val / 2 ^ 32 < 2 ^ 32 by omega)
  simp only at h
  unfold base_field.wide
  simp only [base_field.wide.LOW]
  step as ⟨b0, hb0⟩; rw [and_low] at hb0
  step as ⟨b1, hb1⟩; rw [Nat.shiftRight_eq_div_pow] at hb1
  step as ⟨c0, hc0⟩; rw [and_low] at hc0
  step as ⟨c1, hc1⟩; rw [Nat.shiftRight_eq_div_pow] at hc1
  rw [← hb0, ← hc0] at h00
  rw [← hb0, ← hc1] at h01
  rw [← hb1, ← hc0] at h10
  rw [← hb1, ← hc1] at h11
  rw [← hb0, ← hb1, ← hc0, ← hc1] at h
  step as ⟨p00, hp00⟩
  step as ⟨p01, hp01⟩
  step as ⟨p10, hp10⟩
  step as ⟨p11, hp11⟩
  rw [← hp00, ← hp01, ← hp10, ← hp11] at h
  rw [← hp00] at h00
  rw [← hp01] at h01
  rw [← hp10] at h10
  rw [← hp11] at h11
  step as ⟨i, hi⟩; rw [Nat.shiftRight_eq_div_pow] at hi
  step as ⟨i1, hi1⟩; rw [and_low] at hi1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩; rw [and_low] at hi3
  step as ⟨middle, hm⟩
  rw [hi2, hi, hi1, hi3] at hm
  rw [← hm] at h
  step as ⟨i4, hi4⟩; rw [and_low] at hi4
  step as ⟨i5, hi5⟩
  have hi5' : i5.val = 2 ^ 32 * (middle.val % 2 ^ 32) := by
    rw [hi5, Nat.shiftLeft_eq, show U64.size = 2 ^ 32 * 2 ^ 32 by simp [U64.size, U64.numBits],
      Nat.mul_mod_mul_right, Nat.mul_comm]
  step as ⟨lo, hlo⟩
  rw [UScalar.val_or, hi4, hi5', Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))] at hlo
  step as ⟨i6, hi6⟩; rw [Nat.shiftRight_eq_div_pow] at hi6
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩; rw [Nat.shiftRight_eq_div_pow] at hi8
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩; rw [Nat.shiftRight_eq_div_pow] at hi10
  step as ⟨hi, hhi⟩
  have hhi' : hi.val < 2 ^ 64 := by scalar_tac
  have hlo' : lo.val < 2 ^ 64 := by scalar_tac
  step as ⟨i11, hi11⟩
  have e11 : i11.val = hi.val := by rw [hi11]
  step as ⟨i12, hi12⟩
  have e12 : i12.val = 2 ^ 64 * hi.val := by
    rw [hi12, Nat.shiftLeft_eq, e11, Nat.mod_eq_of_lt, Nat.mul_comm]
    simp [U128.size, U128.numBits]; omega
  step as ⟨i13, hi13⟩
  have e13 : i13.val = lo.val := by rw [hi13]
  have e14 : (i12 ||| i13).val = a.val * b.val := by
    rw [UScalar.val_or, e12, e13, ← Nat.two_pow_add_eq_or_of_lt hlo', hhi, hi9, hi7, hi6, hi8, hi10, hlo, ← h]; ring
  exact ⟨e14, by rw [e14]; exact hAB⟩

end ecc_k256.wasm32.Arith
