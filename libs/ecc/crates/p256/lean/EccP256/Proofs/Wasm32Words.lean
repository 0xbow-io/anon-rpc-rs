/-
The functions that WebAssembly compiles from other source, proven by hand: `vartime::field::
wide_mul`, which multiplies 32-bit halves because a 64-bit `u128` product is a call to `__multi3`
there. `Wasm32Carried.lean` carries every other theorem of the host over on top of it.
-/
import EccP256.Wasm32.Transport
import EccField.Proofs.Wasm32Words

open Aeneas Aeneas.Std Result

namespace ecc_p256.wasm32.vartime.field

open _root_.ecc_field.wasm32 (halves and_low half_mul)

theorem wide_mul_spec (a b : Std.U64) :
    wide_mul a b ⦃ r => r.1.val + 2^64 * r.2.val = a.val * b.val ⦄ := by
  have h := halves a.val b.val
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have h00 := half_mul (Nat.mod_lt a.val (by norm_num : 0 < 2 ^ 32))
    (Nat.mod_lt b.val (by norm_num : 0 < 2 ^ 32))
  have h01 := half_mul (Nat.mod_lt a.val (by norm_num : 0 < 2 ^ 32))
    (show b.val / 2 ^ 32 < 2 ^ 32 by omega)
  have h10 := half_mul (show a.val / 2 ^ 32 < 2 ^ 32 by omega)
    (Nat.mod_lt b.val (by norm_num : 0 < 2 ^ 32))
  have h11 := half_mul (show a.val / 2 ^ 32 < 2 ^ 32 by omega)
    (show b.val / 2 ^ 32 < 2 ^ 32 by omega)
  simp only at h
  unfold wide_mul
  simp only [wide_mul.LOW]
  step as ⟨a0, ha0⟩; rw [and_low] at ha0
  step as ⟨a1, ha1⟩; rw [Nat.shiftRight_eq_div_pow] at ha1
  step as ⟨b0, hb0⟩; rw [and_low] at hb0
  step as ⟨b1, hb1⟩; rw [Nat.shiftRight_eq_div_pow] at hb1
  rw [← ha0, ← hb0] at h00
  rw [← ha0, ← hb1] at h01
  rw [← ha1, ← hb0] at h10
  rw [← ha1, ← hb1] at h11
  rw [← ha0, ← ha1, ← hb0, ← hb1] at h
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
  step as ⟨hi', hhi⟩
  rw [hlo, hhi, hi9, hi7, hi6, hi8, hi10, ← h]
  ring

end ecc_p256.wasm32.vartime.field
