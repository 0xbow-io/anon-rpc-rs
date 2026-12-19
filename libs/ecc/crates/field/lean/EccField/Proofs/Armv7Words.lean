/-
The functions that 32-bit ARM compiles from other limb counts than the host, proven by hand:
`mont::{mul, square, sub_mod}` read `UNROLLED_FOUR` and `UNROLLED_MUL`, which a 32-bit target sets
to 0, so products run the loops at every limb count while squares and subtractions stay
straight-line at six limbs. The paths they take are the host's, carried over first.
`Armv7Carried.lean` carries every other theorem of the host over on top of these.
-/
import EccField.Armv7.Transport
import EccField.Proofs.Public
import EccField.Proofs.Mont
import EccField.Proofs.Safegcd

open Aeneas Aeneas.Std Result

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
carry_over_armv7 ecc_field.mul_loop_path ecc_field.sub_mod_loop_path ecc_field.resized_spec
  ecc_field.mont6_square_spec ecc_field.mont6_sub_spec

namespace ecc_field.armv7

open ecc_field (R)

/-- No field has 0 limbs, the count that stands for "unroll none". -/
theorem no_limbs {N : Std.Usize} (hN : 0 < N.val) : N ≠ 0#usize := by rintro rfl; simp at hN

theorem unrolled_four_eq : mont.UNROLLED_FOUR = 0#usize := by unfold mont.UNROLLED_FOUR; rfl

theorem unrolled_eq : mont.UNROLLED = 6#usize := by unfold mont.UNROLLED; rfl

theorem unrolled_mul_eq : mont.UNROLLED_MUL = 0#usize := by unfold mont.UNROLLED_MUL; rfl

set_option exponentiation.threshold 384 in
theorem r_six : R 6#usize = 2^384 := by unfold R; rfl

/-- `mul`: Montgomery's product `a b R^-1 mod p` of a value below `p` and any other. -/
@[step] theorem mul_spec {N : Std.Usize} (a b : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) :
    mont.mul a b m ⦃ r => val r < val m.p ∧ val r * R N % val m.p = val a * val b % val m.p ⦄ := by
  unfold mont.mul
  rw [unrolled_four_eq, unrolled_mul_eq, ite_eq_right (no_limbs hN), ite_eq_right (no_limbs hN)]
  exact mul_loop_path a b m hN hinv ha

/-- `square`: Montgomery's square `a^2 R^-1 mod p` of a value below `p`. -/
@[step] theorem square_spec {N : Std.Usize} (a : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) :
    mont.square a m ⦃ r => val r < val m.p ∧ val r * R N % val m.p = val a * val a % val m.p ⦄ := by
  unfold mont.square
  rw [unrolled_four_eq, ite_eq_right (no_limbs hN)]
  split
  · rename_i h6
    rw [unrolled_eq] at h6
    subst h6
    step with resized_spec 6#usize m.p rfl as ⟨p6, hp6⟩
    step with resized_spec 6#usize a rfl as ⟨a6, ha6⟩
    step with mont6_square_spec a6 p6 m.inv (by rw [hp6]; exact hinv) (by omega)
      as ⟨r6, hr1, hr2⟩
    step with resized_spec 6#usize r6 rfl as ⟨r, hr⟩
    rw [hr, r_six, ← hp6, ← ha6]
    exact ⟨hr1, hr2⟩
  · exact mul_spec a a m hN hinv ha

/-- `sub_mod`: `a - b mod p` for values below `p`. -/
@[step] theorem sub_mod_spec {N : Std.Usize} (a b p : Array Std.U64 N)
    (ha : val a < val p) (hb : val b < val p) :
    mont.sub_mod a b p ⦃ r => val r = (val a + val p - val b) % val p ⦄ := by
  unfold mont.sub_mod
  have hN : 0 < N.val := by
    by_contra h
    have h0 : N.val = 0 := by omega
    simp [val, h0, limbSum] at ha
  rw [unrolled_four_eq, ite_eq_right (no_limbs hN)]
  split
  · rename_i h6
    rw [unrolled_eq] at h6
    subst h6
    step with resized_spec 6#usize a rfl as ⟨a6, ha6⟩
    step with resized_spec 6#usize b rfl as ⟨b6, hb6⟩
    step with resized_spec 6#usize p rfl as ⟨p6, hp6⟩
    step with mont6_sub_spec a6 b6 p6 (by omega) (by omega) as ⟨r6, hr6⟩
    step with resized_spec 6#usize r6 rfl as ⟨r, hr⟩
    rw [hr, hr6, ha6, hb6, hp6]
  · exact sub_mod_loop_path a b p (by omega) ha hb

end ecc_field.armv7
