/-
`src/mont.rs`'s multiplication, squaring and subtraction for every limb count `N`: at `N = 4`
and `N = 6` the code runs the straight-line functions (`Mont4Mul.lean`, `Mont6Mul.lean` and their
siblings), at every other `N` the loops (`MontCore.lean`), and all meet the same statement.
-/
import EccField.Proofs.Mont4Mul
import EccField.Proofs.Mont4Square
import EccField.Proofs.Mont4Sub
import EccField.Proofs.Mont6Mul
import EccField.Proofs.Mont6Square
import EccField.Proofs.Mont6Sub

open Aeneas Aeneas.Std Result

namespace ecc_field

theorem unrolled_four_eq : mont.UNROLLED_FOUR = 4#usize := by unfold mont.UNROLLED_FOUR; rfl

theorem unrolled_eq : mont.UNROLLED = 6#usize := by unfold mont.UNROLLED; rfl

theorem unrolled_mul_eq : mont.UNROLLED_MUL = 6#usize := by
  unfold mont.UNROLLED_MUL; exact unrolled_eq

set_option exponentiation.threshold 384 in
theorem r_six : R 6#usize = 2^384 := by unfold R; rfl

theorem r_four : R 4#usize = 2^256 := by unfold R; rfl

/-- `mul`: Montgomery's product `a b R^-1 mod p` of a value below `p` and any other. -/
@[step] theorem mul_spec {N : Std.Usize} (a b : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) :
    mont.mul a b m ⦃ r => val r < val m.p ∧ val r * R N % val m.p = val a * val b % val m.p ⦄ := by
  unfold mont.mul
  split
  · rename_i h4
    rw [unrolled_four_eq] at h4
    subst h4
    step with resized_spec 4#usize m.p rfl as ⟨p4, hp4⟩
    step with resized_spec 4#usize a rfl as ⟨a4, ha4⟩
    step with resized_spec 4#usize b rfl as ⟨b4, hb4⟩
    step with mont4_mul_spec a4 b4 p4 m.inv (by rw [hp4]; exact hinv) (by omega)
      as ⟨r4, hr1, hr2⟩
    step with resized_spec 4#usize r4 rfl as ⟨r, hr⟩
    rw [hr, r_four, ← hp4, ← ha4, ← hb4]
    exact ⟨hr1, hr2⟩
  split
  · rename_i h6
    rw [unrolled_mul_eq] at h6
    subst h6
    step with resized_spec 6#usize m.p rfl as ⟨p6, hp6⟩
    step with resized_spec 6#usize a rfl as ⟨a6, ha6⟩
    step with resized_spec 6#usize b rfl as ⟨b6, hb6⟩
    step with mont6_mul_spec a6 b6 p6 m.inv (by rw [hp6]; exact hinv) (by omega)
      as ⟨r6, hr1, hr2⟩
    step with resized_spec 6#usize r6 rfl as ⟨r, hr⟩
    rw [hr, r_six, ← hp6, ← ha6, ← hb6]
    exact ⟨hr1, hr2⟩
  · exact mul_loop_path a b m hN hinv ha

/-- `square`: Montgomery's square `a^2 R^-1 mod p` of a value below `p`. -/
@[step] theorem square_spec {N : Std.Usize} (a : Array Std.U64 N) (m : modulus.Modulus N)
    (hN : 0 < N.val) (hinv : NegInv (val m.p) m.inv) (ha : val a < val m.p) :
    mont.square a m ⦃ r => val r < val m.p ∧ val r * R N % val m.p = val a * val a % val m.p ⦄ := by
  unfold mont.square
  split
  · rename_i h4
    rw [unrolled_four_eq] at h4
    subst h4
    step with resized_spec 4#usize m.p rfl as ⟨p4, hp4⟩
    step with resized_spec 4#usize a rfl as ⟨a4, ha4⟩
    step with mont4_square_spec a4 p4 m.inv (by rw [hp4]; exact hinv) (by omega)
      as ⟨r4, hr1, hr2⟩
    step with resized_spec 4#usize r4 rfl as ⟨r, hr⟩
    rw [hr, r_four, ← hp4, ← ha4]
    exact ⟨hr1, hr2⟩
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
  split
  · rename_i h4
    rw [unrolled_four_eq] at h4
    subst h4
    step with resized_spec 4#usize a rfl as ⟨a4, ha4⟩
    step with resized_spec 4#usize b rfl as ⟨b4, hb4⟩
    step with resized_spec 4#usize p rfl as ⟨p4, hp4⟩
    step with mont4_sub_spec a4 b4 p4 (by omega) (by omega) as ⟨r4, hr4⟩
    step with resized_spec 4#usize r4 rfl as ⟨r, hr⟩
    rw [hr, hr4, ha4, hb4, hp4]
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

end ecc_field
