import EccField.Proofs.Safegcd
import EccField.Proofs.SafegcdHullBound

/-!
The step bounds of safegcd: after 590 division steps from `zeta = -1`, `f` is a gcd of the
inputs, for odd `f` up to `safegcdLimit` and `0 ≤ g ≤ f`, and after 885 steps for odd `f` up to
`2^384`. `safegcd_inverts` and `safegcd_inverts_six` prove the two inversions correct from
`SafegcdBound`, and this module proves the bounds, so the inversions rest on Lean's standard axioms
alone.

The bound is Bernstein's 2023 hull-light proof, in its rational form, which HOL Light checks as
`DIVSTEP_ENDTOEND_BITS_SIMPLE` (jrh13/hol-light, `Divstep/`): for the step that starts `delta` at
1/2, `n` steps take any `0 ≤ g ≤ f ≤ 2^b` to `g = 0` when `9437 b + 1 ≤ 4096 n`, which is 590
steps for `b = 256` and 885 for `b = 384`. `SafegcdHullBound.lean` ports it, with the kernel checking every hull inclusion and
lattice point, and its constants cover `f` up to about `2^256.08` at 590 steps, above
`safegcdLimit`, about `2^256.01`, the limit of Pieter Wuille's hull search
(<https://github.com/sipa/safegcd-bounds>, `half_delta_output.txt` line 590).

This module connects the two: `dstep` from `zeta` is hull-light's step with `i = -zeta - 1`, a `g`
of 0 stays 0, and each step keeps the common divisors of `f` and `g` while `f` is odd.
-/

open Aeneas Aeneas.Std Result

namespace ecc_field

theorem traj_odd (P X : Int) (hP : P % 2 = 1) (n : Nat) : (traj P X n).f % 2 = 1 := by
  induction n with
  | zero => exact hP
  | succ n ih => simp only [traj, Function.iterate_succ_apply'] at ih ⊢; exact dstep_odd _ ih

/-- The trajectory of `dstep` is a run of hull-light's steps, with `i = -zeta - 1`. -/
theorem traj_step (P X : Int) (hP : P % 2 = 1) (n : Nat) :
    Hull.Step (-(traj P X n).z - 1) (traj P X n).f (traj P X n).g
      (-(traj P X (n + 1)).z - 1) (traj P X (n + 1)).f (traj P X (n + 1)).g := by
  have hf := traj_odd P X hP n
  simp only [traj, Function.iterate_succ_apply'] at hf ⊢
  generalize dstep^[n] ⟨-1, P, X, 1, 0, 0, 1⟩ = t at hf ⊢
  unfold dstep
  split_ifs with hg hz
  · right; right
    refine ⟨by omega, by simp only; ring, rfl, ?_⟩
    simp only
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
  · right; left
    refine ⟨by omega, by simp only; ring, rfl, ?_⟩
    simp only
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
  · left
    refine ⟨by simp only; ring, rfl, ?_⟩
    simp only
    exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))

/-- A `g` of 0 stays 0. -/
theorem traj_g0 (P X : Int) (n k : Nat) (h : (traj P X n).g = 0) : (traj P X (n + k)).g = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [traj, Function.iterate_succ_apply'] at ih ⊢
    generalize dstep^[n + k] ⟨-1, P, X, 1, 0, 0, 1⟩ = t at ih ⊢
    unfold dstep
    rw [ih]
    simp

/-- A divisor of an odd `f` that divides `2 h` divides `h`. -/
theorem dvd_of_dvd_two_mul {c f h : Int} (hf : f % 2 = 1) (hcf : c ∣ f) (hc : c ∣ 2 * h) :
    c ∣ h := by
  have hco : IsCoprime c 2 := by
    obtain ⟨k, hk⟩ : ∃ k, c = 2 * k + 1 := by
      by_contra hne
      have : c % 2 = 0 := by
        by_contra h2; exact hne ⟨c / 2, by omega⟩
      obtain ⟨m, hm⟩ := hcf
      have : f % 2 = 0 := by rw [hm, Int.mul_emod, this]; simp
      omega
    exact ⟨1, -k, by rw [hk]; ring⟩
  exact hco.dvd_of_dvd_mul_left hc

/-- Each step keeps the common divisors of `f` and `g`, for odd `f`. -/
theorem dstep_dvd (t : DS) (hf : t.f % 2 = 1) (c : Int) :
    (c ∣ (dstep t).f ∧ c ∣ (dstep t).g) ↔ (c ∣ t.f ∧ c ∣ t.g) := by
  unfold dstep
  split_ifs with hg hz
  · simp only
    have h2 : 2 * ((t.g - t.f) / 2) = t.g - t.f :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
    constructor
    · rintro ⟨h1, h3⟩
      have : c ∣ t.g - t.f := h2 ▸ dvd_mul_of_dvd_right h3 2
      exact ⟨(dvd_sub h1 this).trans (by rw [sub_sub_cancel]), h1⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h3, dvd_of_dvd_two_mul hf h1 (by rw [h2]; exact dvd_sub h3 h1)⟩
  · simp only
    have h2 : 2 * ((t.g + t.f) / 2) = t.g + t.f :=
      Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
    constructor
    · rintro ⟨h1, h3⟩
      have : c ∣ t.g + t.f := h2 ▸ dvd_mul_of_dvd_right h3 2
      exact ⟨h1, (dvd_sub this h1).trans (by rw [add_sub_cancel_right])⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, dvd_of_dvd_two_mul hf h1 (by rw [h2]; exact dvd_add h3 h1)⟩
  · simp only
    have h2 : 2 * (t.g / 2) = t.g := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero (by omega))
    constructor
    · rintro ⟨h1, h3⟩
      exact ⟨h1, h2 ▸ dvd_mul_of_dvd_right h3 2⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, dvd_of_dvd_two_mul hf h1 (by rw [h2]; exact h3)⟩

theorem traj_dvd (P X : Int) (hP : P % 2 = 1) (n : Nat) (c : Int) :
    (c ∣ (traj P X n).f ∧ c ∣ (traj P X n).g) ↔ (c ∣ P ∧ c ∣ X) := by
  induction n with
  | zero => simp [traj]
  | succ n ih =>
    rw [← ih]
    simp only [traj, Function.iterate_succ_apply']
    exact dstep_dvd _ (traj_odd P X hP n) c

/-- Once some step up to `n` takes `g` to 0, the `f` of step `n` is a gcd of the inputs. -/
theorem gcd_of_g0 (P X : Int) (hP : P % 2 = 1) (n : Nat) (h : ∃ k ≤ n, (traj P X k).g = 0) :
    (traj P X n).f ∣ P ∧ (traj P X n).f ∣ X ∧ ∀ c : Int, c ∣ P → c ∣ X → c ∣ (traj P X n).f := by
  obtain ⟨k, hk, hg⟩ := h
  have hn : (traj P X n).g = 0 := by
    have := traj_g0 P X k (n - k) hg
    rwa [Nat.add_sub_cancel' hk] at this
  have hd := traj_dvd P X hP n
  rw [hn] at hd
  refine ⟨((hd _).mp ⟨dvd_rfl, dvd_zero _⟩).1, ((hd _).mp ⟨dvd_rfl, dvd_zero _⟩).2,
    fun c hcP hcX => ((hd c).mpr ⟨hcP, hcX⟩).1⟩

/-- The 590-step bound, from hull-light's end-to-end theorem. -/
theorem safegcd_bound : SafegcdBound safegcdLimit 590 := fun P X hP hPL hX0 hXP =>
  gcd_of_g0 P X hP 590 <| Hull.steps590 (fun n => -(traj P X n).z - 1) (fun n => (traj P X n).f)
    (fun n => (traj P X n).g) (by simp [traj]) (by simpa [traj] using hX0)
    (by simpa [traj] using hXP) (by simpa [traj, safegcdLimit] using hPL) (traj_step P X hP)

/-- The 885-step bound for `f` up to `2^384`, from the same theorem. -/
theorem safegcd_bound_six : SafegcdBound (2^384) 885 := fun P X hP hPL hX0 hXP =>
  gcd_of_g0 P X hP 885 <| Hull.steps885 (fun n => -(traj P X n).z - 1) (fun n => (traj P X n).f)
    (fun n => (traj P X n).g) (by simp [traj]) (by simpa [traj] using hX0)
    (by simpa [traj] using hXP) hPL (traj_step P X hP)

/-- `safegcd::invert_four_words` computes `x^(P-2) mod P` for an odd prime `P` less than `2^256`. -/
theorem safegcd_invert_correct : SafegcdInverts := safegcd_inverts safegcd_bound

/-- `safegcd::invert_six_words` computes `x^(P-2) mod P` for an odd prime `P` less than `2^384`. -/
theorem safegcd_invert_six_correct : SafegcdInvertsSix := safegcd_inverts_six safegcd_bound_six

/-- `Modulus::<4>::invert`, which the curve crates with their own field representation call, is
`value^(p-2) mod p` for a valid prime modulus and `value < p`. -/
theorem modulus4_invert_spec (m : modulus.Modulus 4#usize) (hv : Valid m) (hprime : (val m.p).Prime)
    (value : Array Std.U64 4#usize) (hvalue : val value < val m.p) :
    modulus.Modulus4.invert m value ⦃ r => val r = val value ^ (val m.p - 2) % val m.p ⦄ :=
  safegcd_invert_correct value m.safegcd (val m.p) (hv.hsg (by simp)) hprime hv.hp3
    (lt_of_lt_of_le (val_lt m.p) (by simp)) hvalue

end ecc_field
