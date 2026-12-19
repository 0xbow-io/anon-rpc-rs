/-
The hull checks of safegcd's bound: a polygon is a list of constraints `a x + b y ≤ c`, and an
inclusion of one polygon's linear image in another is checked by Farkas certificates.
`SafegcdHullData.lean` holds the polygons and certificates; the kernel checks each inclusion by
evaluating `Inc.check`, and `Inc.holds` turns a passing check into the inclusion over `ℚ`.
-/
import EccField.Proofs.SafegcdHullData
import Mathlib.Tactic

namespace ecc_field.Hull

/-- Numerator and denominator of `s`, hull-light's rational per-step contraction. -/
def sN : Int := 30902639
def sD : Int := 41749730

/-- `s = 30902639 / 41749730`, about `2^-0.4346`: each step scales the hulls by `1 / s`. -/
def s : ℚ := 30902639 / 41749730

theorem s_pos : 0 < s := by unfold s; norm_num
theorem s_ne : s ≠ 0 := s_pos.ne'
theorem s_le_one : s ≤ 1 := by unfold s; norm_num
theorem sD_mul_s (k : Nat) : (sD : ℚ) ^ k * s ^ k = (sN : ℚ) ^ k := by
  rw [← mul_pow]; congr 1; unfold s sD sN; norm_num

/-- The point `(x, y)` satisfies every constraint of `cs`. -/
def Mem (cs : Cs) (x y : ℚ) : Prop := ∀ c ∈ cs, (c.1 : ℚ) * x + c.2.1 * y ≤ c.2.2

/-- `A x + B y ≤ C` follows from the constraints `c1` and `c2`: the multipliers that solve for
`(A, B)` by Cramer's rule are nonnegative and bound `C`. -/
def farkas (c1 c2 : Int × Int × Int) (A B C : Int) : Bool :=
  let mu := c1.1 * c2.2.1 - c2.1 * c1.2.1
  let l1 := A * c2.2.1 - B * c2.1
  let l2 := c1.1 * B - c1.2.1 * A
  decide (0 < mu) && decide (0 ≤ l1) && decide (0 ≤ l2) &&
    decide (l1 * c1.2.2 + l2 * c2.2.2 ≤ mu * C)

/-- Each constraint `(d, e, f)` of `cs`, mapped back through `p`'s matrix and multiplied by
`sD^sp`, follows from the two constraints of `p.old` its certificate names. -/
def checkCs (p : Inc) (pd pn : Int) : Cs → List (Nat × Nat) → Bool
  | [], [] => true
  | c :: cs, j :: js =>
    farkas (p.old.getD j.1 (0, 0, 0)) (p.old.getD j.2 (0, 0, 0))
      (pd * (c.1 * p.m00 + c.2.1 * p.m10)) (pd * (c.1 * p.m01 + c.2.1 * p.m11))
      (c.2.2 * p.den * pn) && checkCs p pd pn cs js
  | _, _ => false

/-- The kernel-decidable check of an inclusion. -/
def Inc.check (p : Inc) : Bool := decide (0 < p.den) && checkCs p (sD ^ p.sp) (sN ^ p.sp) p.new p.cert

/-- The inclusion itself: `p.old`, mapped by `[m00 m01; m10 m11] / (den s^sp)`, lies in `p.new`. -/
def Inc.Holds (p : Inc) : Prop :=
  ∀ x y : ℚ, Mem p.old x y →
    Mem p.new ((p.m00 * x + p.m01 * y) / (p.den * s ^ p.sp))
      ((p.m10 * x + p.m11 * y) / (p.den * s ^ p.sp))

theorem mem_getD {cs : Cs} {x y : ℚ} (h : Mem cs x y) (j : Nat) :
    ((cs.getD j (0, 0, 0)).1 : ℚ) * x + (cs.getD j (0, 0, 0)).2.1 * y ≤ (cs.getD j (0, 0, 0)).2.2 := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : cs[j]? with
  | none => simp
  | some c => exact h c (List.mem_of_getElem? hj)

theorem farkas_sound {c1 c2 : Int × Int × Int} {A B C : Int} (h : farkas c1 c2 A B C = true)
    {x y : ℚ} (h1 : (c1.1 : ℚ) * x + c1.2.1 * y ≤ c1.2.2) (h2 : (c2.1 : ℚ) * x + c2.2.1 * y ≤ c2.2.2) :
    (A : ℚ) * x + B * y ≤ C := by
  obtain ⟨a1, b1, e1⟩ := c1
  obtain ⟨a2, b2, e2⟩ := c2
  simp only [farkas, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmu, hl1⟩, hl2⟩, hc⟩ := h
  simp only at h1 h2 hmu hl1 hl2 hc
  have hmu' : (0 : ℚ) < a1 * b2 - a2 * b1 := by exact_mod_cast hmu
  have hl1' : (0 : ℚ) ≤ A * b2 - B * a2 := by exact_mod_cast hl1
  have hl2' : (0 : ℚ) ≤ a1 * B - b1 * A := by exact_mod_cast hl2
  have hc' : ((A * b2 - B * a2) * e1 + (a1 * B - b1 * A) * e2 : ℚ) ≤ (a1 * b2 - a2 * b1) * C := by
    exact_mod_cast hc
  have k1 := mul_le_mul_of_nonneg_left h1 hl1'
  have k2 := mul_le_mul_of_nonneg_left h2 hl2'
  have key : (a1 * b2 - a2 * b1 : ℚ) * (A * x + B * y) =
      (A * b2 - B * a2) * (a1 * x + b1 * y) + (a1 * B - b1 * A) * (a2 * x + b2 * y) := by ring
  by_contra hne
  have := mul_lt_mul_of_pos_left (lt_of_not_ge hne) hmu'
  linarith

theorem checkCs_sound (p : Inc) {x y : ℚ} (hx : Mem p.old x y) (hden : 0 < p.den) :
    ∀ (cs : Cs) (js : List (Nat × Nat)), checkCs p (sD ^ p.sp) (sN ^ p.sp) cs js = true →
      Mem cs ((p.m00 * x + p.m01 * y) / (p.den * s ^ p.sp))
        ((p.m10 * x + p.m11 * y) / (p.den * s ^ p.sp))
  | [], [], _ => fun _ h => (List.not_mem_nil h).elim
  | [], _ :: _, h => by simp [checkCs] at h
  | _ :: _, [], h => by simp [checkCs] at h
  | c :: cs, j :: js, h => by
    simp only [checkCs, Bool.and_eq_true] at h
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · have hf := farkas_sound h.1 (mem_getD hx j.1) (mem_getD hx j.2)
      obtain ⟨d, e, f⟩ := c'
      simp only at hf ⊢
      have hK : (0 : ℚ) < p.den * s ^ p.sp := mul_pos (by exact_mod_cast hden) (pow_pos s_pos _)
      have hD : (0 : ℚ) < (sD : ℚ) ^ p.sp := pow_pos (by unfold sD; norm_num) _
      have hsd := sD_mul_s p.sp
      push_cast at hf
      have e1 : (d : ℚ) * ((p.m00 * x + p.m01 * y) / (p.den * s ^ p.sp)) +
          e * ((p.m10 * x + p.m11 * y) / (p.den * s ^ p.sp)) =
          ((sD : ℚ) ^ p.sp * (d * p.m00 + e * p.m10) * x + (sD : ℚ) ^ p.sp * (d * p.m01 + e * p.m11) * y) /
            ((sD : ℚ) ^ p.sp * (p.den * s ^ p.sp)) := by
        field_simp
        ring
      have e2 : (sD : ℚ) ^ p.sp * (p.den * s ^ p.sp) = p.den * (sN : ℚ) ^ p.sp := by
        rw [← hsd]; ring
      rw [e1, div_le_iff₀ (mul_pos hD hK), e2]
      linarith
    · exact checkCs_sound p hx hden cs js h.2 c' hc'

theorem Inc.holds (p : Inc) (h : p.check = true) : p.Holds := by
  simp only [Inc.check, Bool.and_eq_true, decide_eq_true_eq] at h
  intro x y hx
  exact checkCs_sound p hx h.1 p.new p.cert h.2

/-! ## The inclusions, checked by the kernel -/

theorem t0_holds : t0.Holds := t0.holds (by decide +kernel)
theorem t1_holds : t1.Holds := t1.holds (by decide +kernel)
theorem t3_holds : t3.Holds := t3.holds (by decide +kernel)
theorem t5_holds : t5.Holds := t5.holds (by decide +kernel)
theorem tm2_holds : tm2.Holds := tm2.holds (by decide +kernel)
theorem tm1_holds : tm1.Holds := tm1.holds (by decide +kernel)
theorem tm4_holds : tm4.Holds := tm4.holds (by decide +kernel)
theorem tm3_holds : tm3.Holds := tm3.holds (by decide +kernel)
theorem init_holds : init.Holds := init.holds (by decide +kernel)
theorem outer_holds : outer.Holds := outer.holds (by decide +kernel)

end ecc_field.Hull
