/-
`src/vartime/point.rs`: Jacobian points of P-384 for the variable-time verifier, against SEC 1's
group law over `F_p` (`EccP384.Group.addK`).
-/
import EccP384.Proofs.Vartime.Field
import EccP384.Proofs.Jacobian
import EccP384.Proofs.Smul

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group
open EccP384.Curve (Z)

namespace ecc_p384.vartime.point

open ecc_p384.vartime.base

/-- `b` of P-384 in `F_p`. -/
abbrev bZ : Z := (P384.b : Z)

/-- The Jacobian point `j` stands for `P`: its limbs are below `p`, `Z = 0` for `O`, and
`(X, Y, Z) = (x Z², y Z³, Z)` with `Z ≠ 0` for `(x, y)`. -/
def JRep (j : Jacobian) (P : Point Z) : Prop :=
  Canon j.x ∧ Canon j.y ∧ Canon j.z ∧
  match P with
  | .infinity => fe j.z = 0
  | .affine x y => fe j.z ≠ 0 ∧ fe j.x = x * fe j.z ^ 2 ∧ fe j.y = y * fe j.z ^ 3

theorem double_spec (j : Jacobian) (P : Point Z) (hj : JRep j P) (hP : OnK bZ P) :
    Jacobian.double j ⦃ r => JRep r (addK P P) ⦄ := by
  obtain ⟨hx, hy, hz, hrep⟩ := hj
  unfold Jacobian.double
  step*
  have eZ3 : fe z3 = 2 * (fe j.y * fe j.z) := by rw [z3_post1, f6_post1]; ring
  have eX3 : fe x3 = (3 * ((fe j.x - fe j.z ^ 2) * (fe j.x + fe j.z ^ 2))) ^ 2
      - 8 * (fe j.x * fe j.y ^ 2) := by
    rw [x3_post1, f4_post1, f5_post1, beta4_post1, f3_post1, beta_post1, gamma_post1,
      alpha1_post1, f2_post1, alpha_post1, f_post1, f1_post1, delta_post1]
    ring
  have eY3 : fe y3 = 3 * ((fe j.x - fe j.z ^ 2) * (fe j.x + fe j.z ^ 2))
      * (4 * (fe j.x * fe j.y ^ 2) - ((3 * ((fe j.x - fe j.z ^ 2) * (fe j.x + fe j.z ^ 2))) ^ 2
        - 8 * (fe j.x * fe j.y ^ 2))) - 8 * (fe j.y ^ 2) ^ 2 := by
    rw [y3_post1, f11_post1, gamma8_post1, f9_post1, f8_post1, f7_post1, f10_post1, eX3,
      beta4_post1, f3_post1, beta_post1, gamma_post1, alpha1_post1, f2_post1, alpha_post1,
      f_post1, f1_post1, delta_post1]
    ring
  refine ⟨x3_post, y3_post, z3_post, ?_⟩
  cases P with
  | infinity =>
    simp only [addK]
    simp only at hrep ⊢
    rw [eZ3, hrep]; ring
  | affine x y =>
    obtain ⟨hz0, hX, hY⟩ := hrep
    simp only [OnK] at hP
    have hy0 : y ≠ 0 := y_ne_zero bZ EccP384.Curve.no_root hP
    have hyy : y + y ≠ 0 := by
      rw [← two_mul]; exact mul_ne_zero EccP384.Curve.two_ne_zero' hy0
    obtain ⟨hZ3, hdbl⟩ := EccP384.Jacobian.dbl_ok (x := x) hz0 hy0 EccP384.Curve.two_ne_zero'
    simp only [addK, ite_true, hyy, ite_false, hdbl]
    rw [hX, hY] at eX3 eY3
    rw [hY] at eZ3
    refine ⟨by rw [eZ3]; exact hZ3, ?_, ?_⟩
    · rw [eX3, eZ3, div_mul_cancel₀ _ (pow_ne_zero _ hZ3)]
    · rw [eY3, eZ3, div_mul_cancel₀ _ (pow_ne_zero _ hZ3)]

theorem is_identity_spec (j : Jacobian) (P : Point Z) (hj : JRep j P) :
    Jacobian.is_identity j ⦃ r => (r = true ↔ P = .infinity) ⦄ := by
  obtain ⟨_, _, hz, hrep⟩ := hj
  unfold Jacobian.is_identity
  apply spec_mono (is_zero_fe j.z hz)
  intro r hr
  subst hr
  rw [decide_eq_true_iff]
  cases P with
  | infinity => exact ⟨fun _ => rfl, fun _ => hrep⟩
  | affine x y => exact ⟨fun h => absurd h hrep.1, fun h => by cases h⟩

theorem finish_spec (h r u1 s1 z3 : FeB) (hh : Canon h) (hr : Canon r)
    (hu : Canon u1) (hs : Canon s1) :
    finish h r u1 s1 z3 ⦃ j => Canon j.x ∧ Canon j.y ∧ j.z = z3 ∧
      fe j.x = fe r ^ 2 - fe h * fe h ^ 2 - 2 * (fe u1 * fe h ^ 2) ∧
      fe j.y = fe r * (fe u1 * fe h ^ 2 - fe j.x) - fe s1 * (fe h * fe h ^ 2) ⦄ := by
  unfold finish
  step as ⟨hh', c1, e1⟩
  step as ⟨hhh, c2, e2⟩
  step as ⟨v, c3, e3⟩
  step as ⟨a, c4, e4⟩
  step as ⟨a1, c5, e5⟩
  step as ⟨a2, c6, e6⟩
  step as ⟨x3, c7, e7⟩
  step as ⟨a3, c8, e8⟩
  step as ⟨a4, c9, e9⟩
  step as ⟨a5, c10, e10⟩
  step as ⟨y3, c11, e11⟩
  refine ⟨c7, c11, ?_, ?_⟩
  · rw [e7, e5, e6, e4, e2, e3, e1]; ring
  · show fe y3 = _
    rw [e11, e9, e10, e8, e3, e2, e1]; ring

theorem identity_rep : Jacobian.IDENTITY ⦃ j => JRep j .infinity ⦄ := by
  unfold Jacobian.IDENTITY
  step with ONE_spec as ⟨o, co, _⟩
  step with ZERO_spec as ⟨z, cz, ez⟩
  exact ⟨co, co, cz, ez⟩

/-- On the curve, two points with the same `x` have `y₂ = y₁` or `y₂ = −y₁`. -/
theorem same_x {x y1 y2 : Z} (h1 : y1 ^ 2 = x ^ 3 - 3 * x + bZ) (h2 : y2 ^ 2 = x ^ 3 - 3 * x + bZ)
    (hne : y1 ≠ y2) : y1 + y2 = 0 := by
  have : (y1 - y2) * (y1 + y2) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact h

theorem add_spec (j1 j2 : Jacobian) (P Q : Point Z) (h1 : JRep j1 P) (h2 : JRep j2 Q)
    (hP : OnK bZ P) (hQ : OnK bZ Q) :
    Jacobian.add j1 j2 ⦃ r => JRep r (addK P Q) ⦄ := by
  unfold Jacobian.add
  step with is_identity_spec j1 P h1 as ⟨b, hb⟩
  split
  · rename_i hb1
    have : P = .infinity := hb.mp hb1
    subst this
    rw [WP.spec_ok]
    exact h2
  · rename_i hb1
    step with is_identity_spec j2 Q h2 as ⟨b1, hb1'⟩
    split
    · rename_i hb2
      have : Q = .infinity := hb1'.mp hb2
      subst this
      rw [WP.spec_ok]
      cases P with
      | infinity => exact h1
      | affine x y => exact h1
    · rename_i hb2
      cases P with
      | infinity => exact absurd (hb.mpr rfl) hb1
      | affine x1 y1 =>
      cases Q with
      | infinity => exact absurd (hb1'.mpr rfl) hb2
      | affine x2 y2 =>
      obtain ⟨hx1, hy1, hz1, hz10, hX1, hY1⟩ := h1
      obtain ⟨hx2, hy2, hz2, hz20, hX2, hY2⟩ := h2
      simp only [OnK] at hP hQ
      step as ⟨z1z1, cz1, ez1⟩
      step as ⟨z2z2, cz2, ez2⟩
      step as ⟨u1, cu1, eu1⟩
      step as ⟨u2, cu2, eu2⟩
      step as ⟨a, ca, ea⟩
      step as ⟨s1, cs1, es1⟩
      step as ⟨a1, ca1, ea1⟩
      step as ⟨s2, cs2, es2⟩
      step as ⟨h, ch, eh⟩
      step as ⟨r, cr, er⟩
      set W := fe j1.z * fe j2.z with hWdef
      have hW : W ≠ 0 := mul_ne_zero hz10 hz20
      have eh' : fe h = (x2 - x1) * W ^ 2 := by
        rw [eh, eu2, eu1, hX2, hX1, ez1, ez2]; ring
      have er' : fe r = (y2 - y1) * W ^ 3 := by
        rw [er, es2, es1, ea1, ea, hY2, hY1, ez1, ez2]; ring
      have eu1' : fe u1 = x1 * W ^ 2 := by rw [eu1, hX1, ez2]; ring
      have es1' : fe s1 = y1 * W ^ 3 := by rw [es1, ea, hY1, ez2]; ring
      step with is_zero_fe h ch as ⟨b2, hb2⟩
      split
      · rename_i hb
        rw [hb2, decide_eq_true_iff, eh'] at hb
        have hx : x1 = x2 :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ hW))).symm
        step with is_zero_fe r cr as ⟨b3, hb3⟩
        split
        · rename_i hb'
          rw [hb3, decide_eq_true_iff, er'] at hb'
          have hy : y1 = y2 :=
            (sub_eq_zero.mp ((mul_eq_zero.mp hb').resolve_right (pow_ne_zero _ hW))).symm
          subst hx hy
          exact double_spec j1 (.affine x1 y1) ⟨hx1, hy1, hz1, hz10, hX1, hY1⟩ hP
        · rename_i hb'
          rw [hb3, decide_eq_true_iff, er'] at hb'
          have hy : y1 ≠ y2 := fun h => hb' (by rw [h, sub_self, zero_mul])
          subst hx
          apply spec_mono identity_rep
          intro j hj
          simp only [addK, ite_eq_left (same_x hP hQ hy)]
          exact hj
      · rename_i hb
        rw [hb2, decide_eq_true_iff, eh'] at hb
        have hx : x1 ≠ x2 := fun h => hb (by rw [h, sub_self, zero_mul])
        step as ⟨a2, ca2, ea2⟩
        step as ⟨z3, cz3, ez3⟩
        apply spec_mono (finish_spec h r u1 s1 z3 ch cr cu1 cs1)
        rintro j ⟨cx, cy, hjz, ex, ey⟩
        obtain ⟨hZ3, hadd⟩ := EccP384.Jacobian.add_ok (y1 := y1) (y2 := y2) hW hx
        have ez3' : fe j.z = W * ((x2 - x1) * W ^ 2) := by rw [hjz, ez3, ea2, eh']
        simp only [addK, ite_eq_right hx, hadd]
        refine ⟨cx, cy, by rw [hjz]; exact cz3, by rw [ez3']; exact hZ3, ?_, ?_⟩
        · rw [ex, ez3', eh', er', eu1', div_mul_cancel₀ _ (pow_ne_zero _ hZ3)]
        · rw [ey, ex, ez3', eh', er', eu1', es1', div_mul_cancel₀ _ (pow_ne_zero _ hZ3)]

theorem add_affine_spec (j : Jacobian) (q : Affine) (P : Point Z) (hj : JRep j P)
    (hqx : Canon q.x) (hqy : Canon q.y) (hP : OnK bZ P) (hQ : OnK bZ (.affine (fe q.x) (fe q.y))) :
    Jacobian.add_affine j q ⦃ r => JRep r (addK P (.affine (fe q.x) (fe q.y))) ⦄ := by
  unfold Jacobian.add_affine
  step with is_identity_spec j P hj as ⟨b, hb⟩
  split
  · rename_i hb1
    have : P = .infinity := hb.mp hb1
    subst this
    unfold Affine.jacobian
    step with ONE_spec as ⟨o, co, eo⟩
    refine ⟨hqx, hqy, co, ?_, ?_, ?_⟩ <;> simp [eo]
  · rename_i hb1
    cases P with
    | infinity => exact absurd (hb.mpr rfl) hb1
    | affine x1 y1 =>
    obtain ⟨hx1, hy1, hz1, hz10, hX1, hY1⟩ := hj
    simp only [OnK] at hP hQ
    set x2 := fe q.x
    set y2 := fe q.y
    step as ⟨z1z1, cz1, ez1⟩
    step as ⟨u2, cu2, eu2⟩
    step as ⟨a, ca, ea⟩
    step as ⟨s2, cs2, es2⟩
    step as ⟨h, ch, eh⟩
    step as ⟨r, cr, er⟩
    set W := fe j.z with hWdef
    have eh' : fe h = (x2 - x1) * W ^ 2 := by rw [eh, eu2, hX1, ez1]; ring
    have er' : fe r = (y2 - y1) * W ^ 3 := by rw [er, es2, ea, hY1, ez1]; ring
    step with is_zero_fe h ch as ⟨b2, hb2⟩
    split
    · rename_i hb
      rw [hb2, decide_eq_true_iff, eh'] at hb
      have hx : x1 = x2 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right (pow_ne_zero _ hz10))).symm
      step with is_zero_fe r cr as ⟨b3, hb3⟩
      split
      · rename_i hb'
        rw [hb3, decide_eq_true_iff, er'] at hb'
        have hy : y1 = y2 :=
          (sub_eq_zero.mp ((mul_eq_zero.mp hb').resolve_right (pow_ne_zero _ hz10))).symm
        rw [← hx, ← hy]
        exact double_spec j (.affine x1 y1) ⟨hx1, hy1, hz1, hz10, hX1, hY1⟩ hP
      · rename_i hb'
        rw [hb3, decide_eq_true_iff, er'] at hb'
        have hy : y1 ≠ y2 := fun h => hb' (by rw [h, sub_self, zero_mul])
        rw [← hx] at hQ ⊢
        apply spec_mono identity_rep
        intro j' hj'
        simp only [addK, ite_eq_left (same_x hP hQ hy)]
        exact hj'
    · rename_i hb
      rw [hb2, decide_eq_true_iff, eh'] at hb
      have hx : x1 ≠ x2 := fun h => hb (by rw [h, sub_self, zero_mul])
      step as ⟨z3, cz3, ez3⟩
      apply spec_mono (finish_spec h r j.x j.y z3 ch cr hx1 hy1)
      rintro j' ⟨cx, cy, hjz, ex, ey⟩
      obtain ⟨hZ3, hadd⟩ := EccP384.Jacobian.add_ok (y1 := y1) (y2 := y2) hz10 hx
      have ez3' : fe j'.z = W * ((x2 - x1) * W ^ 2) := by rw [hjz, ez3, eh']
      simp only [addK, ite_eq_right hx, hadd]
      refine ⟨cx, cy, by rw [hjz]; exact cz3, by rw [ez3']; exact hZ3, ?_, ?_⟩
      · rw [ex, ez3', eh', er', hX1, div_mul_cancel₀ _ (pow_ne_zero _ hZ3)]
      · rw [ey, ex, ez3', eh', er', hX1, hY1, div_mul_cancel₀ _ (pow_ne_zero _ hZ3)]

theorem neg_spec (j : Jacobian) (P : Point Z) (hj : JRep j P) :
    Jacobian.neg j ⦃ r => JRep r (negK P) ⦄ := by
  obtain ⟨hx, hy, hz, hrep⟩ := hj
  unfold Jacobian.neg
  step with base.neg_spec j.y hy as ⟨y', cy, ey⟩
  refine ⟨hx, cy, hz, ?_⟩
  cases P with
  | infinity => exact hrep
  | affine x y =>
    obtain ⟨h0, hX, hY⟩ := hrep
    exact ⟨h0, hX, by show fe y' = _; rw [ey, hY]; ring⟩

theorem affine_neg_spec (q : Affine) (hqx : Canon q.x) (hqy : Canon q.y) :
    Affine.neg q ⦃ r => Canon r.x ∧ Canon r.y ∧ fe r.x = fe q.x ∧ fe r.y = -fe q.y ⦄ := by
  unfold Affine.neg
  step with base.neg_spec q.y hqy as ⟨y', cy, ey⟩
  exact ⟨hqx, cy, ey⟩

theorem jacobian_spec (q : Affine) (hqx : Canon q.x) (hqy : Canon q.y) :
    Affine.jacobian q ⦃ r => JRep r (.affine (fe q.x) (fe q.y)) ⦄ := by
  unfold Affine.jacobian
  step with ONE_spec as ⟨o, co, eo⟩
  refine ⟨hqx, hqy, co, ?_, ?_, ?_⟩ <;> simp [eo]

/-- `x_is`: whether `P` is affine with `x = x'`, for `x'` in Montgomery form. -/
theorem x_is_spec (j : Jacobian) (P : Point Z) (hj : JRep j P) (x : FeB)
    (hx : Canon x) :
    Jacobian.x_is j x ⦃ r => (r = true ↔ ∃ y, P = .affine (fe x) y) ⦄ := by
  unfold Jacobian.x_is
  step with is_identity_spec j P hj as ⟨b, hb⟩
  split
  · rename_i hb1
    rw [hb.mp hb1, WP.spec_ok]
    simp
  · rename_i hb1
    cases P with
    | infinity => exact absurd (hb.mpr rfl) hb1
    | affine px py =>
    obtain ⟨hjx, _, hz, hz0, hX, _⟩ := hj
    step as ⟨a, ca, ea⟩
    step as ⟨a1, ca1, ea1⟩
    apply spec_mono (eq_fe a1 j.x ca1 hjx)
    intro r hr
    subst hr
    rw [decide_eq_true_iff, ea1, ea, hX]
    constructor
    · intro h
      refine ⟨py, ?_⟩
      have := mul_right_cancel₀ (pow_ne_zero 2 hz0) (by rw [← h]; ring : fe x * fe j.z ^ 2 = px * fe j.z ^ 2)
      rw [this]
    · rintro ⟨y, hy⟩
      cases hy
      ring

/-! ## Points as elements of the group -/

open EccP384.Curve (E no_root two_ne_zero')

/-- A point of the curve as an element of Mathlib's group. -/
noncomputable abbrev ιZ (P : Point Z) : E := toW bZ P

/-- The Jacobian point `j` stands for the group element `e`. -/
def JE (j : Jacobian) (e : E) : Prop := ∃ P, JRep j P ∧ OnK bZ P ∧ ιZ P = e

/-- The affine point `q` stands for the group element `e`. -/
def AE (q : Affine) (e : E) : Prop :=
  Canon q.x ∧ Canon q.y ∧ OnK bZ (.affine (fe q.x) (fe q.y)) ∧ ιZ (.affine (fe q.x) (fe q.y)) = e

theorem ιZ_add {P Q : Point Z} (hP : OnK bZ P) (hQ : OnK bZ Q) : ιZ (addK P Q) = ιZ P + ιZ Q :=
  toW_add bZ no_root two_ne_zero' hP hQ

theorem onK_add {P Q : Point Z} (hP : OnK bZ P) (hQ : OnK bZ Q) : OnK bZ (addK P Q) :=
  onK_addK bZ no_root two_ne_zero' hP hQ

theorem ιZ_eq_zero {P : Point Z} (hP : OnK bZ P) : ιZ P = 0 ↔ P = .infinity := by
  constructor
  · intro h
    exact toW_injective bZ no_root two_ne_zero' hP (trivial : OnK bZ .infinity) (by exact h)
  · rintro rfl; rfl

theorem JE.double {j : Jacobian} {e : E} (h : JE j e) :
    Jacobian.double j ⦃ r => JE r (e + e) ⦄ := by
  obtain ⟨P, hj, hP, rfl⟩ := h
  apply spec_mono (double_spec j P hj hP)
  intro r hr
  exact ⟨_, hr, onK_add hP hP, ιZ_add hP hP⟩

theorem JE.add {j1 j2 : Jacobian} {e1 e2 : E} (h1 : JE j1 e1) (h2 : JE j2 e2) :
    Jacobian.add j1 j2 ⦃ r => JE r (e1 + e2) ⦄ := by
  obtain ⟨P, hj1, hP, rfl⟩ := h1
  obtain ⟨Q, hj2, hQ, rfl⟩ := h2
  apply spec_mono (add_spec j1 j2 P Q hj1 hj2 hP hQ)
  intro r hr
  exact ⟨_, hr, onK_add hP hQ, ιZ_add hP hQ⟩

theorem JE.add_affine {j : Jacobian} {q : Affine} {e1 e2 : E} (h1 : JE j e1) (h2 : AE q e2) :
    Jacobian.add_affine j q ⦃ r => JE r (e1 + e2) ⦄ := by
  obtain ⟨P, hj, hP, rfl⟩ := h1
  obtain ⟨hqx, hqy, hQ, rfl⟩ := h2
  apply spec_mono (add_affine_spec j q P hj hqx hqy hP hQ)
  intro r hr
  exact ⟨_, hr, onK_add hP hQ, ιZ_add hP hQ⟩

theorem JE.neg {j : Jacobian} {e : E} (h : JE j e) : Jacobian.neg j ⦃ r => JE r (-e) ⦄ := by
  obtain ⟨P, hj, hP, rfl⟩ := h
  apply spec_mono (neg_spec j P hj)
  intro r hr
  exact ⟨_, hr, onK_neg bZ hP, toW_neg bZ no_root two_ne_zero' hP⟩

theorem AE.neg {q : Affine} {e : E} (h : AE q e) : Affine.neg q ⦃ r => AE r (-e) ⦄ := by
  obtain ⟨hqx, hqy, hQ, rfl⟩ := h
  apply spec_mono (affine_neg_spec q hqx hqy)
  rintro r ⟨cx, cy, ex, ey⟩
  have : Point.affine (fe r.x) (fe r.y) = negK (.affine (fe q.x) (fe q.y)) := by
    rw [ex, ey]; rfl
  refine ⟨cx, cy, ?_, ?_⟩
  · rw [this]; exact onK_neg bZ hQ
  · rw [this]; exact toW_neg bZ no_root two_ne_zero' hQ

theorem JE.is_identity {j : Jacobian} {e : E} (h : JE j e) :
    Jacobian.is_identity j ⦃ r => (r = true ↔ e = 0) ⦄ := by
  obtain ⟨P, hj, hP, rfl⟩ := h
  apply spec_mono (is_identity_spec j P hj)
  intro r hr
  rw [hr, ιZ_eq_zero hP]

theorem AE.jacobian {q : Affine} {e : E} (h : AE q e) : Affine.jacobian q ⦃ r => JE r e ⦄ := by
  obtain ⟨hqx, hqy, hQ, rfl⟩ := h
  apply spec_mono (jacobian_spec q hqx hqy)
  intro r hr
  exact ⟨_, hr, hQ, rfl⟩

theorem JE.identity : Jacobian.IDENTITY ⦃ j => JE j 0 ⦄ :=
  spec_mono identity_rep fun _ h => ⟨_, h, trivial, rfl⟩

end ecc_p384.vartime.point
