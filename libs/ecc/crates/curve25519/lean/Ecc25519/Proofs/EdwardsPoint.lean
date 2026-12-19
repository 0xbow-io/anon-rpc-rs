/-
Edwards25519's point formulas in `src/edwards.rs` on the 64-bit backend against the affine
addition law of SP 800-186 Appendix A.1.3 with `a = −1` over `F = ZMod p`: extended coordinates
`(X : Y : Z : T)` with `x = X/Z`, `y = Y/Z` and `T = XY/Z` (Hisil, Wong, Carter and Dawson,
"Twisted Edwards curves revisited", §3), the completed form `(E F : G H : F G : E H)`, addition
(`add-2008-hwcd-3`), doubling (`dbl-2008-hwcd`) and negation. The law is complete
(`CurveEdwards.complete_add`), so the formulas hold for every pair of points on the curve.
-/
import Ecc25519.Proofs.EdwardsField

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

abbrev Pt := EdwardsPoint F

theorem sqrt_neg_one : ∃ i : F, i ^ 2 = -1 := ⟨_, sqrtM1_sq⟩

/-- `q` holds the curve point `P` in projective coordinates `(X : Y : Z)`. -/
def ProjRepr (q : edwards.EdwardsPoint) (P : Pt) : Prop :=
  OnE dE P ∧ ∃ Z : F, Z ≠ 0 ∧ Elem q.x (P.x * Z) ∧ Elem q.y (P.y * Z) ∧ Elem q.z Z

/-- `q` holds the curve point `P` in extended coordinates `(X : Y : Z : T)`, `T = XY/Z`. -/
def PtRepr (q : edwards.EdwardsPoint) (P : Pt) : Prop :=
  OnE dE P ∧ ∃ Z : F, Z ≠ 0 ∧ Elem q.x (P.x * Z) ∧ Elem q.y (P.y * Z) ∧ Elem q.z Z ∧
    Elem q.t (P.x * P.y * Z)

theorem PtRepr.proj {q : edwards.EdwardsPoint} {P : Pt} (h : PtRepr q P) : ProjRepr q P := by
  obtain ⟨hP, Z, hZ, hx, hy, hz, -⟩ := h
  exact ⟨hP, Z, hZ, hx, hy, hz⟩

/-- `c` holds `P` in completed form: `x = E/G` and `y = H/F`. -/
def CRepr (c : edwards.Completed) (P : Pt) : Prop :=
  OnE dE P ∧ ∃ e f g h : F, LooseElem c.e e ∧ LooseElem c.f f ∧ LooseElem c.g g ∧
    LooseElem c.h h ∧ g ≠ 0 ∧ f ≠ 0 ∧ e = P.x * g ∧ h = P.y * f

theorem d2_spec : edwards.D2 ⦃ r => Elem r (2 * dE) ⦄ := by
  unfold edwards.D2
  apply WP.spec_mono (fe_from_bytes_spec _)
  rintro r ⟨hb, hr⟩
  refine ⟨bounded_carried hb, ?_⟩
  unfold Ecc25519.Repr at hr ⊢
  rw [hr]
  have e : leNat (Array.make 32#usize [
      89#u8, 241#u8, 178#u8, 38#u8, 148#u8, 155#u8, 214#u8, 235#u8, 86#u8,
      177#u8, 131#u8, 130#u8, 154#u8, 20#u8, 224#u8, 0#u8, 48#u8, 209#u8,
      243#u8, 238#u8, 242#u8, 128#u8, 142#u8, 25#u8, 231#u8, 252#u8, 223#u8,
      86#u8, 220#u8, 217#u8, 6#u8, 36#u8] (by simp)) % 2 ^ 255 = 2 * Ecc.Spec.Ed25519.d - p := by
    decide +kernel
  rw [e, Nat.cast_sub (by unfold p Ecc.Spec.Ed25519.d; norm_num), ZMod.natCast_self, sub_zero,
    Nat.cast_mul, Nat.cast_ofNat]
  rfl

theorem new_spec {aa bb cc dd : field.FieldElement} {A B C D : F} (ha : Elem aa A)
    (hb : Elem bb B) (hc : Elem cc C) (hd : Elem dd D) :
    edwards.Completed.new aa bb cc dd ⦃ c => LooseElem c.e (B - A) ∧ LooseElem c.f (D - C) ∧
      LooseElem c.g (D + C) ∧ LooseElem c.h (B + A) ⦄ := by
  unfold edwards.Completed.new
  step with sub_for_mul hb ha as ⟨s, hs⟩
  step with sub_for_mul hd hc as ⟨s1, hs1⟩
  step with add_for_mul hd hc as ⟨s2, hs2⟩
  step with add_for_mul hb ha as ⟨s3, hs3⟩
  exact ⟨hs, hs1, hs2, hs3⟩

theorem extended_spec {c : edwards.Completed} {P : Pt} (h : CRepr c P) :
    edwards.Completed.extended c ⦃ r => PtRepr r P ⦄ := by
  obtain ⟨hP, e, f, g, hh, he, hf, hg, hhh, hg0, hf0, rfl, rfl⟩ := h
  unfold edwards.Completed.extended
  step with sum_mul_sum he hf as ⟨X, hX⟩
  step with sum_mul_sum hg hhh as ⟨Y, hY⟩
  step with sum_mul_sum hg hf as ⟨Z, hZ⟩
  step with sum_mul_sum hhh he as ⟨T, hT⟩
  refine ⟨hP, g * f, mul_ne_zero hg0 hf0, ?_, ?_, hZ, ?_⟩
  · convert hX using 1; ring
  · convert hY using 1; ring
  · convert hT using 1; ring

theorem add_math (P Q : Pt) (hP : OnE dE P) (hQ : OnE dE Q) {Z1 Z2 : F} (h1 : Z1 ≠ 0)
    (h2 : Z2 ≠ 0) :
    Z1 * Z2 + Z1 * Z2 + P.x * P.y * Z1 * (2 * dE) * (Q.x * Q.y * Z2) ≠ 0 ∧
    Z1 * Z2 + Z1 * Z2 - P.x * P.y * Z1 * (2 * dE) * (Q.x * Q.y * Z2) ≠ 0 ∧
    (P.y * Z1 + P.x * Z1) * (Q.y * Z2 + Q.x * Z2) - (P.y * Z1 - P.x * Z1) * (Q.y * Z2 - Q.x * Z2)
      = (addE dE P Q).x * (Z1 * Z2 + Z1 * Z2 + P.x * P.y * Z1 * (2 * dE) * (Q.x * Q.y * Z2)) ∧
    (P.y * Z1 + P.x * Z1) * (Q.y * Z2 + Q.x * Z2) + (P.y * Z1 - P.x * Z1) * (Q.y * Z2 - Q.x * Z2)
      = (addE dE P Q).y * (Z1 * Z2 + Z1 * Z2 - P.x * P.y * Z1 * (2 * dE) * (Q.x * Q.y * Z2)) := by
  have hp := complete_add dE_not_sq sqrt_neg_one two_ne_zero_F hP hQ
  have hm := complete_sub dE_not_sq sqrt_neg_one two_ne_zero_F hP hQ
  have hz : 2 * Z1 * Z2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero_F h1) h2
  have eg : Z1 * Z2 + Z1 * Z2 + P.x * P.y * Z1 * (2 * dE) * (Q.x * Q.y * Z2)
      = 2 * Z1 * Z2 * (1 + dE * P.x * Q.x * P.y * Q.y) := by ring
  have ef : Z1 * Z2 + Z1 * Z2 - P.x * P.y * Z1 * (2 * dE) * (Q.x * Q.y * Z2)
      = 2 * Z1 * Z2 * (1 - dE * P.x * Q.x * P.y * Q.y) := by ring
  rw [eg, ef]
  refine ⟨mul_ne_zero hz hp, mul_ne_zero hz hm, ?_, ?_⟩
  · unfold addE
    simp only
    rw [div_mul_eq_mul_div, eq_div_iff hp]
    ring
  · unfold addE
    simp only
    rw [div_mul_eq_mul_div, eq_div_iff hm]
    ring

theorem add_spec {a b : edwards.EdwardsPoint} {P Q : Pt} (ha : PtRepr a P) (hb : PtRepr b Q) :
    edwards.EdwardsPoint.add a b ⦃ r => PtRepr r (addE dE P Q) ⦄ := by
  obtain ⟨hP, Z1, hz1, hx1, hy1, hzz1, ht1⟩ := ha
  obtain ⟨hQ, Z2, hz2, hx2, hy2, hzz2, ht2⟩ := hb
  unfold edwards.EdwardsPoint.add
  step with sub_for_mul hy1 hx1 as ⟨s, hs⟩
  step with sub_for_mul hy2 hx2 as ⟨s1, hs1⟩
  step with sum_mul_sum hs hs1 as ⟨aa, haa⟩
  step with add_for_mul hy1 hx1 as ⟨s2, hs2⟩
  step with add_for_mul hy2 hx2 as ⟨s3, hs3⟩
  step with sum_mul_sum hs2 hs3 as ⟨bb, hbb⟩
  step with d2_spec as ⟨d2, hd2⟩
  step with fe_mul ht1 hd2 as ⟨fe1, hfe1⟩
  step with fe_mul hfe1 ht2 as ⟨cc, hcc⟩
  step with fe_mul hzz1 hzz2 as ⟨zz, hzz⟩
  step with fe_add hzz hzz as ⟨dd, hdd⟩
  step with new_spec haa hbb hcc hdd as ⟨c, he, hf, hg, hh⟩
  apply extended_spec
  obtain ⟨g0, f0, ex, ey⟩ := add_math P Q hP hQ hz1 hz2
  exact ⟨onE_add dE_not_sq sqrt_neg_one two_ne_zero_F hP hQ, _, _, _, _, he, hf, hg, hh, g0,
    f0, ex, ey⟩

theorem double_math (P : Pt) (hP : OnE dE P) {Z : F} (hZ : Z ≠ 0) :
    P.y * Z * (P.y * Z) - P.x * Z * (P.x * Z) ≠ 0 ∧
    Z * Z + Z * Z - (P.y * Z * (P.y * Z) - P.x * Z * (P.x * Z)) ≠ 0 ∧
    (P.x * Z + P.y * Z) * (P.x * Z + P.y * Z) - (P.x * Z * (P.x * Z) + P.y * Z * (P.y * Z))
      = (addE dE P P).x * (P.y * Z * (P.y * Z) - P.x * Z * (P.x * Z)) ∧
    P.x * Z * (P.x * Z) + P.y * Z * (P.y * Z)
      = (addE dE P P).y * (Z * Z + Z * Z - (P.y * Z * (P.y * Z) - P.x * Z * (P.x * Z))) := by
  have hp := complete_add dE_not_sq sqrt_neg_one two_ne_zero_F hP hP
  have hm := complete_sub dE_not_sq sqrt_neg_one two_ne_zero_F hP hP
  unfold OnE at hP
  have hz2 : Z * Z ≠ 0 := mul_ne_zero hZ hZ
  have eg : P.y * Z * (P.y * Z) - P.x * Z * (P.x * Z)
      = Z * Z * (1 + dE * P.x * P.x * P.y * P.y) := by linear_combination Z ^ 2 * hP
  have ef : Z * Z + Z * Z - (P.y * Z * (P.y * Z) - P.x * Z * (P.x * Z))
      = Z * Z * (1 - dE * P.x * P.x * P.y * P.y) := by linear_combination -(Z ^ 2) * hP
  rw [ef, eg]
  refine ⟨mul_ne_zero hz2 hp, mul_ne_zero hz2 hm, ?_, ?_⟩
  · unfold addE
    simp only
    rw [div_mul_eq_mul_div, eq_div_iff hp]
    ring
  · unfold addE
    simp only
    rw [div_mul_eq_mul_div, eq_div_iff hm]
    ring

theorem double_completed_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.double_completed a ⦃ c => CRepr c (addE dE P P) ⦄ := by
  obtain ⟨hP, Z, hZ, hx, hy, hz⟩ := ha
  unfold edwards.EdwardsPoint.double_completed
  step with fe_square hx as ⟨aa, haa⟩
  step with fe_square hy as ⟨bb, hbb⟩
  step with fe_square hz as ⟨zz, hzz⟩
  step with fe_add hzz hzz as ⟨cc, hcc⟩
  step with fe_add haa hbb as ⟨hh, hhh⟩
  step with add_for_mul hx hy as ⟨s, hs⟩
  step with sum_square hs as ⟨fe, hfe⟩
  step with sub_for_mul hfe hhh as ⟨ee, hee⟩
  step with fe_sub hbb haa as ⟨gg, hgg⟩
  step with sub_for_mul hcc hgg as ⟨ff, hff⟩
  step with sum_of hgg as ⟨s1, hs1⟩
  step with sum_of hhh as ⟨s2, hs2⟩
  obtain ⟨g0, f0, ex, ey⟩ := double_math P hP hZ
  exact ⟨onE_add dE_not_sq sqrt_neg_one two_ne_zero_F hP hP, _, _, _, _, hee, hff, hs1, hs2,
    g0, f0, ex, ey⟩

theorem double_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.double a ⦃ r => PtRepr r (addE dE P P) ⦄ := by
  unfold edwards.EdwardsPoint.double
  step with double_completed_spec ha as ⟨c, hc⟩
  exact extended_spec hc

theorem neg_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P) :
    edwards.EdwardsPoint.neg a ⦃ r => PtRepr r (negE P) ⦄ := by
  obtain ⟨hP, Z, hZ, hx, hy, hz, ht⟩ := ha
  unfold edwards.EdwardsPoint.neg
  step with fe_neg hx as ⟨fx, hfx⟩
  step with fe_neg ht as ⟨ft, hft⟩
  refine ⟨onE_neg hP, Z, hZ, ?_, hy, hz, ?_⟩
  · convert hfx using 1; simp [negE]
  · convert hft using 1; simp [negE]

end ecc_25519
