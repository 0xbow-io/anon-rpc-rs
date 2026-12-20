/-
`src/point.rs` against the specification's group law.

A `ProjectivePoint` stands for a point `P` of the specification's curve when its coordinates stand
for field values `(X : Y : Z)` that stand for `P` (`PointRepr`: `Curve.ProjOk`). The theorems
here follow the extracted code operation by operation to the formulas of `EccK256.Proofs.Group`
(`*_coords`), then use `EccK256.Proofs.Curve` for the group law: `add`, `add_affine` and `double`
return a point standing for the specification's `Curve.add` of the points their operands stand
for, whenever those are on the curve.
-/
import EccK256.Proofs.BaseField
import EccField.Proofs.Choice
import EccK256.Proofs.Curve

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

/-- `point.rs`'s `B` is the curve's `b`. -/
theorem B_spec : point.B ⦃ x => ReprB x Secp256k1.curve.bF ⦄ := by
  have hval : _root_.ecc_field.val (Array.make 4#usize [7#u64, 0#u64, 0#u64, 0#u64]) =
      Secp256k1.b := by decide +kernel
  unfold point.B
  apply spec_mono (fromConstB _ (by rw [hval]; decide))
  intro x hx
  rw [hval] at hx
  exact hx

/-- `mul_small 3`, `mul_small B3` and `mul_small 8` multiply by the formulas' constants. -/
theorem mul3 (x : FeB) (a : Secp256k1.curve.F) (hx : ReprB x a) :
    base_field.FieldElement.mul_small x 3#u16 ⦃ z => ReprB z (c3 * a) ⦄ := by
  have h : c3 = Fp.ofNat (3#u16 : Std.U16).val := by unfold c3; rfl
  rw [h]
  exact mul_smallB x a 3#u16 (by decide) hx

theorem mulb3 (x : FeB) (a : Secp256k1.curve.F) (hx : ReprB x a) :
    base_field.FieldElement.mul_small x point.B3 ⦃ z => ReprB z (b3 * a) ⦄ := by
  have h : b3 = Fp.ofNat (21#u16 : Std.U16).val := by unfold b3; rfl
  have h' : point.B3 = 21#u16 := by unfold point.B3; rfl
  rw [h, h']
  exact mul_smallB x a 21#u16 (by decide) hx

theorem mul8 (x : FeB) (a : Secp256k1.curve.F) (hx : ReprB x a) :
    base_field.FieldElement.mul_small x 8#u16 ⦃ z => ReprB z (c8 * a) ⦄ := by
  have h : c8 = Fp.ofNat (8#u16 : Std.U16).val := by unfold c8; rfl
  rw [h]
  exact mul_smallB x a 8#u16 (by decide) hx

/-! ## The formulas, step by step -/

/-- A projective point's coordinates stand for the triple `e`. -/
def ReprP (r : point.ProjectivePoint) (e : Secp256k1.Fp × Secp256k1.Fp × Secp256k1.Fp) : Prop :=
  ReprB r.x e.1 ∧ ReprB r.y e.2.1 ∧ ReprB r.z e.2.2

theorem add_tail_coords {t0 t1 t2 t3 t4 y3 : FeB} {a0 a1 a2 a3 a4 ay : Secp256k1.Fp}
    (h0 : ReprB t0 a0) (h1 : ReprB t1 a1) (h2 : ReprB t2 a2) (h3 : ReprB t3 a3)
    (h4 : ReprB t4 a4) (hy : ReprB y3 ay) :
    point.ProjectivePoint.add_tail t0 t1 t2 t3 t4 y3
      ⦃ r => ReprP r (rcbTail c3 b3 a0 a1 a2 a3 a4 ay) ⦄ := by
  unfold point.ProjectivePoint.add_tail
  step with mul3 _ _ h0 as ⟨t01, ht01⟩
  step with mulb3 _ _ h2 as ⟨t21, ht21⟩
  step with addU _ _ _ _ h1 ht21 as ⟨z3, hz3⟩
  step with subU _ _ _ _ h1 ht21 as ⟨t11, ht11⟩
  step with mulb3 _ _ hy as ⟨y31, hy31⟩
  step with mul_spec _ _ _ _ h4 hy31 as ⟨x3, hx3⟩
  step with mulUB _ _ _ _ ht11 h3 as ⟨t22, ht22⟩
  step with subB _ _ _ _ ht22 hx3 as ⟨x31, hx31⟩
  step with mul_spec _ _ _ _ hy31 ht01 as ⟨y32, hy32⟩
  step with mulUU _ _ _ _ ht11 hz3 as ⟨t12, ht12⟩
  step with addB _ _ _ _ ht12 hy32 as ⟨y33, hy33⟩
  step with mul_spec _ _ _ _ ht01 h3 as ⟨t02, ht02⟩
  step with mulUB _ _ _ _ hz3 h4 as ⟨z31, hz31⟩
  step with addB _ _ _ _ hz31 ht02 as ⟨z32, hz32⟩
  exact ⟨hx31, hy33, hz32⟩

theorem add_coords {p q : point.ProjectivePoint} {e f : Secp256k1.Fp × Secp256k1.Fp × Secp256k1.Fp}
    (hp : ReprP p e) (hq : ReprP q f) :
    point.ProjectivePoint.add p q
      ⦃ r => ReprP r (rcbAdd c3 b3 e.1 e.2.1 e.2.2 f.1 f.2.1 f.2.2) ⦄ := by
  obtain ⟨hx1, hy1, hz1⟩ := hp
  obtain ⟨hx2, hy2, hz2⟩ := hq
  unfold point.ProjectivePoint.add
  step with mul_spec _ _ _ _ hx1 hx2 as ⟨t0, ht0⟩
  step with mul_spec _ _ _ _ hy1 hy2 as ⟨t1, ht1⟩
  step with mul_spec _ _ _ _ hz1 hz2 as ⟨t2, ht2⟩
  step with addU _ _ _ _ hx1 hy1 as ⟨t3, ht3⟩
  step with addU _ _ _ _ hx2 hy2 as ⟨t4, ht4⟩
  step with mulUU _ _ _ _ ht3 ht4 as ⟨t31, ht31⟩
  step with addB _ _ _ _ ht0 ht1 as ⟨t41, ht41⟩
  step with subB _ _ _ _ ht31 ht41 as ⟨t32, ht32⟩
  step with addU _ _ _ _ hy1 hz1 as ⟨t42, ht42⟩
  step with addU _ _ _ _ hy2 hz2 as ⟨x3, hx3⟩
  step with mulUU _ _ _ _ ht42 hx3 as ⟨t43, ht43⟩
  step with addB _ _ _ _ ht1 ht2 as ⟨x31, hx31⟩
  step with subB _ _ _ _ ht43 hx31 as ⟨t44, ht44⟩
  step with addU _ _ _ _ hx1 hz1 as ⟨x32, hx32⟩
  step with addU _ _ _ _ hx2 hz2 as ⟨y3, hy3⟩
  step with mulUU _ _ _ _ hx32 hy3 as ⟨x33, hx33⟩
  step with addB _ _ _ _ ht0 ht2 as ⟨y31, hy31⟩
  step with subB _ _ _ _ hx33 hy31 as ⟨y32, hy32⟩
  exact add_tail_coords ht0 ht1 ht2 ht32 ht44 hy32

theorem add_affine_coords {p : point.ProjectivePoint} {x2 y2 : FeB}
    {e : Secp256k1.Fp × Secp256k1.Fp × Secp256k1.Fp} {a b : Secp256k1.Fp} (hp : ReprP p e)
    (hx2 : ReprB x2 a) (hy2 : ReprB y2 b) :
    point.ProjectivePoint.add_affine p x2 y2
      ⦃ r => ReprP r (rcbAddAffine c3 b3 e.1 e.2.1 e.2.2 a b) ⦄ := by
  obtain ⟨hx1, hy1, hz1⟩ := hp
  unfold point.ProjectivePoint.add_affine
  step with mul_spec _ _ _ _ hx1 hx2 as ⟨t0, ht0⟩
  step with mul_spec _ _ _ _ hy1 hy2 as ⟨t1, ht1⟩
  step with addU _ _ _ _ hx2 hy2 as ⟨t3, ht3⟩
  step with addU _ _ _ _ hx1 hy1 as ⟨t4, ht4⟩
  step with mulUU _ _ _ _ ht3 ht4 as ⟨t31, ht31⟩
  step with addB _ _ _ _ ht0 ht1 as ⟨t41, ht41⟩
  step with subB _ _ _ _ ht31 ht41 as ⟨t32, ht32⟩
  step with mul_spec _ _ _ _ hy2 hz1 as ⟨t42, ht42⟩
  step with addB _ _ _ _ ht42 hy1 as ⟨t43, ht43⟩
  step with mul_spec _ _ _ _ hx2 hz1 as ⟨y3, hy3⟩
  step with addB _ _ _ _ hy3 hx1 as ⟨y31, hy31⟩
  exact add_tail_coords ht0 ht1 hz1 ht32 ht43 hy31

theorem double_coords {p : point.ProjectivePoint} {e : Secp256k1.Fp × Secp256k1.Fp × Secp256k1.Fp}
    (hp : ReprP p e) :
    point.ProjectivePoint.double p
      ⦃ r => ReprP r (rcbDouble c8 c3 b3 e.1 e.2.1 e.2.2) ⦄ := by
  obtain ⟨hx, hy, hz⟩ := hp
  unfold point.ProjectivePoint.double
  step with square_spec _ _ hy as ⟨t0, ht0⟩
  step with mul8 _ _ ht0 as ⟨z3, hz3⟩
  step with mul_spec _ _ _ _ hy hz as ⟨t1, ht1⟩
  step with square_spec _ _ hz as ⟨t2, ht2⟩
  step with mulb3 _ _ ht2 as ⟨t21, ht21⟩
  step with mul_spec _ _ _ _ ht21 hz3 as ⟨x3, hx3⟩
  step with addU _ _ _ _ ht0 ht21 as ⟨y3, hy3⟩
  step with mul_spec _ _ _ _ ht1 hz3 as ⟨z31, hz31⟩
  step with mul3 _ _ ht21 as ⟨t22, ht22⟩
  step with subU _ _ _ _ ht0 ht22 as ⟨t01, ht01⟩
  step with mulUU _ _ _ _ ht01 hy3 as ⟨y31, hy31⟩
  step with addB _ _ _ _ hx3 hy31 as ⟨y32, hy32⟩
  step with mul_spec _ _ _ _ hx hy as ⟨t11, ht11⟩
  step with mulUB _ _ _ _ ht01 ht11 as ⟨x31, hx31⟩
  step with addB _ _ _ _ hx31 hx31 as ⟨x32, hx32⟩
  exact ⟨hx32, hy32, hz31⟩

/-! ## Against the group law -/

/-- The extracted point stands for `P`. -/
def PointRepr (r : point.ProjectivePoint) (P : Point Secp256k1.curve.F) : Prop :=
  ∃ e : Secp256k1.Fp × Secp256k1.Fp × Secp256k1.Fp, ReprP r e ∧ ProjOk e.1 e.2.1 e.2.2 P

/-- **`ProjectivePoint::add` is the specification's addition** of points on the curve. -/
theorem add_spec {p q : point.ProjectivePoint} {P Q : Point Secp256k1.curve.F}
    (hp : PointRepr p P) (hq : PointRepr q Q) (hP : Secp256k1.curve.onCurve P = true)
    (hQ : Secp256k1.curve.onCurve Q = true) :
    point.ProjectivePoint.add p q ⦃ r => PointRepr r (Secp256k1.curve.add P Q) ⦄ := by
  obtain ⟨e, hpe, he⟩ := hp
  obtain ⟨f, hqf, hf⟩ := hq
  apply spec_mono (add_coords hpe hqf)
  intro r hr
  exact ⟨_, hr, add_ok hP hQ he hf⟩

/-- **`ProjectivePoint::add_affine` is the specification's addition** with an affine point. -/
theorem add_affine_spec {p : point.ProjectivePoint} {x2 y2 : FeB} {P : Point Secp256k1.curve.F}
    {a b : Secp256k1.curve.F} (hp : PointRepr p P) (hx2 : ReprB x2 a) (hy2 : ReprB y2 b)
    (hP : Secp256k1.curve.onCurve P = true) (hQ : Secp256k1.curve.onCurve (.affine a b) = true) :
    point.ProjectivePoint.add_affine p x2 y2
      ⦃ r => PointRepr r (Secp256k1.curve.add P (.affine a b)) ⦄ := by
  obtain ⟨e, hpe, he⟩ := hp
  apply spec_mono (add_affine_coords hpe hx2 hy2)
  intro r hr
  exact ⟨_, hr, add_affine_ok hP hQ he⟩

/-- **`ProjectivePoint::double` is the specification's doubling.** -/
theorem double_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F} (hp : PointRepr p P)
    (hP : Secp256k1.curve.onCurve P = true) :
    point.ProjectivePoint.double p ⦃ r => PointRepr r (Secp256k1.curve.add P P) ⦄ := by
  obtain ⟨e, hpe, he⟩ := hp
  apply spec_mono (double_coords hpe)
  intro r hr
  exact ⟨_, hr, double_ok hP he⟩

/-- `IDENTITY = (0 : 1 : 0)` stands for `O`. -/
theorem identity_spec : PointRepr point.ProjectivePoint.IDENTITY .infinity := by
  unfold point.ProjectivePoint.IDENTITY
  refine ⟨(0, 1, 0), ⟨zeroB, oneB, zeroB⟩, ?_⟩
  refine ⟨toZ_zero, ?_, toZ_zero⟩
  show toZ (Fp.ofNat 1 : Secp256k1.curve.F) ≠ 0
  rw [toZ_ofNat, Nat.cast_one]
  exact one_ne_zero

/-- `from_affine (x, y) = (x : y : 1)` stands for `(x, y)`. -/
theorem from_affine_spec {x y : FeB} {a b : Secp256k1.curve.F} (hx : ReprB x a) (hy : ReprB y b) :
    point.ProjectivePoint.from_affine x y ⦃ r => PointRepr r (.affine a b) ⦄ := by
  unfold point.ProjectivePoint.from_affine
  rw [WP.spec_ok]
  refine ⟨(a, b, 1), ⟨hx, hy, oneB⟩, ?_⟩
  have h1 : toZ (1 : Secp256k1.Fp) = 1 := by
    show toZ (Fp.ofNat 1 : Secp256k1.curve.F) = 1
    rw [toZ_ofNat, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · show toZ (1 : Secp256k1.Fp) ≠ 0
    rw [h1]; exact one_ne_zero
  · show toZ a = toZ a * toZ (1 : Secp256k1.Fp)
    rw [h1, mul_one]
  · show toZ b = toZ b * toZ (1 : Secp256k1.Fp)
    rw [h1, mul_one]

/-- `GX` is the base point's x-coordinate. -/
theorem GX_spec : point.GX ⦃ x => ReprB x (Fp.ofNat Secp256k1.gx) ⦄ := by
  have hval : _root_.ecc_field.val (Array.make 4#usize [
      6481385041966929816#u64, 188021827762530521#u64,
      6170039885052185351#u64, 8772561819708210092#u64]) = Secp256k1.gx := by decide +kernel
  unfold point.GX
  apply spec_mono (fromConstB _ (by rw [hval]; decide))
  intro x hx
  rwa [hval] at hx

/-- `GY` is the base point's y-coordinate. -/
theorem GY_spec : point.GY ⦃ y => ReprB y (Fp.ofNat Secp256k1.gy) ⦄ := by
  have hval : _root_.ecc_field.val (Array.make 4#usize [
      11261198710074299576#u64, 18237243440184513561#u64,
      6747795201694173352#u64, 5204712524664259685#u64]) = Secp256k1.gy := by decide +kernel
  unfold point.GY
  apply spec_mono (fromConstB _ (by rw [hval]; decide))
  intro x hx
  rwa [hval] at hx

/-- **`ProjectivePoint::GENERATOR` is the base point `G`.** -/
theorem generator_spec : point.ProjectivePoint.GENERATOR ⦃ r => PointRepr r Secp256k1.curve.g ⦄ := by
  unfold point.ProjectivePoint.GENERATOR
  step with GX_spec as ⟨x, hx⟩
  step with GY_spec as ⟨y, hy⟩
  exact from_affine_spec hx hy

/-- Coordinates with `Y` negated stand for `−P`. -/
theorem projOk_neg {e : Secp256k1.Fp × Secp256k1.Fp × Secp256k1.Fp} {P : Point Secp256k1.curve.F}
    (he : ProjOk e.1 e.2.1 e.2.2 P) : ProjOk e.1 (-e.2.1) e.2.2 (Secp256k1.curve.neg P) := by
  unfold ProjOk at he ⊢
  rw [mapP_neg]
  cases P with
  | infinity =>
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨h1, ?_, h3⟩
    show toZ (-e.2.1) ≠ 0
    erw [EccK256.Curve.toZ_neg]
    exact neg_ne_zero.mpr h2
  | affine x y =>
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨h1, h2, ?_⟩
    show toZ (-e.2.1) = -toZ y * toZ e.2.2
    erw [EccK256.Curve.toZ_neg, h3]
    ring

/-- **`ProjectivePoint::neg` is the specification's negation.** -/
theorem neg_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F} (hp : PointRepr p P) :
    point.ProjectivePoint.neg p ⦃ r => PointRepr r (Secp256k1.curve.neg P) ⦄ := by
  unfold point.ProjectivePoint.neg
  obtain ⟨e, ⟨hx, hy, hz⟩, he⟩ := hp
  step with negB _ _ hy as ⟨n, hn⟩
  exact ⟨(e.1, -e.2.1, e.2.2), ⟨hx, hn, hz⟩, projOk_neg he⟩

/-- **`ProjectivePoint::ct_eq` is a mask, set exactly for equal points.** -/
theorem ct_eq_spec {p q : point.ProjectivePoint} {P Q : Point Secp256k1.curve.F}
    (hp : PointRepr p P) (hq : PointRepr q Q) :
    point.ProjectivePoint.ct_eq p q
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ P = Q) ⦄ := by
  obtain ⟨e, ⟨hx1, hy1, hz1⟩, he⟩ := hp
  obtain ⟨f, ⟨hx2, hy2, hz2⟩, hf⟩ := hq
  unfold point.ProjectivePoint.ct_eq
  step with mul_spec _ _ _ _ hx1 hz2 as ⟨a, ha⟩
  step with mul_spec _ _ _ _ hx2 hz1 as ⟨b, hb⟩
  step with ct_eqB _ _ _ _ ha hb as ⟨cx, hcx, hcx'⟩
  step with mul_spec _ _ _ _ hy1 hz2 as ⟨a', ha'⟩
  step with mul_spec _ _ _ _ hy2 hz1 as ⟨b', hb'⟩
  step with ct_eqB _ _ _ _ ha' hb' as ⟨cy, hcy, hcy'⟩
  apply spec_mono (_root_.ecc_field.choice_and_spec cx cy hcx hcy)
  rintro c ⟨hc, hiff⟩
  have hz (a b c d : Secp256k1.curve.F) : a * b = c * d ↔ toZ a * toZ b = toZ c * toZ d := by
    rw [← toZ_mul, ← toZ_mul, toZ_eq_iff]
  refine ⟨hc, hiff.trans ((and_congr (hcx'.trans (hz _ _ _ _)) (hcy'.trans (hz _ _ _ _))).trans
    ?_)⟩
  unfold ProjOk at he hf
  cases P with
  | infinity =>
    obtain ⟨h1, h2, h3⟩ := he
    cases Q with
    | infinity => obtain ⟨g1, g2, g3⟩ := hf; simp [h1, h3, g1, g3]
    | affine x y =>
      obtain ⟨g1, g2, g3⟩ := hf
      simp only [h1, h3, mul_zero, zero_mul, mul_eq_zero, true_and, reduceCtorEq, iff_false]
      exact fun h => h.elim h2 g1
  | affine x y =>
    obtain ⟨h1, h2, h3⟩ := he
    cases Q with
    | infinity =>
      obtain ⟨g1, g2, g3⟩ := hf
      simp only [g1, g3, mul_zero, zero_mul, zero_eq_mul, true_and, reduceCtorEq, iff_false]
      exact fun h => h.elim g2 h1
    | affine x' y' =>
      obtain ⟨g1, g2, g3⟩ := hf
      rw [Point.affine.injEq, ← toZ_eq_iff, ← toZ_eq_iff, h2, h3, g2, g3]
      constructor
      · rintro ⟨hx, hy⟩
        refine ⟨?_, ?_⟩
        · exact mul_right_cancel₀ (mul_ne_zero h1 g1) (by linear_combination hx)
        · exact mul_right_cancel₀ (mul_ne_zero h1 g1) (by linear_combination hy)
      · rintro ⟨hx, hy⟩
        rw [hx, hy]
        constructor <;> ring

/-- `select a b c` stands for `a`'s point where the mask is clear, `b`'s where it is set. -/
theorem select_spec {p q : point.ProjectivePoint} {P Q : Point Secp256k1.curve.F}
    (hp : PointRepr p P) (hq : PointRepr q Q) (c : _root_.ct_choice.choice.Choice)
    (hc : _root_.ecc_field.IsMask c) :
    point.ProjectivePoint.select p q c ⦃ r => PointRepr r (if c.val = 0 then P else Q) ⦄ := by
  obtain ⟨e, ⟨hx1, hy1, hz1⟩, he⟩ := hp
  obtain ⟨f, ⟨hx2, hy2, hz2⟩, hf⟩ := hq
  unfold point.ProjectivePoint.select
  step with selectB _ _ _ _ hx1 hx2 c hc as ⟨sx, hsx⟩
  step with selectB _ _ _ _ hy1 hy2 c hc as ⟨sy, hsy⟩
  step with selectB _ _ _ _ hz1 hz2 c hc as ⟨sz, hsz⟩
  split
  · rename_i h0
    simp only [ite_eq_left h0] at hsx hsy hsz
    exact ⟨e, ⟨hsx, hsy, hsz⟩, he⟩
  · rename_i h0
    simp only [ite_eq_right h0] at hsx hsy hsz
    exact ⟨f, ⟨hsx, hsy, hsz⟩, hf⟩

/-- `is_identity` is a mask, set exactly for `O`. -/
theorem is_identity_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hp : PointRepr p P) :
    point.ProjectivePoint.is_identity p
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ P = .infinity) ⦄ := by
  obtain ⟨e, ⟨hx, hy, hz⟩, he⟩ := hp
  unfold point.ProjectivePoint.is_identity
  apply spec_mono (is_zeroB _ _ hz)
  rintro c ⟨hc, hz0⟩
  refine ⟨hc, hz0.trans ?_⟩
  unfold ProjOk at he
  have hiff : e.2.2 = 0 ↔ toZ e.2.2 = 0 :=
    ⟨fun h => by rw [h]; exact toZ_zero, fun h => toZ_injective (h.trans toZ_zero.symm)⟩
  rw [hiff]
  cases P with
  | infinity => exact ⟨fun _ => rfl, fun _ => he.2.2⟩
  | affine x y => exact ⟨fun h => absurd h he.1, fun h => by cases h⟩

/-- `to_affine_coordinates` gives `P`'s coordinates and a clear mask for an affine `P`, and a set
mask for `O`. -/
theorem to_affine_spec {p : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hp : PointRepr p P) :
    point.ProjectivePoint.to_affine_coordinates p ⦃ r => _root_.ecc_field.IsMask r.2.2 ∧
      match P with
      | .infinity => r.2.2.val ≠ 0
      | .affine x y => r.2.2.val = 0 ∧ ReprB r.1 x ∧ ReprB r.2.1 y ⦄ := by
  have hid := is_identity_spec hp
  obtain ⟨e, ⟨hx, hy, hz⟩, he⟩ := hp
  unfold point.ProjectivePoint.to_affine_coordinates
  step with invert_spec _ _ hz as ⟨zi, hzi⟩
  step with mul_spec _ _ _ _ hx hzi as ⟨ax, hax⟩
  step with mul_spec _ _ _ _ hy hzi as ⟨ay, hay⟩
  apply spec_bind hid
  rintro c ⟨hc, hci⟩
  rw [spec_ok]
  refine ⟨hc, ?_⟩
  cases P with
  | infinity => exact hci.mpr rfl
  | affine x y =>
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      cases hci.mp h
    · unfold ProjOk at he
      obtain ⟨hz0, hX, -⟩ := he
      have : (e.1 * Fp.inv e.2.2 : Secp256k1.curve.F) = x := by
        apply toZ_injective
        erw [EccK256.Curve.toZ_mul, EccK256.Curve.toZ_inv, hX, mul_assoc, mul_inv_cancel₀ hz0,
          mul_one]
      rw [← this]; exact hax
    · unfold ProjOk at he
      obtain ⟨hz0, -, hY⟩ := he
      have : (e.2.1 * Fp.inv e.2.2 : Secp256k1.curve.F) = y := by
        apply toZ_injective
        erw [EccK256.Curve.toZ_mul, EccK256.Curve.toZ_inv, hY, mul_assoc, mul_inv_cancel₀ hz0,
          mul_one]
      rw [← this]; exact hay

/-- `equation_right` is the right side of the curve's equation, `x³ + 7`. -/
theorem equation_right_spec (x : FeB) (a : Secp256k1.curve.F) (hx : ReprB x a) :
    point.equation_right x ⦃ z => ReprB z (a * a * a + Secp256k1.curve.bF) ⦄ := by
  unfold point.equation_right
  step with square_spec _ _ hx as ⟨s, hs⟩
  step with mul_spec _ _ _ _ hs hx as ⟨c, hc⟩
  step with B_spec as ⟨b, hb⟩
  exact addB _ _ _ _ hc hb

/-- `satisfies_equation_vartime` decides the specification's `onCurve`. -/
theorem satisfies_equation_vartime_spec (x y : FeB) (a b : Secp256k1.curve.F) (hx : ReprB x a)
    (hy : ReprB y b) :
    point.satisfies_equation_vartime x y
      ⦃ r => (r = true ↔ Secp256k1.curve.onCurve (.affine a b) = true) ⦄ := by
  unfold point.satisfies_equation_vartime
  step with square_spec _ _ hy as ⟨l, hl⟩
  step with equation_right_spec _ _ hx as ⟨r, hr⟩
  apply spec_mono (eq_vartimeB _ _ _ _ hl hr)
  intro c hc
  rw [hc, onCurve_iff]
  show _ ↔ (toZ b) ^ 2 = (toZ a) ^ 3 + (Secp256k1.b : Z)
  rw [← toZ_bF]
  refine (toZ_eq_iff _ _).symm.trans ?_
  erw [toZ_mul, toZ_add, toZ_mul, toZ_mul]
  constructor <;> intro h <;> linear_combination h

/-- `to_affine_vartime` gives an affine point's coordinates. Its panic is the identity, which
only a compile-time table could hit. -/
theorem to_affine_vartime_spec {p : point.ProjectivePoint} {x y : Secp256k1.curve.F}
    (hp : PointRepr p (.affine x y)) :
    point.ProjectivePoint.to_affine_vartime p ⦃ r => ReprB r.1 x ∧ ReprB r.2 y ⦄ := by
  obtain ⟨e, ⟨hx, hy, hz⟩, he⟩ := hp
  unfold ProjOk at he
  obtain ⟨hz0, hX, hY⟩ := he
  unfold point.ProjectivePoint.to_affine_vartime
  step with eq_vartimeB _ _ _ _ hz zeroB as ⟨b, hb⟩
  have hb' : b = false := by
    by_contra h
    have h1 := hb.mp (by simpa using h)
    exact hz0 (by rw [h1]; exact toZ_zero)
  rw [hb']
  simp only [Bool.false_eq_true, not_false_eq_true, massert, ite_true, bind_ok]
  step with invert_vartimeB _ _ hz as ⟨zi, hzi⟩
  step with mul_spec _ _ _ _ hx hzi as ⟨ax, hax⟩
  step with mul_spec _ _ _ _ hy hzi as ⟨ay, hay⟩
  constructor
  · have : (e.1 * Fp.inv e.2.2 : Secp256k1.curve.F) = x := by
      apply toZ_injective
      erw [EccK256.Curve.toZ_mul, EccK256.Curve.toZ_inv, hX, mul_assoc, mul_inv_cancel₀ hz0,
        mul_one]
    rw [← this]; exact hax
  · have : (e.2.1 * Fp.inv e.2.2 : Secp256k1.curve.F) = y := by
      apply toZ_injective
      erw [EccK256.Curve.toZ_mul, EccK256.Curve.toZ_inv, hY, mul_assoc, mul_inv_cancel₀ hz0,
        mul_one]
    rw [← this]; exact hay

end ecc_k256
