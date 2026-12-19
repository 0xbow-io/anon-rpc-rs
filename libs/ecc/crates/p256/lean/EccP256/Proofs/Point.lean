/-
`src/point.rs` against the specification's group law.

A `ProjectivePoint` stands for a point `P` of the specification's curve when its coordinates stand
for field values `(X : Y : Z)` that stand for `P` (`PointRepr`: `Curve.ProjOk`). The theorems
here follow the extracted code operation by operation to the formulas of `EccP256.Proofs.Group`
(`*_coords`), then use `EccP256.Proofs.Curve` for the group law: `add`, `add_affine` and `double`
return a point standing for the specification's `Curve.add` of the points their operands stand
for, whenever those are on the curve.
-/
import EccP256.Proofs.Field
import EccField.Proofs.Choice
import EccP256.Proofs.Curve

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP256.Curve

namespace ecc_p256

/-- A base-field element of the extracted code. -/
abbrev FeB := _root_.ecc_field.element.Fe field.BaseField 4#usize

/-! ## The base field's operations, with the modulus fixed -/

theorem addB (x y : FeB) (a b : P256.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    ecc_field.element.Fe.add field.BaseField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprB z (a + b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact add_q _ m hm hv hp x y a b hx hy

theorem subB (x y : FeB) (a b : P256.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    ecc_field.element.Fe.sub field.BaseField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ z => ReprB z (a - b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact sub_q _ m hm hv hp x y a b hx hy

theorem negB (x : FeB) (a : P256.Fp) (hx : ReprB x a) :
    ecc_field.element.Fe.neg field.BaseField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ z => ReprB z (-a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact neg_q _ m hm hv hp x a hx

theorem selectB (x y : FeB) (a b : P256.Fp) (hx : ReprB x a) (hy : ReprB y b)
    (c : _root_.ct_choice.choice.Choice) (hc : _root_.ecc_field.IsMask c) :
    ecc_field.element.Fe.select field.BaseField.Insts.Ecc_fieldElementFieldParams4 x y c
      ⦃ z => ReprB z (if c.val = 0 then a else b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact select_q _ m hm hv hp x y a b hx hy c hc

theorem is_zeroB (x : FeB) (a : P256.Fp) (hx : ReprB x a) :
    ecc_field.element.Fe.is_zero field.BaseField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact is_zero_q _ m hm hv hp x a hx

theorem zeroB :
    ecc_field.element.Fe.ZERO field.BaseField.Insts.Ecc_fieldElementFieldParams4
      ⦃ x => ReprB x 0 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact zero_q _ m hm hv hp

theorem oneB :
    ecc_field.element.Fe.ONE field.BaseField.Insts.Ecc_fieldElementFieldParams4
      ⦃ x => ReprB x 1 ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact one_q _ m hm hv hp

theorem doubleB (x : FeB) (a : P256.Fp) (hx : ReprB x a) :
    ecc_field.element.Fe.double field.BaseField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ z => ReprB z (a + a) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact double_q _ m hm hv hp x a hx

theorem ct_eqB (x y : FeB) (a b : P256.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    ecc_field.element.Fe.ct_eq field.BaseField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ c => _root_.ecc_field.IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact ct_eq_q _ m hm hv hp x y a b hx hy

theorem eq_vartimeB (x y : FeB) (a b : P256.Fp) (hx : ReprB x a) (hy : ReprB y b) :
    ecc_field.element.Fe.eq_vartime field.BaseField.Insts.Ecc_fieldElementFieldParams4 x y
      ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact eq_vartime_q _ m hm hv hp x y a b hx hy

theorem fromConstB (value : Array Std.U64 4#usize) (hval : _root_.ecc_field.val value < P256.p) :
    ecc_field.element.Fe.from_canonical_const field.BaseField.Insts.Ecc_fieldElementFieldParams4
      value ⦃ x => ReprB x (Fp.ofNat (_root_.ecc_field.val value)) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  exact from_canonical_const_q _ m hm hv hp value hval

/-- `point.rs`'s `B` is the curve's `b`. -/
theorem B_spec : point.B ⦃ x => ReprB x P256.curve.bF ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := base_modulus
  have hval : _root_.ecc_field.val (Array.make 4#usize [
      4309448131093880907#u64, 7285987128567378166#u64,
      12964664127075681980#u64, 6540974713487397863#u64
      ]) = P256.b := by decide +kernel
  unfold point.B
  apply spec_mono (from_canonical_const_q _ m hm hv hp _ (by rw [hval]; decide))
  intro x hx
  rw [hval] at hx
  exact hx

/-! ## The formulas, step by step -/

/-- A projective point's coordinates stand for the triple `e`. -/
def ReprP (r : point.ProjectivePoint) (e : P256.Fp × P256.Fp × P256.Fp) : Prop :=
  ReprB r.x e.1 ∧ ReprB r.y e.2.1 ∧ ReprB r.z e.2.2

theorem add_tail_coords {t0 t1 t2 t3 t4 y3 : FeB} {a0 a1 a2 a3 a4 ay : P256.Fp}
    (h0 : ReprB t0 a0) (h1 : ReprB t1 a1) (h2 : ReprB t2 a2) (h3 : ReprB t3 a3)
    (h4 : ReprB t4 a4) (hy : ReprB y3 ay) :
    point.ProjectivePoint.add_tail t0 t1 t2 t3 t4 y3
      ⦃ r => ReprP r (rcbTail P256.curve.bF a0 a1 a2 a3 a4 ay) ⦄ := by
  unfold point.ProjectivePoint.add_tail
  step with B_spec as ⟨f, hf⟩
  step with mul_spec _ _ _ _ hf h2 as ⟨z3, hz3⟩
  step with subB _ _ _ _ hy hz3 as ⟨x3, hx3⟩
  step with addB _ _ _ _ hx3 hx3 as ⟨z31, hz31⟩
  step with addB _ _ _ _ hx3 hz31 as ⟨x31, hx31⟩
  step with subB _ _ _ _ h1 hx31 as ⟨z32, hz32⟩
  step with addB _ _ _ _ h1 hx31 as ⟨x32, hx32⟩
  step with mul_spec _ _ _ _ hf hy as ⟨y31, hy31⟩
  step with addB _ _ _ _ h2 h2 as ⟨t11, ht11⟩
  step with addB _ _ _ _ ht11 h2 as ⟨t21, ht21⟩
  step with subB _ _ _ _ hy31 ht21 as ⟨y32, hy32⟩
  step with subB _ _ _ _ hy32 h0 as ⟨y33, hy33⟩
  step with addB _ _ _ _ hy33 hy33 as ⟨t12, ht12⟩
  step with addB _ _ _ _ ht12 hy33 as ⟨y34, hy34⟩
  step with addB _ _ _ _ h0 h0 as ⟨t13, ht13⟩
  step with addB _ _ _ _ ht13 h0 as ⟨t01, ht01⟩
  step with subB _ _ _ _ ht01 ht21 as ⟨t02, ht02⟩
  step with mul_spec _ _ _ _ h4 hy34 as ⟨t14, ht14⟩
  step with mul_spec _ _ _ _ ht02 hy34 as ⟨t22, ht22⟩
  step with mul_spec _ _ _ _ hx32 hz32 as ⟨y35, hy35⟩
  step with addB _ _ _ _ hy35 ht22 as ⟨y36, hy36⟩
  step with mul_spec _ _ _ _ h3 hx32 as ⟨x33, hx33⟩
  step with subB _ _ _ _ hx33 ht14 as ⟨x34, hx34⟩
  step with mul_spec _ _ _ _ h4 hz32 as ⟨z33, hz33⟩
  step with mul_spec _ _ _ _ h3 ht02 as ⟨t15, ht15⟩
  step with addB _ _ _ _ hz33 ht15 as ⟨z34, hz34⟩
  exact ⟨hx34, hy36, hz34⟩

theorem add_coords {p q : point.ProjectivePoint} {e f : P256.Fp × P256.Fp × P256.Fp}
    (hp : ReprP p e) (hq : ReprP q f) :
    point.ProjectivePoint.add p q
      ⦃ r => ReprP r (rcbAdd P256.curve.bF e.1 e.2.1 e.2.2 f.1 f.2.1 f.2.2) ⦄ := by
  obtain ⟨hx1, hy1, hz1⟩ := hp
  obtain ⟨hx2, hy2, hz2⟩ := hq
  unfold point.ProjectivePoint.add
  step with mul_spec _ _ _ _ hx1 hx2 as ⟨t0, ht0⟩
  step with mul_spec _ _ _ _ hy1 hy2 as ⟨t1, ht1⟩
  step with mul_spec _ _ _ _ hz1 hz2 as ⟨t2, ht2⟩
  step with addB _ _ _ _ hx1 hy1 as ⟨t3, ht3⟩
  step with addB _ _ _ _ hx2 hy2 as ⟨t4, ht4⟩
  step with mul_spec _ _ _ _ ht3 ht4 as ⟨t31, ht31⟩
  step with addB _ _ _ _ ht0 ht1 as ⟨t41, ht41⟩
  step with subB _ _ _ _ ht31 ht41 as ⟨t32, ht32⟩
  step with addB _ _ _ _ hy1 hz1 as ⟨t42, ht42⟩
  step with addB _ _ _ _ hy2 hz2 as ⟨x3, hx3⟩
  step with mul_spec _ _ _ _ ht42 hx3 as ⟨t43, ht43⟩
  step with addB _ _ _ _ ht1 ht2 as ⟨x31, hx31⟩
  step with subB _ _ _ _ ht43 hx31 as ⟨t44, ht44⟩
  step with addB _ _ _ _ hx1 hz1 as ⟨x32, hx32⟩
  step with addB _ _ _ _ hx2 hz2 as ⟨y3, hy3⟩
  step with mul_spec _ _ _ _ hx32 hy3 as ⟨x33, hx33⟩
  step with addB _ _ _ _ ht0 ht2 as ⟨y31, hy31⟩
  step with subB _ _ _ _ hx33 hy31 as ⟨y32, hy32⟩
  exact add_tail_coords ht0 ht1 ht2 ht32 ht44 hy32

theorem add_affine_coords {p : point.ProjectivePoint} {x2 y2 : FeB}
    {e : P256.Fp × P256.Fp × P256.Fp} {a b : P256.Fp} (hp : ReprP p e) (hx2 : ReprB x2 a)
    (hy2 : ReprB y2 b) :
    point.ProjectivePoint.add_affine p x2 y2
      ⦃ r => ReprP r (rcbAddAffine P256.curve.bF e.1 e.2.1 e.2.2 a b) ⦄ := by
  obtain ⟨hx1, hy1, hz1⟩ := hp
  unfold point.ProjectivePoint.add_affine
  step with mul_spec _ _ _ _ hx1 hx2 as ⟨t0, ht0⟩
  step with mul_spec _ _ _ _ hy1 hy2 as ⟨t1, ht1⟩
  step with addB _ _ _ _ hx2 hy2 as ⟨t3, ht3⟩
  step with addB _ _ _ _ hx1 hy1 as ⟨t4, ht4⟩
  step with mul_spec _ _ _ _ ht3 ht4 as ⟨t31, ht31⟩
  step with addB _ _ _ _ ht0 ht1 as ⟨t41, ht41⟩
  step with subB _ _ _ _ ht31 ht41 as ⟨t32, ht32⟩
  step with mul_spec _ _ _ _ hy2 hz1 as ⟨t42, ht42⟩
  step with addB _ _ _ _ ht42 hy1 as ⟨t43, ht43⟩
  step with mul_spec _ _ _ _ hx2 hz1 as ⟨y3, hy3⟩
  step with addB _ _ _ _ hy3 hx1 as ⟨y31, hy31⟩
  exact add_tail_coords ht0 ht1 hz1 ht32 ht43 hy31

theorem double_coords {p : point.ProjectivePoint} {e : P256.Fp × P256.Fp × P256.Fp}
    (hp : ReprP p e) :
    point.ProjectivePoint.double p
      ⦃ r => ReprP r (rcbDouble P256.curve.bF e.1 e.2.1 e.2.2) ⦄ := by
  obtain ⟨hx, hy, hz⟩ := hp
  unfold point.ProjectivePoint.double
  step with square_spec _ _ hx as ⟨t0, ht0⟩
  step with square_spec _ _ hy as ⟨t1, ht1⟩
  step with square_spec _ _ hz as ⟨t2, ht2⟩
  step with mul_spec _ _ _ _ hx hy as ⟨t3, ht3⟩
  step with addB _ _ _ _ ht3 ht3 as ⟨t31, ht31⟩
  step with mul_spec _ _ _ _ hx hz as ⟨z3, hz3⟩
  step with addB _ _ _ _ hz3 hz3 as ⟨z31, hz31⟩
  step with B_spec as ⟨f, hf⟩
  step with mul_spec _ _ _ _ hf ht2 as ⟨y3, hy3⟩
  step with subB _ _ _ _ hy3 hz31 as ⟨y31, hy31⟩
  step with addB _ _ _ _ hy31 hy31 as ⟨x3, hx3⟩
  step with addB _ _ _ _ hx3 hy31 as ⟨y32, hy32⟩
  step with subB _ _ _ _ ht1 hy32 as ⟨x31, hx31⟩
  step with addB _ _ _ _ ht1 hy32 as ⟨y33, hy33⟩
  step with mul_spec _ _ _ _ hx31 hy33 as ⟨y34, hy34⟩
  step with mul_spec _ _ _ _ hx31 ht31 as ⟨x32, hx32⟩
  step with addB _ _ _ _ ht2 ht2 as ⟨t32, ht32⟩
  step with addB _ _ _ _ ht2 ht32 as ⟨t21, ht21⟩
  step with mul_spec _ _ _ _ hf hz31 as ⟨z32, hz32⟩
  step with subB _ _ _ _ hz32 ht21 as ⟨z33, hz33⟩
  step with subB _ _ _ _ hz33 ht0 as ⟨z34, hz34⟩
  step with addB _ _ _ _ hz34 hz34 as ⟨t33, ht33⟩
  step with addB _ _ _ _ hz34 ht33 as ⟨z35, hz35⟩
  step with addB _ _ _ _ ht0 ht0 as ⟨t34, ht34⟩
  step with addB _ _ _ _ ht34 ht0 as ⟨t01, ht01⟩
  step with subB _ _ _ _ ht01 ht21 as ⟨t02, ht02⟩
  step with mul_spec _ _ _ _ ht02 hz35 as ⟨t03, ht03⟩
  step with addB _ _ _ _ hy34 ht03 as ⟨y35, hy35⟩
  step with mul_spec _ _ _ _ hy hz as ⟨t04, ht04⟩
  step with addB _ _ _ _ ht04 ht04 as ⟨t05, ht05⟩
  step with mul_spec _ _ _ _ ht05 hz35 as ⟨z36, hz36⟩
  step with subB _ _ _ _ hx32 hz36 as ⟨x33, hx33⟩
  step with mul_spec _ _ _ _ ht05 ht1 as ⟨z37, hz37⟩
  step with addB _ _ _ _ hz37 hz37 as ⟨z38, hz38⟩
  step with addB _ _ _ _ hz38 hz38 as ⟨z39, hz39⟩
  exact ⟨hx33, hy35, hz39⟩

/-! ## Against the group law -/

/-- The extracted point stands for `P`. -/
def PointRepr (r : point.ProjectivePoint) (P : Point P256.curve.F) : Prop :=
  ∃ e : P256.Fp × P256.Fp × P256.Fp, ReprP r e ∧ ProjOk e.1 e.2.1 e.2.2 P

/-- **`ProjectivePoint::add` is the specification's addition** of points on the curve. -/
theorem add_spec {p q : point.ProjectivePoint} {P Q : Point P256.curve.F}
    (hp : PointRepr p P) (hq : PointRepr q Q) (hP : P256.curve.onCurve P = true)
    (hQ : P256.curve.onCurve Q = true) :
    point.ProjectivePoint.add p q ⦃ r => PointRepr r (P256.curve.add P Q) ⦄ := by
  obtain ⟨e, hpe, he⟩ := hp
  obtain ⟨f, hqf, hf⟩ := hq
  apply spec_mono (add_coords hpe hqf)
  intro r hr
  exact ⟨_, hr, add_ok hP hQ he hf⟩

/-- **`ProjectivePoint::add_affine` is the specification's addition** with an affine point. -/
theorem add_affine_spec {p : point.ProjectivePoint} {x2 y2 : FeB} {P : Point P256.curve.F}
    {a b : P256.curve.F} (hp : PointRepr p P) (hx2 : ReprB x2 a) (hy2 : ReprB y2 b)
    (hP : P256.curve.onCurve P = true) (hQ : P256.curve.onCurve (.affine a b) = true) :
    point.ProjectivePoint.add_affine p x2 y2
      ⦃ r => PointRepr r (P256.curve.add P (.affine a b)) ⦄ := by
  obtain ⟨e, hpe, he⟩ := hp
  apply spec_mono (add_affine_coords hpe hx2 hy2)
  intro r hr
  exact ⟨_, hr, add_affine_ok hP hQ he⟩

/-- **`ProjectivePoint::double` is the specification's doubling.** -/
theorem double_spec {p : point.ProjectivePoint} {P : Point P256.curve.F} (hp : PointRepr p P)
    (hP : P256.curve.onCurve P = true) :
    point.ProjectivePoint.double p ⦃ r => PointRepr r (P256.curve.add P P) ⦄ := by
  obtain ⟨e, hpe, he⟩ := hp
  apply spec_mono (double_coords hpe)
  intro r hr
  exact ⟨_, hr, double_ok hP he⟩

/-- `IDENTITY = (0 : 1 : 0)` stands for `O`. -/
theorem identity_spec : point.ProjectivePoint.IDENTITY ⦃ r => PointRepr r .infinity ⦄ := by
  unfold point.ProjectivePoint.IDENTITY
  step with zeroB as ⟨z, hz⟩
  step with oneB as ⟨o, ho⟩
  refine ⟨(0, 1, 0), ⟨hz, ho, hz⟩, ?_⟩
  refine ⟨toZ_zero, ?_, toZ_zero⟩
  show toZ (Fp.ofNat 1 : P256.curve.F) ≠ 0
  rw [toZ_ofNat, Nat.cast_one]
  exact one_ne_zero

/-- `from_affine (x, y) = (x : y : 1)` stands for `(x, y)`. -/
theorem from_affine_spec {x y : FeB} {a b : P256.curve.F} (hx : ReprB x a) (hy : ReprB y b) :
    point.ProjectivePoint.from_affine x y ⦃ r => PointRepr r (.affine a b) ⦄ := by
  unfold point.ProjectivePoint.from_affine
  step with oneB as ⟨o, ho⟩
  refine ⟨(a, b, 1), ⟨hx, hy, ho⟩, ?_⟩
  have h1 : toZ (1 : P256.Fp) = 1 := by
    show toZ (Fp.ofNat 1 : P256.curve.F) = 1
    rw [toZ_ofNat, Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · show toZ (1 : P256.Fp) ≠ 0
    rw [h1]; exact one_ne_zero
  · show toZ a = toZ a * toZ (1 : P256.Fp)
    rw [h1, mul_one]
  · show toZ b = toZ b * toZ (1 : P256.Fp)
    rw [h1, mul_one]

/-- `GX` is the base point's x-coordinate. -/
theorem GX_spec : point.GX ⦃ x => ReprB x (Fp.ofNat P256.gx) ⦄ := by
  have hval : _root_.ecc_field.val (Array.make 4#usize [
      17627433388654248598#u64, 8575836109218198432#u64,
      17923454489921339634#u64, 7716867327612699207#u64
      ]) = P256.gx := by decide +kernel
  unfold point.GX
  apply spec_mono (fromConstB _ (by rw [hval]; decide))
  intro x hx
  rwa [hval] at hx

/-- `GY` is the base point's y-coordinate. -/
theorem GY_spec : point.GY ⦃ y => ReprB y (Fp.ofNat P256.gy) ⦄ := by
  have hval : _root_.ecc_field.val (Array.make 4#usize [
      14678990851816772085#u64, 3156516839386865358#u64,
      10297457778147434006#u64, 5756518291402817435#u64
      ]) = P256.gy := by decide +kernel
  unfold point.GY
  apply spec_mono (fromConstB _ (by rw [hval]; decide))
  intro x hx
  rwa [hval] at hx

/-- **`ProjectivePoint::GENERATOR` is the base point `G`.** -/
theorem generator_spec : point.ProjectivePoint.GENERATOR ⦃ r => PointRepr r P256.curve.g ⦄ := by
  unfold point.ProjectivePoint.GENERATOR
  step with GX_spec as ⟨x, hx⟩
  step with GY_spec as ⟨y, hy⟩
  exact from_affine_spec hx hy

/-- Coordinates with `Y` negated stand for `−P`. -/
theorem projOk_neg {e : P256.Fp × P256.Fp × P256.Fp} {P : Point P256.curve.F}
    (he : ProjOk e.1 e.2.1 e.2.2 P) : ProjOk e.1 (-e.2.1) e.2.2 (P256.curve.neg P) := by
  unfold ProjOk at he ⊢
  rw [mapP_neg]
  cases P with
  | infinity =>
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨h1, ?_, h3⟩
    show toZ (-e.2.1) ≠ 0
    erw [EccP256.Curve.toZ_neg]
    exact neg_ne_zero.mpr h2
  | affine x y =>
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨h1, h2, ?_⟩
    show toZ (-e.2.1) = -toZ y * toZ e.2.2
    erw [EccP256.Curve.toZ_neg, h3]
    ring

/-- **`ProjectivePoint::neg` is the specification's negation.** -/
theorem neg_spec {p : point.ProjectivePoint} {P : Point P256.curve.F} (hp : PointRepr p P) :
    point.ProjectivePoint.neg p ⦃ r => PointRepr r (P256.curve.neg P) ⦄ := by
  unfold point.ProjectivePoint.neg
  obtain ⟨e, ⟨hx, hy, hz⟩, he⟩ := hp
  step with negB _ _ hy as ⟨n, hn⟩
  exact ⟨(e.1, -e.2.1, e.2.2), ⟨hx, hn, hz⟩, projOk_neg he⟩

/-- **`ProjectivePoint::ct_eq` is a mask, set exactly for equal points.** -/
theorem ct_eq_spec {p q : point.ProjectivePoint} {P Q : Point P256.curve.F}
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
  have hz (a b c d : P256.curve.F) : a * b = c * d ↔ toZ a * toZ b = toZ c * toZ d := by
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
theorem select_spec {p q : point.ProjectivePoint} {P Q : Point P256.curve.F}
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
theorem is_identity_spec {p : point.ProjectivePoint} {P : Point P256.curve.F}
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

/-- `to_affine_coordinates` gives `P`'s coordinates and a clear mask for an affine `P`, and a set mask for
`O`. -/
theorem to_affine_spec {p : point.ProjectivePoint} {P : Point P256.curve.F}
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
      have : (e.1 * Fp.inv e.2.2 : P256.curve.F) = x := by
        apply toZ_injective
        erw [EccP256.Curve.toZ_mul, EccP256.Curve.toZ_inv, hX, mul_assoc, mul_inv_cancel₀ hz0,
          mul_one]
      rw [← this]; exact hax
    · unfold ProjOk at he
      obtain ⟨hz0, -, hY⟩ := he
      have : (e.2.1 * Fp.inv e.2.2 : P256.curve.F) = y := by
        apply toZ_injective
        erw [EccP256.Curve.toZ_mul, EccP256.Curve.toZ_inv, hY, mul_assoc, mul_inv_cancel₀ hz0,
          mul_one]
      rw [← this]; exact hay

end ecc_p256
