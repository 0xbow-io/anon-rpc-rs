/-
The base field as the variable-time verifier sees it: the constant-time field of `src/field.rs`,
whose limbs `a` hold `x R mod p` for the element `x`. `fe a = a R⁻¹` names that element in
`ZMod p` and `Canon a` says the limbs are below `p`, so every operation the verifier calls is the
operation of `F_p` on `fe` (`EccP384.Proofs.Field`), stated in the form the point formulas use.
-/
import EccP384.Proofs.Table
import EccP384.Proofs.Ecdh

open Aeneas Aeneas.Std Result WP
open Ecc.Spec

namespace ecc_p384.vartime.base

set_option exponentiation.threshold 1024

open EccP384.Curve (Z)

/-- `2^-384` in `F_p`. -/
noncomputable def Rinv : Z := ((2 : Z) ^ 384)⁻¹

/-- The element of `F_p` that an element's Montgomery limbs stand for: `a 2^-384`. -/
noncomputable def fe (a : FeB) : Z := (_root_.ecc_field.val a.limbs : Z) * Rinv

/-- Limbs below `p`, as every operation leaves them. -/
abbrev Canon (a : FeB) : Prop := _root_.ecc_field.val a.limbs < P384.p

theorem p_pos : 0 < P384.p := by decide

theorem two384_ne : (2 : Z) ^ 384 ≠ 0 := pow_ne_zero _ EccP384.Curve.two_ne_zero'

theorem Rinv_ne : Rinv ≠ 0 := inv_ne_zero two384_ne

theorem R6 : _root_.ecc_field.R 6#usize = 2 ^ 384 := by
  unfold _root_.ecc_field.R; rfl

theorem natCast_eq_of_mod {x y : Nat} (h : x % P384.p = y % P384.p) : (x : Z) = (y : Z) :=
  (ZMod.natCast_eq_natCast_iff' x y P384.p).mpr h

theorem eq_of_natCast {x y : Nat} (hx : x < P384.p) (hy : y < P384.p) (h : (x : Z) = (y : Z)) :
    x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x y P384.p).mp h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- An element standing for `e` has canonical limbs and names `e`. -/
theorem of_repr {x : FeB} {e : P384.curve.F} (h : ReprB x e) :
    Canon x ∧ fe x = EccP384.Curve.toZ e := by
  have h' : _root_.ecc_field.val x.limbs = e.val * 2 ^ 384 % P384.p := by
    have := h
    unfold ReprB ReprQ at this
    rw [this, R6]
  refine ⟨show _root_.ecc_field.val x.limbs < P384.p by rw [h']; exact Nat.mod_lt _ p_pos, ?_⟩
  unfold fe Rinv
  rw [h', ZMod.natCast_mod]
  show ((e.val * 2 ^ 384 : Nat) : Z) * ((2 : Z) ^ 384)⁻¹ = (e.val : Z)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_inv_cancel₀ two384_ne, mul_one]

/-- The value of the specification's `F_p` that canonical limbs stand for. -/
noncomputable def ofFe (x : FeB) : P384.curve.F := Fp.ofNat (fe x).val

theorem toZ_ofFe (x : FeB) : EccP384.Curve.toZ (ofFe x) = fe x :=
  (EccP384.Curve.toZ_ofNat _).trans (ZMod.natCast_zmod_val _)

/-- Canonical limbs stand for the value they name. -/
theorem to_repr {x : FeB} (hx : Canon x) : ReprB x (ofFe x) := by
  show _root_.ecc_field.val x.limbs = (ofFe x).val * _root_.ecc_field.R 6#usize % P384.p
  rw [R6]
  apply eq_of_natCast hx (Nat.mod_lt _ p_pos)
  rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have : ((ofFe x).val : Z) = fe x := toZ_ofFe x
  rw [this]
  unfold fe Rinv
  rw [mul_assoc, inv_mul_cancel₀ two384_ne, mul_one]

theorem out {x : FeB} {e : P384.curve.F} {z : Z} (h : ReprB x e) (hz : EccP384.Curve.toZ e = z) :
    Canon x ∧ fe x = z := by
  obtain ⟨c, h⟩ := of_repr h
  exact ⟨c, h.trans hz⟩

@[step] theorem mul_spec (a b : FeB) (ha : Canon a) (hb : Canon b) :
    field.mul a b ⦃ r => Canon r ∧ fe r = fe a * fe b ⦄ :=
  spec_mono (_root_.ecc_p384.mul_spec a b _ _ (to_repr ha) (to_repr hb)) fun _ h =>
    out h ((EccP384.Curve.toZ_mul _ _).trans (by rw [toZ_ofFe, toZ_ofFe]))

@[step] theorem square_spec (a : FeB) (ha : Canon a) :
    field.square a ⦃ r => Canon r ∧ fe r = fe a * fe a ⦄ :=
  spec_mono (_root_.ecc_p384.square_spec a _ (to_repr ha)) fun _ h =>
    out h ((EccP384.Curve.toZ_mul _ _).trans (by rw [toZ_ofFe]))

@[step] theorem add_spec (a b : FeB) (ha : Canon a) (hb : Canon b) :
    ecc_field.element.Fe.add field.BaseField.Insts.Ecc_fieldElementFieldParams6 a b
      ⦃ r => Canon r ∧ fe r = fe a + fe b ⦄ :=
  spec_mono (_root_.ecc_p384.addB a b _ _ (to_repr ha) (to_repr hb)) fun _ h =>
    out h ((EccP384.Curve.toZ_add _ _).trans (by rw [toZ_ofFe, toZ_ofFe]))

@[step] theorem sub_spec (a b : FeB) (ha : Canon a) (hb : Canon b) :
    ecc_field.element.Fe.sub field.BaseField.Insts.Ecc_fieldElementFieldParams6 a b
      ⦃ r => Canon r ∧ fe r = fe a - fe b ⦄ :=
  spec_mono (_root_.ecc_p384.subB a b _ _ (to_repr ha) (to_repr hb)) fun _ h =>
    out h ((EccP384.Curve.toZ_sub _ _).trans (by rw [toZ_ofFe, toZ_ofFe]))

@[step] theorem double_spec (a : FeB) (ha : Canon a) :
    ecc_field.element.Fe.double field.BaseField.Insts.Ecc_fieldElementFieldParams6 a
      ⦃ r => Canon r ∧ fe r = fe a + fe a ⦄ :=
  spec_mono (_root_.ecc_p384.doubleB a _ (to_repr ha)) fun _ h =>
    out h ((EccP384.Curve.toZ_add _ _).trans (by rw [toZ_ofFe]))

@[step] theorem neg_spec (a : FeB) (ha : Canon a) :
    ecc_field.element.Fe.neg field.BaseField.Insts.Ecc_fieldElementFieldParams6 a
      ⦃ r => Canon r ∧ fe r = -fe a ⦄ :=
  spec_mono (_root_.ecc_p384.negB a _ (to_repr ha)) fun _ h =>
    out h ((EccP384.Curve.toZ_neg _).trans (by rw [toZ_ofFe]))

theorem eq_fe (a b : FeB) (ha : Canon a) (hb : Canon b) :
    ecc_field.element.Fe.eq_vartime field.BaseField.Insts.Ecc_fieldElementFieldParams6 a b
      ⦃ r => r = decide (fe a = fe b) ⦄ := by
  apply spec_mono (_root_.ecc_p384.eq_vartimeB a b _ _ (to_repr ha) (to_repr hb))
  intro r hr
  have hiff : fe a = fe b ↔ @Eq P384.Fp (ofFe a) (ofFe b) := by
    rw [← toZ_ofFe a, ← toZ_ofFe b]; exact EccP384.Curve.toZ_eq_iff _ _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hr, hiff]

@[step] theorem ZERO_spec : vartime.point.ZERO ⦃ r => Canon r ∧ fe r = 0 ⦄ := by
  unfold vartime.point.ZERO
  exact spec_mono _root_.ecc_p384.zeroB fun _ h => out h EccP384.Curve.toZ_zero

theorem one_spec :
    ecc_field.element.Fe.ONE field.BaseField.Insts.Ecc_fieldElementFieldParams6
      ⦃ r => Canon r ∧ fe r = 1 ⦄ :=
  spec_mono _root_.ecc_p384.oneB fun _ h => out h ((EccP384.Curve.toZ_ofNat 1).trans (by simp))

@[step] theorem ONE_spec : vartime.point.ONE ⦃ r => Canon r ∧ fe r = 1 ⦄ := by
  unfold vartime.point.ONE
  exact one_spec

theorem is_zero_fe (a : FeB) (ha : Canon a) :
    vartime.point.is_zero a ⦃ r => r = decide (fe a = 0) ⦄ := by
  unfold vartime.point.is_zero
  step with ZERO_spec as ⟨z, cz, ez⟩
  apply spec_mono (eq_fe a z ha cz)
  intro r hr
  rw [hr, ez]

@[step] theorem invert_spec (a : FeB) (ha : Canon a) :
    field.invert a ⦃ r => Canon r ∧ fe r = (fe a)⁻¹ ⦄ :=
  spec_mono (_root_.ecc_p384.invert_spec a _ (to_repr ha)) fun _ h =>
    out h ((EccP384.Curve.toZ_inv _).trans (by rw [toZ_ofFe]))

/-- `from_canonical` of a value below `p` is the element it names, with a set mask; of any
other value, a clear mask. -/
theorem from_canonical_fe (v : Array Std.U64 6#usize) :
    ecc_field.element.Fe.from_canonical field.BaseField.Insts.Ecc_fieldElementFieldParams6 v
      ⦃ r => (r.2.val ≠ 0 ↔ _root_.ecc_field.val v < P384.p) ∧
        (_root_.ecc_field.val v < P384.p → Canon r.1 ∧ fe r.1 = (_root_.ecc_field.val v : Z)) ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := _root_.ecc_p384.base_modulus
  apply spec_mono (_root_.ecc_p384.from_canonical_q _ m hm hv hp v)
  rintro r ⟨-, hlt, hr⟩
  refine ⟨hlt, fun h => ?_⟩
  rw [ite_eq_left h] at hr
  exact out hr (EccP384.Curve.toZ_ofNat _)

end ecc_p384.vartime.base
