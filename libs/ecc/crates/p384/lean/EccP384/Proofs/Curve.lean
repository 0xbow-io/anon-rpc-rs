/-
P-384's group law as the field theorems of `EccP384.Proofs.Group` need it.

The specification computes in `Fp p` by integers modulo `p`; `toZ` sends each value to `ZMod p`,
a field because `p` is prime, and turns every operation of the specification into the field's
own, inverse and division included. `Curve.add` becomes `Group.addK` and `onCurve` becomes
`Group.OnK`, so the formulas' theorems hold for the specification's points (`ProjOk`).

The formulas need `x³ − 3x + b` to have no root in `F_p`. A root `α` would satisfy `α^p = α`,
so `X^p − X` and `X³ − 3X + b` would share the factor `X − α`. They don't: in
`F_p[X]/(X³ − 3X + b)` the class of `X^p − X` has an inverse, `noRootU`. The kernel computes
`X^p` there by square and multiply (`powMod`) and checks the product with the inverse is one;
evaluating at a root, where the quotient's products are the field's (`evalT_mulMod`), would give
`1 = 0`.
-/
import EccP384.Proofs.Group
import EccP384.Proofs.Primes
import EccField.Proofs.Element

namespace EccP384.Curve

open Ecc.Spec EccP384.Group

instance factP : Fact (Nat.Prime P384.p) := ⟨EccP384.Primes.p_prime⟩

/-- `F_p` as Mathlib's field. -/
abbrev Z := ZMod P384.p

/-! ## `x³ − 3x + b` has no root in `F_p` -/

/-- `−b mod p`. -/
def nb : Nat := P384.p - P384.b

/-- Multiplication in `F_p[X]/(X³ − 3X + b)` on the coefficients of `1, X, X²`: the product's
`X³` and `X⁴` terms fold back by `X³ = 3X − b`. -/
def mulMod (a c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let c0 := a.1 * c.1
  let c1 := a.1 * c.2.1 + a.2.1 * c.1
  let c2 := a.1 * c.2.2 + a.2.1 * c.2.1 + a.2.2 * c.1
  let c3 := a.2.1 * c.2.2 + a.2.2 * c.2.1
  let c4 := a.2.2 * c.2.2
  ((c0 + nb * c3) % P384.p, (c1 + 3 * c3 + nb * c4) % P384.p, (c2 + 3 * c4) % P384.p)

/-- `t^e` in the quotient by square and multiply; `fuel` bounds the recursion by the bits of
`e`. -/
def powMod (t : Nat × Nat × Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (1, 0, 0)
  | fuel + 1, e =>
    if e = 0 then (1, 0, 0)
    else
      let h := powMod t fuel (e / 2)
      let s := mulMod h h
      if e % 2 = 1 then mulMod s t else s

/-- `a − X`, as `a + (p − 1) X`. Left unreduced: a `%` of an open term here would have the
kernel unfold `Nat.add` against `p − 1` one step at a time. -/
def subX (a : Nat × Nat × Nat) : Nat × Nat × Nat := (a.1, a.2.1 + (P384.p - 1), a.2.2)

/-- The inverse of `X^p − X` in the quotient, from the extended Euclidean algorithm. -/
def noRootU : Nat × Nat × Nat :=
  (23037766613497683937702734290281044719364893268180251583910224888989381657771069200037813904257325918671976092329602,
   8235438212423615602427778915669574859600037698862346933589434399495169446996583974901273360826717582835190849638831,
   12157362177932134139146813183752135342286725243554133716818896354380897714709611791313184492360272402950851405460538)

theorem noRootU_spec : mulMod noRootU (subX (powMod (0, 1, 0) 400 P384.p)) = (1, 0, 0) := by
  decide +kernel

/-- A quotient element's value at `α`. -/
def evalT (α : Z) (a : Nat × Nat × Nat) : Z := a.1 + a.2.1 * α + a.2.2 * α ^ 2

theorem cast_nb : ((nb : Nat) : Z) = -(P384.b : Z) := by
  unfold nb
  rw [Nat.cast_sub (by decide), ZMod.natCast_self, zero_sub]

theorem evalT_mulMod (α : Z) (hα : α ^ 3 - 3 * α + (P384.b : Z) = 0) (a c : Nat × Nat × Nat) :
    evalT α (mulMod a c) = evalT α a * evalT α c := by
  simp only [evalT, mulMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, cast_nb,
    Nat.cast_ofNat]
  linear_combination
    (-((a.2.1 : Z) * c.2.2 + (a.2.2 : Z) * c.2.1) - (a.2.2 : Z) * c.2.2 * α) * hα

theorem evalT_powMod (α : Z) (hα : α ^ 3 - 3 * α + (P384.b : Z) = 0) (t : Nat × Nat × Nat) :
    ∀ fuel e, e < 2 ^ fuel → evalT α (powMod t fuel e) = evalT α t ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this
    simp [powMod, evalT]
  | succ fuel ih =>
    intro e he
    simp only [powMod]
    split
    · rename_i h0; subst h0; simp [evalT]
    · have hh := ih (e / 2) (by rw [pow_succ] at he; omega)
      have he2 : e = e / 2 * 2 + e % 2 := (Nat.div_add_mod' e 2).symm
      split
      · rename_i h1
        rw [evalT_mulMod α hα, evalT_mulMod α hα, hh, ← pow_add, ← pow_succ]
        congr 1; omega
      · rename_i h1
        rw [evalT_mulMod α hα, hh, ← pow_add]
        congr 1; omega

theorem evalT_X (α : Z) : evalT α (0, 1, 0) = α := by simp [evalT]

theorem p_lt_two_pow : P384.p < 2 ^ 400 := by decide +kernel

theorem evalT_powMod_p (α : Z) (hα : α ^ 3 - 3 * α + (P384.b : Z) = 0) :
    evalT α (powMod (0, 1, 0) 400 P384.p) = α := by
  rw [evalT_powMod α hα _ 400 P384.p p_lt_two_pow, evalT_X]
  exact ZMod.pow_card α

theorem cast_pm1 : ((P384.p - 1 : Nat) : Z) = -1 := by
  rw [Nat.cast_sub (by decide), ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem evalT_subX (α : Z) (a : Nat × Nat × Nat) : evalT α (subX a) = evalT α a - α := by
  simp only [evalT, subX, Nat.cast_add, cast_pm1]
  ring

theorem evalT_one (α : Z) : evalT α (1, 0, 0) = 1 := by simp [evalT]

/-- **`x³ − 3x + b` has no root in `F_p`**, so P-384 has no point of order two. -/
theorem no_root : ∀ α : Z, α ^ 3 - 3 * α + (P384.b : Z) ≠ 0 := by
  intro α hα
  have h := congrArg (evalT α) noRootU_spec
  rw [evalT_mulMod α hα, evalT_subX, evalT_powMod_p α hα, sub_self, mul_zero, evalT_one] at h
  exact zero_ne_one h

/-! ## From the specification's `Fp p` to `ZMod p` -/

/-- A value of the specification's `F_p` as an element of `ZMod p`. -/
def toZ (a : P384.curve.F) : Z := (a.val : Z)

theorem toZ_injective : Function.Injective toZ := by
  intro a c h
  apply ecc_field.fp_ext
  have := (ZMod.natCast_eq_natCast_iff' a.val c.val P384.p).mp h
  rwa [Nat.mod_eq_of_lt (show a.val < P384.p from a.isLt),
    Nat.mod_eq_of_lt (show c.val < P384.p from c.isLt)] at this

theorem toZ_eq_iff (a c : P384.curve.F) : toZ a = toZ c ↔ a = c := toZ_injective.eq_iff

theorem toZ_add (a c : P384.curve.F) : toZ (a + c) = toZ a + toZ c := by
  show (((a.val + c.val) % P384.p : Nat) : Z) = _
  rw [ZMod.natCast_mod, Nat.cast_add]; rfl

theorem toZ_mul (a c : P384.curve.F) : toZ (a * c) = toZ a * toZ c := by
  show ((a.val * c.val % P384.p : Nat) : Z) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]; rfl

theorem toZ_neg (a : P384.curve.F) : toZ (-a) = -toZ a := by
  show (((P384.p - a.val) % P384.p : Nat) : Z) = _
  rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (show a.val < P384.p from a.isLt)),
    ZMod.natCast_self, zero_sub]; rfl

theorem toZ_sub (a c : P384.curve.F) : toZ (a - c) = toZ a - toZ c := by
  show toZ (a + -c) = _
  rw [toZ_add, toZ_neg, sub_eq_add_neg]

theorem toZ_ofNat (n : Nat) : toZ (Fp.ofNat n : P384.curve.F) = (n : Z) := by
  unfold toZ
  show (((n % P384.p : Nat)) : Z) = _
  rw [ZMod.natCast_mod]

theorem toZ_zero : toZ (0 : P384.curve.F) = 0 := by
  rw [show (0 : P384.curve.F) = Fp.ofNat 0 from rfl, toZ_ofNat, Nat.cast_zero]

theorem toZ_two : toZ (2 : P384.curve.F) = 2 := by
  rw [show (2 : P384.curve.F) = Fp.ofNat 2 from rfl, toZ_ofNat, Nat.cast_ofNat]

theorem toZ_three : toZ (3 : P384.curve.F) = 3 := by
  rw [show (3 : P384.curve.F) = Fp.ofNat 3 from rfl, toZ_ofNat, Nat.cast_ofNat]

theorem toZ_aF : toZ P384.curve.aF = -3 := by
  unfold Curve.aF
  rw [toZ_ofNat]
  show ((P384.a : Nat) : Z) = -3
  rw [show P384.a = P384.p - 3 from by decide, Nat.cast_sub (by decide), ZMod.natCast_self,
    Nat.cast_ofNat, zero_sub]

theorem toZ_bF : toZ P384.curve.bF = (P384.b : Z) := by
  unfold Curve.bF; rw [toZ_ofNat]; rfl

theorem inv_eq_pow (x : Z) : x⁻¹ = x ^ (P384.p - 2) := by
  by_cases hx : x = 0
  · subst hx
    rw [inv_zero, zero_pow (by decide)]
  · have h1 := ZMod.pow_card_sub_one_eq_one hx
    have : x ^ (P384.p - 2) * x = 1 := by
      rw [← pow_succ, show P384.p - 2 + 1 = P384.p - 1 from by decide, h1]
    exact (eq_inv_of_mul_eq_one_left this).symm

theorem toZ_inv (a : P384.curve.F) : toZ (Fp.inv a) = (toZ a)⁻¹ := by
  unfold toZ
  rw [ecc_field.fp_inv_val (p := P384.curve.p) EccP384.Primes.p_prime (by decide)]
  show ((a.val ^ (P384.p - 2) % P384.p : Nat) : Z) = _
  rw [ZMod.natCast_mod, Nat.cast_pow, inv_eq_pow]

theorem toZ_div (a c : P384.curve.F) : toZ (Fp.div a c) = toZ a / toZ c := by
  show toZ (a * Fp.inv c) = _
  rw [toZ_mul, toZ_inv, div_eq_mul_inv]

/-- A point of the specification's curve, over `ZMod p`. -/
def mapP : Point P384.curve.F → Point Z
  | .infinity => .infinity
  | .affine x y => .affine (toZ x) (toZ y)

theorem mapP_injective : Function.Injective mapP := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [mapP, toZ_eq_iff]

theorem mapP_neg (P : Point P384.curve.F) : mapP (P384.curve.neg P) = negK (mapP P) := by
  cases P <;> simp [Curve.neg, mapP, negK, toZ_neg]

/-- The specification's group law is `addK` over `ZMod p`. -/
theorem mapP_add (P Q : Point P384.curve.F) :
    mapP (P384.curve.add P Q) = addK (mapP P) (mapP Q) := by
  cases P with
  | infinity => cases Q <;> rfl
  | affine x1 y1 =>
    cases Q with
    | infinity => rfl
    | affine x2 y2 =>
      simp only [Curve.add, addK, mapP, toZ_eq_iff]
      by_cases hx : x1 = x2
      · subst hx
        simp only [ite_true]
        have hy : toZ y1 + toZ y2 = 0 ↔ y1 + y2 = 0 := by
          rw [← toZ_add, ← toZ_zero, toZ_eq_iff]
        by_cases h0 : y1 + y2 = 0
        · rw [ite_eq_left h0, ite_eq_left (hy.mpr h0)]
        · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (hy.mp h))]
          simp only [Curve.doubleAffine, dblK, toZ_sub, toZ_mul, toZ_div, toZ_add, toZ_two,
            toZ_three, toZ_aF, Point.affine.injEq]
          constructor <;> ring
      · rw [ite_eq_right hx, ite_eq_right hx]
        simp only [Curve.addDistinct, addDistinctK, toZ_sub, toZ_mul, toZ_div]

theorem onCurve_iff (P : Point P384.curve.F) :
    P384.curve.onCurve P = true ↔ OnK (P384.b : Z) (mapP P) := by
  cases P with
  | infinity => simp [Curve.onCurve, mapP, OnK]
  | affine x y =>
    simp only [Curve.onCurve, Curve.satisfiesEquation, decide_eq_true_eq, mapP, OnK]
    rw [← toZ_eq_iff, toZ_mul, toZ_add, toZ_add, toZ_mul, toZ_mul, toZ_mul, toZ_aF, toZ_bF]
    constructor <;> intro h <;> linear_combination h

theorem two_ne_zero' : (2 : Z) ≠ 0 := by decide

/-! ## Projective points of the specification's curve -/

/-- `(X : Y : Z)` over the specification's `F_p` stands for `P` (`Group.ProjOkK`). -/
def ProjOk (X Y W : P384.curve.F) (P : Point P384.curve.F) : Prop :=
  ProjOkK (toZ X) (toZ Y) (toZ W) (mapP P)

/-- `toZ` of each coordinate. -/
def toZ3 (r : P384.curve.F × P384.curve.F × P384.curve.F) : Z × Z × Z :=
  (toZ r.1, toZ r.2.1, toZ r.2.2)

theorem toZ3_rcbAdd (b X1 Y1 Z1 X2 Y2 Z2 : P384.curve.F) :
    toZ3 (rcbAdd b X1 Y1 Z1 X2 Y2 Z2) =
      rcbAdd (toZ b) (toZ X1) (toZ Y1) (toZ Z1) (toZ X2) (toZ Y2) (toZ Z2) := by
  simp only [toZ3, rcbAdd, rcbTail, toZ_add, toZ_sub, toZ_mul]

theorem toZ3_rcbAddAffine (b X1 Y1 Z1 x2 y2 : P384.curve.F) :
    toZ3 (rcbAddAffine b X1 Y1 Z1 x2 y2) =
      rcbAddAffine (toZ b) (toZ X1) (toZ Y1) (toZ Z1) (toZ x2) (toZ y2) := by
  simp only [toZ3, rcbAddAffine, rcbTail, toZ_add, toZ_sub, toZ_mul]

theorem toZ3_rcbDouble (b X Y W : P384.curve.F) :
    toZ3 (rcbDouble b X Y W) = rcbDouble (toZ b) (toZ X) (toZ Y) (toZ W) := by
  simp only [toZ3, rcbDouble, toZ_add, toZ_sub, toZ_mul]

/-- **`point.rs`'s addition is the specification's** for points on the curve. -/
theorem add_ok {P Q : Point P384.curve.F} (hP : P384.curve.onCurve P = true)
    (hQ : P384.curve.onCurve Q = true) {X1 Y1 Z1 X2 Y2 Z2 : P384.curve.F}
    (h1 : ProjOk X1 Y1 Z1 P) (h2 : ProjOk X2 Y2 Z2 Q) :
    let r := rcbAdd P384.curve.bF X1 Y1 Z1 X2 Y2 Z2
    ProjOk r.1 r.2.1 r.2.2 (P384.curve.add P Q) := by
  have h := rcbAdd_ok (P384.b : Z) no_root two_ne_zero' ((onCurve_iff P).mp hP)
    ((onCurve_iff Q).mp hQ) h1 h2
  rw [← toZ_bF, ← toZ3_rcbAdd, ← mapP_add] at h
  exact h

/-- `point.rs`'s mixed addition, the second operand affine. -/
theorem add_affine_ok {P : Point P384.curve.F} {x2 y2 : P384.curve.F}
    (hP : P384.curve.onCurve P = true) (hQ : P384.curve.onCurve (.affine x2 y2) = true)
    {X1 Y1 Z1 : P384.curve.F} (h1 : ProjOk X1 Y1 Z1 P) :
    let r := rcbAddAffine P384.curve.bF X1 Y1 Z1 x2 y2
    ProjOk r.1 r.2.1 r.2.2 (P384.curve.add P (.affine x2 y2)) := by
  have h := rcbAddAffine_ok (P384.b : Z) no_root two_ne_zero' ((onCurve_iff P).mp hP)
    ((onCurve_iff _).mp hQ) h1
  rw [← toZ_bF, ← toZ3_rcbAddAffine] at h
  show ProjOkT (toZ3 _) (mapP _)
  rw [mapP_add]
  exact h

/-- `point.rs`'s doubling. -/
theorem double_ok {P : Point P384.curve.F} (hP : P384.curve.onCurve P = true)
    {X Y W : P384.curve.F} (h : ProjOk X Y W P) :
    let r := rcbDouble P384.curve.bF X Y W
    ProjOk r.1 r.2.1 r.2.2 (P384.curve.add P P) := by
  have h' := rcbDouble_ok (P384.b : Z) no_root two_ne_zero' ((onCurve_iff P).mp hP) h
  rw [← toZ_bF, ← toZ3_rcbDouble, ← mapP_add] at h'
  exact h'

/-- The group law keeps points on the curve. -/
theorem onCurve_add {P Q : Point P384.curve.F} (hP : P384.curve.onCurve P = true)
    (hQ : P384.curve.onCurve Q = true) : P384.curve.onCurve (P384.curve.add P Q) = true := by
  rw [onCurve_iff, mapP_add]
  exact onK_addK (P384.b : Z) no_root two_ne_zero' ((onCurve_iff P).mp hP) ((onCurve_iff Q).mp hQ)

theorem onCurve_neg {P : Point P384.curve.F} (hP : P384.curve.onCurve P = true) :
    P384.curve.onCurve (P384.curve.neg P) = true := by
  rw [onCurve_iff, mapP_neg]
  exact onK_neg (P384.b : Z) ((onCurve_iff P).mp hP)

end EccP384.Curve
