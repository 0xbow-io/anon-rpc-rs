/-
`src/element.rs` against the specification's prime field `Ecc.Spec.Fp`: for a field whose
`MODULUS` is a valid modulus `p` (`Modulus.lean`), an element `x` stands for the specification's
`e` when its limbs hold `e R mod p` (`Repr`), and every operation returns normally and takes
representatives to the representative of the specification's result. Inversion also needs `p`
prime: the code inverts by Fermat's little theorem and the specification by Euclid's algorithm.
-/
import EccField.Proofs.Pow
import EccField.Proofs.SafegcdBound
import EccField.Proofs.FpSpec
import EccField.Proofs.Choice

open Aeneas Aeneas.Std Result
open Ecc.Spec

namespace ecc_field

/-- The element `x` stands for the specification's `e`: its limbs hold `e R mod p`. -/
def Repr {F : Type} {N : Std.Usize} (m : modulus.Modulus N) [NeZero (val m.p)]
    (x : element.Fe F N) (e : Fp (val m.p)) : Prop :=
  val x.limbs = e.val * R N % val m.p

theorem mod_eq_of_zmod (u v P : Nat) (h : (u : ZMod P) = v) : u % P = v % P :=
  (ZMod.natCast_eq_natCast_iff' u v P).mp h

theorem fp_sub_val {p : Nat} [NeZero p] (a b : Fp p) :
    (a - b).val = (a.val + (p - b.val) % p) % p := rfl

theorem fp_neg_val {p : Nat} [NeZero p] (a : Fp p) : (-a).val = (p - a.val) % p := rfl

theorem limbSum_mod_low (l : List Std.U64) (n j : Nat) :
    limbSum l (n + j) % 2^(64*n) = limbSum l n % 2^(64*n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, limbSum_succ, show 64 * (n + j) = 64 * n + 64 * j by ring, pow_add,
      ← mul_assoc, mul_comm _ (2^(64*n)), mul_assoc, Nat.add_mul_mod_self_left, ih]

/-- `invert`'s copy of the four-limb inverse into `N ≥ 1` limbs, for a value that fits. -/
theorem invert_loop_spec {N : Std.Usize} (inverse : Array Std.U64 4#usize) (value : Array Std.U64 N)
    (i : Std.Usize) (hN : N.val ≤ 4) (hfit : val inverse < 2^(64*N.val)) (hi : i.val ≤ N.val)
    (hval : ∀ k < N.val, value.val.getD k 0#u64 =
      if k < i.val then inverse.val.getD k 0#u64 else 0#u64) :
    element.Fe.invert_loop inverse value i ⦃ out => val out = val inverse ⦄ := by
  unfold element.Fe.invert_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U64 N × Std.Usize) => N.val - y.2.val)
    (fun y => y.2.val ≤ N.val ∧ ∀ k < N.val, y.1.val.getD k 0#u64 =
      if k < y.2.val then inverse.val.getD k 0#u64 else 0#u64)
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    simp only at hi hout ⊢
    unfold element.Fe.invert_loop.body
    split
    · step as ⟨v, hv⟩
      step as ⟨out1, hout1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      have hlen := out.property
      rw [hout1, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set, hi1]
      by_cases hki : k = i.val
      · subst hki
        rw [ite_eq_left rfl, ite_eq_left (by omega), Option.getD_some, ite_eq_left (by omega), hv,
          getElem_eq_getD _ _ (by simp; scalar_tac)]
      · rw [ite_eq_right (Ne.symm hki), ← List.getD_eq_getElem?_getD, hout k hk]
        by_cases hk' : k < i.val
        · rw [ite_eq_left hk', ite_eq_left (by omega)]
        · rw [ite_eq_right hk', ite_eq_right (by omega)]
    · rw [WP.spec_ok]
      have hiN : i.val = N.val := by scalar_tac
      have hc : limbSum out.val N.val = limbSum inverse.val N.val :=
        limbSum_congr _ _ _ fun k hk => by rw [hout k hk, ite_eq_left (by omega)]
      have h4 : val inverse = limbSum inverse.val (N.val + (4 - N.val)) := by
        rw [show N.val + (4 - N.val) = 4 by omega]; rfl
      have := limbSum_mod_low inverse.val N.val (4 - N.val)
      rw [← h4, Nat.mod_eq_of_lt hfit, Nat.mod_eq_of_lt (limbSum_lt _ _)] at this
      show limbSum out.val N.val = _
      rw [hc, this]
  · exact ⟨hi, hval⟩

/-- `Fe::eq_vartime`'s loop from limb `i`, with the limbs below `i` equal: `true` exactly for
equal values. -/
theorem eq_vartime_loop_spec {F : Type} {N : Std.Usize} (x y : element.Fe F N) (i : Std.Usize)
    (hi : i.val ≤ N.val) (hinv : limbSum x.limbs.val i.val = limbSum y.limbs.val i.val) :
    element.Fe.eq_vartime_loop x y i ⦃ r => (r = true ↔ val x.limbs = val y.limbs) ⦄ := by
  unfold element.Fe.eq_vartime_loop
  apply loop.spec_decr_nat (fun (j : Std.Usize) => N.val - j.val)
    (fun j => j.val ≤ N.val ∧ limbSum x.limbs.val j.val = limbSum y.limbs.val j.val)
  · rintro j ⟨hj, hinv⟩
    unfold element.Fe.eq_vartime_loop.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hv1 : i1.val = (x.limbs.val.getD j.val 0#u64).val := by rw [hi1, getElem_eq_getD]
      have hv2 : i2.val = (y.limbs.val.getD j.val 0#u64).val := by rw [hi2, getElem_eq_getD]
      split
      · rename_i hne
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro heq
        have hl := limbSum_eq_getD _ _ N.val j.val (by scalar_tac) heq
        exact (bne_iff_ne.mp hne) (UScalar.eq_of_val_eq (by rw [hv1, hv2]; exact hl))
      · rename_i heq
        have hi12 : i1.val = i2.val := by simpa using heq
        step as ⟨i3, hi3⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi3, limbSum_succ, limbSum_succ, hinv, ← hv1, ← hv2, hi12]
    · have : j.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [true_iff, val, ← this]
      exact hinv
  · exact ⟨hi, hinv⟩

section
variable {F : Type} {N : Std.Usize} (inst : element.FieldParams F N) (m : modulus.Modulus N)
  (hm : inst.MODULUS = ok m) (hv : Valid m) [NeZero (val m.p)]

include hv in
theorem repr_lt {x : element.Fe F N} {e : Fp (val m.p)} (hx : Repr m x e) :
    val x.limbs < val m.p := by
  rw [hx]; exact Nat.mod_lt _ (by have := hv.hp3; omega)

include hv in
/-- Distinct elements have distinct representatives: `R` is a unit modulo `p`. -/
theorem repr_inj {x y : element.Fe F N} {a b : Fp (val m.p)} (hx : Repr m x a)
    (hy : Repr m y b) : val x.limbs = val y.limbs ↔ a = b := by
  constructor
  · intro h
    rw [hx, hy] at h
    have := cancel_r (N := N) _ _ _ hv.hodd h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
    exact fp_ext this
  · rintro rfl; rw [hx, hy]

theorem zero_eq : element.Fe.ZERO inst = ok ⟨Array.repeat N 0#u64, ()⟩ := by
  unfold element.Fe.ZERO element.Fe.from_montgomery; rfl

omit [NeZero (val m.p)] in
include hm in
theorem one_eq : element.Fe.ONE inst = ok ⟨m.one, ()⟩ := by
  unfold element.Fe.ONE element.Fe.from_montgomery; simp only [hm, bind_ok]

theorem zero_repr : Repr m (⟨Array.repeat N 0#u64, ()⟩ : element.Fe F N) 0 := by
  unfold Repr; rw [val_repeat_zero]; show 0 = 0 % val m.p * R N % val m.p; simp

include hv in
theorem one_repr : Repr m (⟨m.one, ()⟩ : element.Fe F N) 1 := by
  unfold Repr; rw [hv.hone]; show _ = 1 % val m.p * R N % val m.p
  rw [Nat.mod_eq_of_lt (by have := hv.hp3; omega : 1 < val m.p), one_mul]

include hm hv in
/-- `Fe::add` is the specification's addition. -/
theorem fe_add_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) : element.Fe.add inst x y ⦃ z => Repr m z (a + b) ⦄ := by
  unfold element.Fe.add element.Fe.from_montgomery
  simp only [hm, bind_ok]
  have hP : 0 < val m.p := by have := hv.hp3; omega
  step with add_mod_spec x.limbs y.limbs m.p hP (repr_lt m hv hx) (repr_lt m hv hy) as ⟨r, hr⟩
  show val r = _
  rw [hr, hx, hy, fp_add_val]
  apply mod_eq_of_zmod
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod]
  ring

include hm hv in
/-- `Fe::double` is the specification's `a + a`. -/
theorem fe_double_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.double inst x ⦃ z => Repr m z (a + a) ⦄ := by
  unfold element.Fe.double
  exact fe_add_spec inst m hm hv x x a a hx hx

include hm hv in
/-- `Fe::sub` is the specification's subtraction. -/
theorem fe_sub_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) : element.Fe.sub inst x y ⦃ z => Repr m z (a - b) ⦄ := by
  unfold element.Fe.sub element.Fe.from_montgomery
  simp only [hm, bind_ok]
  have hxl := repr_lt m hv hx
  have hyl := repr_lt m hv hy
  step with sub_mod_spec x.limbs y.limbs m.p hxl hyl as ⟨r, hr⟩
  show val r = _
  rw [hr, fp_sub_val]
  apply mod_eq_of_zmod
  rw [Nat.cast_sub (by omega), Nat.cast_add, hx, hy]
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_sub b.isLt.le,
    ZMod.natCast_self]
  ring

include hm hv in
/-- `Fe::neg` is the specification's negation. -/
theorem fe_neg_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.neg inst x ⦃ z => Repr m z (-a) ⦄ := by
  unfold element.Fe.neg
  simp only [zero_eq, bind_ok]
  have h := fe_sub_spec inst m hm hv _ x 0 a (zero_repr m) hx
  have he : (0 : Fp (val m.p)) - a = -a := by
    apply fp_ext
    rw [fp_sub_val, fp_neg_val]
    show (0 % val m.p + (val m.p - a.val) % val m.p) % val m.p = _
    simp
  rwa [he] at h

include hm hv in
/-- `Fe::mul` is the specification's multiplication. -/
theorem fe_mul_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) : element.Fe.mul inst x y ⦃ z => Repr m z (a * b) ⦄ := by
  unfold element.Fe.mul element.Fe.from_montgomery
  simp only [hm, bind_ok]
  step with mul_repr m hv x.limbs y.limbs a.val b.val hx hy as ⟨r, hr⟩
  show val r = _
  rw [hr, fp_mul_val, Nat.mod_mul_mod]

include hm hv in
/-- `Fe::square` is the specification's `a a`. -/
theorem fe_square_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.square inst x ⦃ z => Repr m z (a * a) ⦄ := by
  unfold element.Fe.square element.Fe.from_montgomery
  simp only [hm, bind_ok]
  step with square_repr m hv x.limbs a.val hx as ⟨r, hr⟩
  show val r = _
  rw [hr, fp_mul_val, Nat.mod_mul_mod]

include hm hv in
/-- `Fe::pow_vartime` is the specification's power by the exponent's value. -/
theorem fe_pow_vartime_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a)
    (exponent : Array Std.U64 N) :
    element.Fe.pow_vartime inst x exponent ⦃ z => Repr m z (Fp.pow a (val exponent)) ⦄ := by
  unfold element.Fe.pow_vartime element.Fe.from_montgomery
  simp only [hm, bind_ok]
  step with pow_spec x.limbs exponent m hv a.val hx as ⟨r, hr⟩
  show val r = _
  rw [hr, fp_pow_val, Nat.mod_mul_mod]

/-- `Fe::select`: `a` where the mask is zero, `b` where it is all ones. -/
theorem fe_select_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) (c : ct_choice.choice.Choice) (hc : IsMask c) :
    element.Fe.select inst x y c ⦃ z => Repr m z (if c.val = 0 then a else b) ⦄ := by
  unfold element.Fe.select element.Fe.from_montgomery ct_choice.choice.Choice.mask
  simp only [bind_ok]
  step with select_spec x.limbs y.limbs c hc as ⟨r, hr⟩
  show val r = _
  rw [hr]
  split
  · exact hx
  · exact hy

include hv in
/-- `Fe::is_zero`: a mask, nonzero exactly for zero. -/
theorem fe_is_zero_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.is_zero inst x ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a = 0) ⦄ := by
  unfold element.Fe.is_zero
  step as ⟨c, hc1, hc2⟩
  step with choice_from_mask_spec c hc1 as ⟨r, hr⟩
  subst hr
  refine ⟨hc1, ?_⟩
  rw [hc2]
  have h := repr_inj m hv hx (zero_repr (F := F) m)
  rw [val_repeat_zero] at h
  exact h

include hv in
/-- `Fe::ct_eq`: a mask, nonzero exactly for equal elements. -/
theorem fe_ct_eq_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) :
    element.Fe.ct_eq inst x y ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  unfold element.Fe.ct_eq
  step as ⟨c, hc1, hc2⟩
  step with choice_from_mask_spec c hc1 as ⟨r, hr⟩
  subst hr
  exact ⟨hc1, hc2.trans (repr_inj m hv hx hy)⟩

omit [NeZero (val m.p)] in
include hv in
/-- Into Montgomery form: multiplying by `R^2 mod p` gives `v R mod p`. -/
theorem to_mont (value r : Array Std.U64 N)
    (hr1 : val r < val m.p) (hr2 : val r * R N % val m.p = val value * val m.r2 % val m.p) :
    val r = val value * R N % val m.p := by
  rw [hv.hr2, Nat.mul_mod_mod, ← mul_assoc] at hr2
  have := cancel_r (N := N) _ _ _ hv.hodd hr2
  rwa [Nat.mod_eq_of_lt hr1] at this

include hv in
/-- `Fe::eq_vartime`: `true` exactly for equal elements. -/
theorem fe_eq_vartime_spec (x y : element.Fe F N) (a b : Fp (val m.p)) (hx : Repr m x a)
    (hy : Repr m y b) :
    element.Fe.eq_vartime inst x y ⦃ r => (r = true ↔ a = b) ⦄ := by
  unfold element.Fe.eq_vartime
  apply WP.spec_mono (eq_vartime_loop_spec x y 0#usize (by simp) (by simp [limbSum_zero]))
  intro r hr
  exact hr.trans (repr_inj m hv hx hy)

include hm hv in
/-- `Fe::from_canonical`: the element of a value below `p`, and a mask that says whether it was;
zero for a value not below `p`. -/
theorem fe_from_canonical_spec (value : Array Std.U64 N) :
    element.Fe.from_canonical inst value ⦃ r => IsMask r.2 ∧ (r.2.val ≠ 0 ↔ val value < val m.p) ∧
      Repr m r.1 (if val value < val m.p then Fp.ofNat (val value) else 0) ⦄ := by
  unfold element.Fe.from_canonical element.Fe.from_montgomery
  simp only [hm, bind_ok]
  have hP : 0 < val m.p := by have := hv.hp3; omega
  have hr2l : val m.r2 < val m.p := by rw [hv.hr2]; exact Nat.mod_lt _ hP
  step as ⟨below, hb1, hb2⟩
  step with select_spec (Array.repeat N 0#u64) value below hb1 as ⟨red, hred⟩
  rw [val_repeat_zero] at hred
  have hredl : val red < val m.p := by
    rw [hred]; split
    · exact hP
    · rename_i h; exact (hb2.mp h)
  step with mul_spec red m.r2 m hv.hN hv.hinv hredl as ⟨r, hr1, hr2⟩
  step with choice_from_mask_spec below hb1 as ⟨c, hc⟩
  subst hc
  refine ⟨hb1, hb2, ?_⟩
  show val r = _
  rw [to_mont m hv red r hr1 hr2, hred]
  split
  · rename_i h0
    have : ¬ val value < val m.p := fun h => (hb2.mpr h) h0
    rw [ite_eq_right this]; show 0 * R N % val m.p = 0 % val m.p * R N % val m.p; simp
  · rename_i h0
    have h := hb2.mp h0
    rw [ite_eq_left h]
    show _ = val value % val m.p * R N % val m.p
    rw [Nat.mod_mul_mod]

include hm hv in
/-- **`Fe::from_limbs_reduced`**: the element of any `N` limbs' value, reduced modulo `p`. -/
theorem fe_from_limbs_reduced_spec (value : Array Std.U64 N) :
    element.Fe.from_limbs_reduced inst value ⦃ x => Repr m x (Fp.ofNat (val value)) ⦄ := by
  unfold element.Fe.from_limbs_reduced element.Fe.from_montgomery
  simp only [hm, bind_ok]
  have hP : 0 < val m.p := by have := hv.hp3; omega
  step with mul_spec m.r2 value m hv.hN hv.hinv (by rw [hv.hr2]; exact Nat.mod_lt _ hP)
    as ⟨r, hr1, hr2⟩
  show val r = val value % val m.p * R N % val m.p
  rw [to_mont m hv value r hr1 (by rw [hr2, mul_comm]), Nat.mod_mul_mod]

include hm hv in
/-- `Fe::from_canonical_const`: the element of a value below `p`. -/
theorem fe_from_canonical_const_spec (value : Array Std.U64 N) (hval : val value < val m.p) :
    element.Fe.from_canonical_const inst value ⦃ x => Repr m x (Fp.ofNat (val value)) ⦄ := by
  unfold element.Fe.from_canonical_const element.Fe.from_montgomery
  simp only [hm, bind_ok]
  have hP : 0 < val m.p := by have := hv.hp3; omega
  have hr2l : val m.r2 < val m.p := by rw [hv.hr2]; exact Nat.mod_lt _ hP
  step as ⟨below, hb1, hb2⟩
  have hne : (below != 0#u64) = true := by rw [bne_zero]; simpa using hb2.mpr hval
  step
  step with mul_spec value m.r2 m hv.hN hv.hinv hval as ⟨r, hr1, hr2⟩
  show val r = _
  rw [to_mont m hv value r hr1 hr2]
  show _ = val value % val m.p * R N % val m.p
  rw [Nat.mod_mul_mod]

include hm in
/-- `Fe::from_montgomery_form`: the element whose Montgomery form `a R mod p` is a value below
`p`, and a mask that says whether it was; zero for a value not below `p`. -/
theorem fe_from_montgomery_form_spec (value : Array Std.U64 N) :
    element.Fe.from_montgomery_form inst value ⦃ r => IsMask r.2 ∧
      (r.2.val ≠ 0 ↔ val value < val m.p) ∧
      val r.1.limbs = (if val value < val m.p then val value else 0) ∧
      ∀ a : Fp (val m.p), a.val * R N % val m.p = (if val value < val m.p then val value else 0) →
        Repr m r.1 a ⦄ := by
  unfold element.Fe.from_montgomery_form element.Fe.from_montgomery
  simp only [hm, bind_ok]
  step as ⟨below, hb1, hb2⟩
  step with select_spec (Array.repeat N 0#u64) value below hb1 as ⟨red, hred⟩
  step with choice_from_mask_spec below hb1 as ⟨c, hc⟩
  subst hc
  rw [val_repeat_zero] at hred
  have hl : val red = (if val value < val m.p then val value else 0) := by
    rw [hred]; split
    · rename_i h0
      rw [if_neg (fun h => (hb2.mpr h) h0)]
    · rename_i h0
      rw [if_pos (hb2.mp h0)]
  refine ⟨hb1, hb2, hl, fun a ha => ?_⟩
  show val red = _
  rw [hl, ha]

include hm hv in
/-- `Fe::to_canonical`: the value the element stands for. -/
theorem fe_to_canonical_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.to_canonical inst x ⦃ v => val v = a.val ⦄ := by
  unfold element.Fe.to_canonical
  have hN := hv.hN
  have hlen : (0#usize).val < (Array.repeat N 0#u64).length := by simp; omega
  step as ⟨u, hu⟩
  have hu1 : val u = 1 := by rw [hu, val_unit hv.hN]; rfl
  simp only [hm, bind_ok]
  step with mul_spec x.limbs u m hv.hN hv.hinv (repr_lt m hv hx) as ⟨r, hr1, hr2⟩
  rw [hu1, mul_one, Nat.mod_eq_of_lt (repr_lt m hv hx), hx] at hr2
  have := cancel_r (N := N) _ _ _ hv.hodd hr2
  rwa [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt a.isLt] at this

include hm hv in
/-- `Fe::is_odd`: a mask, nonzero exactly when the value is odd. -/
theorem fe_is_odd_spec (x : element.Fe F N) (a : Fp (val m.p)) (hx : Repr m x a) :
    element.Fe.is_odd inst x ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a.val % 2 = 1) ⦄ := by
  unfold element.Fe.is_odd
  step with fe_to_canonical_spec inst m hm hv x a hx as ⟨v, hv1⟩
  have hN := hv.hN
  have hlen : (0#usize).val < v.length := by simp; omega
  step as ⟨i, hi⟩
  have hi0 : i.val % 2 = a.val % 2 := by
    rw [hi, getElem_eq_getD _ _ (by simp; exact hv.hN), ← val_mod_word v hv.hN, hv1,
      Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 2^64)]
  step as ⟨i1, hi1⟩
  have hb : i1.val = a.val % 2 := by
    rw [hi1, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hi0]
  apply WP.spec_mono (choice_from_bit_spec i1 (by omega))
  rintro c ⟨hc, hz⟩
  exact ⟨hc, by rw [hz, hb]⟩

include hm hv in
/-- `Fe::invert` is the specification's inverse for a prime modulus, zero included: by Fermat's
little theorem above four limbs and by safegcd at four limbs or fewer, which `safegcd_bound`
shows finishes in 590 steps. -/
theorem fe_invert_spec (hprime : (val m.p).Prime)
    (x : element.Fe F N) (a : Fp (val m.p))
    (hx : Repr m x a) : element.Fe.invert inst x ⦃ z => Repr m z (Fp.inv a) ⦄ := by
  unfold element.Fe.invert
  split
  · simp only [hm, bind_ok]
    have h := fe_pow_vartime_spec inst m hm hv x a hx m.p_minus_2
    have he : Fp.pow a (val m.p_minus_2) = Fp.inv a := by
      apply fp_ext
      rw [fp_pow_val, fp_inv_val hprime hv.hp3, hv.hpm2]
    rwa [he] at h
  · rename_i hN4
    have hN4' : N.val ≤ 4 := by scalar_tac
    have hP : 0 < val m.p := by have := hv.hp3; omega
    step with fe_to_canonical_spec inst m hm hv x a hx as ⟨c, hc⟩
    step with low_four_spec c as ⟨lo, hlo⟩
    have hlov : val lo = a.val := by rw [low_four_val c lo hlo hN4', hc]
    simp only [hm, bind_ok]
    have hPlt : val m.p < 2^256 :=
      (val_lt m.p).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    step with safegcd_invert_correct lo m.safegcd (val m.p) (hv.hsg hN4') hprime hv.hp3 hPlt
      (by rw [hlov]; exact a.isLt) as ⟨inv, hinv⟩
    have hinvlt : val inv < val m.p := by rw [hinv]; exact Nat.mod_lt _ hP
    step with invert_loop_spec inv (Array.repeat N 0#u64) 0#usize hN4'
      (hinvlt.trans (val_lt m.p)) (by simp)
      (fun k _ => by rw [ite_eq_right (by simp)]; exact getD_repeat_zero k) as ⟨value, hvalue⟩
    step with fe_from_canonical_spec inst m hm hv value as ⟨f, b, _, _, hf⟩
    rw [hvalue, ite_eq_left hinvlt] at hf
    have he : (Fp.ofNat (val inv) : Fp (val m.p)) = Fp.inv a := by
      apply fp_ext
      rw [fp_inv_val hprime hv.hp3, ← hlov, ← hinv]
      exact Nat.mod_eq_of_lt hinvlt
    rwa [he] at hf

end

end ecc_field
