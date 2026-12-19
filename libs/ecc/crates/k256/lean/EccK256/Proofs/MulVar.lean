/-
`src/mul.rs`'s variable-base multiplication against the specification's `smul`.

`mul_variable` splits `k = r₁ + r₂ λ`, tables `P, …, 16 P` and their images `λ P, …, 16 λ P`
under the endomorphism, and runs Horner's rule over the 26 signed base-32 digits of both halves
at once: five doublings, then one entry of each table. `glv_lookup` passes over every entry. The
sums are taken in Mathlib's group of points (`Curve.ι`), where they are multiples of `P`.
-/
import EccK256.Proofs.Digits

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

/-- `r` stands for a point on the curve that is `z • P` in the group. -/
structure IsMult (P : Point Secp256k1.curve.F) (r : point.ProjectivePoint) (z : Int) : Prop where
  ex : MultP P r z

theorem multP_zero (P : Point Secp256k1.curve.F) {r : point.ProjectivePoint}
    (hr : PointRepr r .infinity) : IsMult P r 0 :=
  ⟨_, hr, onC_inf, by rw [ι_inf]; exact (zero_zsmul _).symm⟩

/-- `add` on multiples of `P`. -/
theorem add_multP {P : Point Secp256k1.curve.F} {p q : point.ProjectivePoint} {y z : Int}
    (hp : IsMult P p y) (hq : IsMult P q z) :
    point.ProjectivePoint.add p q ⦃ r => IsMult P r (y + z) ⦄ := by
  obtain ⟨Q, hQ, hQc, hQι⟩ := hp.ex
  obtain ⟨R, hR, hRc, hRι⟩ := hq.ex
  apply spec_mono (add_spec hQ hR hQc hRc)
  intro r hr
  exact ⟨_, hr, onCurve_add hQc hRc, by rw [ι_add hQc hRc, hQι, hRι, ← add_zsmul]⟩

theorem neg_multP {P : Point Secp256k1.curve.F} {p : point.ProjectivePoint} {y : Int}
    (hp : IsMult P p y) : point.ProjectivePoint.neg p ⦃ r => IsMult P r (-y) ⦄ := by
  obtain ⟨Q, hQ, hQc, hQι⟩ := hp.ex
  apply spec_mono (neg_spec hQ)
  intro r hr
  exact ⟨_, hr, onCurve_neg hQc, by rw [ι_neg hQc, hQι, neg_zsmul]⟩

theorem double_multP {P : Point Secp256k1.curve.F} {p : point.ProjectivePoint} {y : Int}
    (hp : IsMult P p y) : point.ProjectivePoint.double p ⦃ r => IsMult P r (2 * y) ⦄ := by
  obtain ⟨Q, hQ, hQc, hQι⟩ := hp.ex
  apply spec_mono (double_spec hQ hQc)
  intro r hr
  exact ⟨_, hr, onCurve_add hQc hQc, by rw [ι_add hQc hQc, hQι, ← add_zsmul, two_mul]⟩

theorem select_multP {P : Point Secp256k1.curve.F} {p q : point.ProjectivePoint} {y z : Int}
    (hp : IsMult P p y) (hq : IsMult P q z) (c : _root_.ct_choice.choice.Choice)
    (hc : _root_.ecc_field.IsMask c) :
    point.ProjectivePoint.select p q c ⦃ r => IsMult P r (if c.val = 0 then y else z) ⦄ := by
  obtain ⟨Q, hQ, hQc, hQι⟩ := hp.ex
  obtain ⟨R, hR, hRc, hRι⟩ := hq.ex
  apply spec_mono (select_spec hQ hR c hc)
  intro r hr
  split at hr
  · rename_i h; rw [ite_eq_left h]; exact ⟨Q, hr, hQc, hQι⟩
  · rename_i h; rw [ite_eq_right h]; exact ⟨R, hr, hRc, hRι⟩

theorem multP_one {P : Point Secp256k1.curve.F} {p : point.ProjectivePoint} (hp : PointRepr p P)
    (hP : OnC P) : IsMult P p 1 := ⟨P, hp, hP, (one_zsmul _).symm⟩

theorem multP_cast {P : Point Secp256k1.curve.F} {p : point.ProjectivePoint} {y z : Int}
    (hp : IsMult P p y) (h : y = z) : IsMult P p z := h ▸ hp

/-! ## The endomorphism -/

theorem BETA_spec : mul.BETA ⦃ x => ReprB x (Fp.ofNat bet) ⦄ := by
  unfold mul.BETA
  have hv : _root_.ecc_field.val (Array.make 4#usize [
      13923278643952681454#u64, 11308619431505398165#u64,
      7954561588662645993#u64, 8856726876819556112#u64] (by simp)) = bet := by
    rw [val_make4]; decide +kernel
  have h := fromConstB (Array.make 4#usize [
      13923278643952681454#u64, 11308619431505398165#u64,
      7954561588662645993#u64, 8856726876819556112#u64]) (by rw [hv]; decide +kernel)
  rw [hv] at h
  exact h

/-- Coordinates with `X` times `β` stand for `φ P`. -/
theorem projOk_phi {e : Secp256k1.Fp × Secp256k1.Fp × Secp256k1.Fp} {P : Point Secp256k1.curve.F}
    (he : ProjOk e.1 e.2.1 e.2.2 P) :
    ProjOk (Fp.ofNat bet * e.1 : Secp256k1.Fp) e.2.1 e.2.2 (phi P) := by
  cases P with
  | infinity =>
    obtain ⟨hx, hy, hz⟩ := he
    refine ⟨?_, hy, hz⟩
    erw [toZ_mul, hx, mul_zero]
  | affine x y =>
    obtain ⟨hz, hx, hy⟩ := he
    refine ⟨hz, ?_, hy⟩
    erw [toZ_mul, toZ_mul, hx, mul_assoc]
    rfl

/-- A table entry with its `X` times `β` is `λ` times the entry. -/
theorem beta_multP {P : Point Secp256k1.curve.F} {p : point.ProjectivePoint} {y : Int}
    (hp : IsMult P p y) (b : base_field.FieldElement) (hb : ReprB b (Fp.ofNat bet)) :
    base_field.FieldElement.mul b p.x ⦃ x => IsMult P { p with x := x } (lam * y) ⦄ := by
  obtain ⟨Q, ⟨e, ⟨hx, hy, hz⟩, he⟩, hQc, hQι⟩ := hp.ex
  apply spec_mono (mul_spec _ _ _ _ hb hx)
  intro x hx'
  refine ⟨phi Q, ⟨(Fp.ofNat bet * e.1, e.2.1, e.2.2), ⟨hx', hy, hz⟩, projOk_phi he⟩,
    onC_phi hQc, ?_⟩
  rw [ι_phi hQc, hQι, ← natCast_zsmul, ← mul_zsmul']
  congr 1; ring

/-! ## Tables of multiples -/

/-- Entry `j` of a table stands for `(j + 1) c P`. -/
def TabOk (P : Point Secp256k1.curve.F) (c : Int) (t : Array point.ProjectivePoint 16#usize) :
    Prop :=
  ∀ j : Nat, j < 16 → ∃ e, t.val[j]? = some e ∧ IsMult P e (c * ((j : Int) + 1))

theorem glv_entries_eq : mul.GLV_ENTRIES = ok 16#usize := by
  have h : mul.GLV_ENTRIES ⦃ r => r = 16#usize ⦄ := by
    unfold mul.GLV_ENTRIES
    rw [glv_window_bits_eq]
    step as ⟨i, hi⟩
    have hi4 : i = 4#usize := UScalar.eq_of_val_eq (by simp; omega)
    subst hi4
    step as ⟨r, hr, _⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
    apply UScalar.eq_of_val_eq
    have h16 : (16#usize : Std.Usize).val = 16 := by simp
    rw [h16, hr, Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

/-- `glv_multiples` holds `P` to `16 P`. -/
theorem glv_multiples_spec {base : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hb : PointRepr base P) (hP : OnC P) : mul.glv_multiples base ⦃ r => TabOk P 1 r ⦄ := by
  unfold mul.glv_multiples mul.glv_multiples_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.ProjectivePoint 16#usize × Std.Usize) => 16 - s.2.val)
    (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ 16 ∧
      ∀ j < s.2.val, ∃ e, s.1.val[j]? = some e ∧ IsMult P e (1 * ((j : Int) + 1)))
  · rintro ⟨t, m⟩ ⟨hm1, hm, ht⟩
    simp only at hm1 hm ht ⊢
    unfold mul.glv_multiples_loop.body
    rw [glv_entries_eq, bind_ok]
    split
    · have hm16 : m.val < 16 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨pp, hpp⟩
      obtain ⟨e, he, hem⟩ := ht i1.val (by omega)
      have hpe : pp = e := by rw [hpp]; exact get_of_some he
      subst hpe
      step with add_multP hem (multP_one hb hP) as ⟨pp1, hS⟩
      step as ⟨a, ha⟩
      step as ⟨m1, hm1'⟩
      refine ⟨by omega, by omega, fun j hj => ?_, by omega⟩
      rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac)]
      by_cases hjm : j = m.val
      · rw [ite_eq_left hjm]
        exact ⟨pp1, rfl, multP_cast hS (by omega)⟩
      · rw [ite_eq_right hjm]; exact ht j (by omega)
    · rw [WP.spec_ok]
      have : m.val = 16 := by scalar_tac
      rw [this] at ht
      exact ht
  · refine ⟨by simp, by simp, fun j hj => ?_⟩
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact ⟨base, by simp [Array.repeat], multP_cast (multP_one hb hP) (by simp)⟩

/-- `endomorphism` multiplies every entry by `λ`. -/
theorem endomorphism_spec {P : Point Secp256k1.curve.F} {c : Int}
    {t : Array point.ProjectivePoint 16#usize} (ht : TabOk P c t) :
    mul.endomorphism t ⦃ r => TabOk P (lam * c) r ⦄ := by
  unfold mul.endomorphism mul.endomorphism_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.ProjectivePoint 16#usize × Std.Usize) => 16 - s.2.val)
    (fun s => s.2.val ≤ 16 ∧ (∀ j, s.2.val ≤ j → s.1.val[j]? = t.val[j]?) ∧
      ∀ j < s.2.val, ∃ e, s.1.val[j]? = some e ∧ IsMult P e (lam * c * ((j : Int) + 1)))
  · rintro ⟨out, m⟩ ⟨hm, hsame, hout⟩
    simp only at hm hsame hout ⊢
    unfold mul.endomorphism_loop.body
    rw [glv_entries_eq, bind_ok]
    split
    · have hm16 : m.val < 16 := by scalar_tac
      step with BETA_spec as ⟨b, hb⟩
      step as ⟨pp, hpp⟩
      obtain ⟨e, he, hem⟩ := ht m.val hm16
      have hpe : pp = e := by rw [hpp]; exact get_of_some he
      subst hpe
      step with beta_multP hem b hb as ⟨x, hx⟩
      step as ⟨pp1, back, hpp1, hback⟩
      have hp1 : pp1 = pp := by rw [hpp1]; exact get_of_some ((hsame _ (le_refl _)).trans he)
      subst hp1
      step as ⟨m1, hm1'⟩
      refine ⟨by omega, fun j hj => ?_, fun j hj => ?_, by omega⟩
      · rw [hback, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac),
          ite_eq_right (by omega)]
        exact hsame j (by omega)
      · rw [hback, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac)]
        by_cases hjm : j = m.val
        · rw [ite_eq_left hjm]
          exact ⟨_, rfl, multP_cast hx (by rw [hjm]; ring)⟩
        · rw [ite_eq_right hjm]; exact hout j (by omega)
    · rw [WP.spec_ok]
      have : m.val = 16 := by scalar_tac
      rw [this] at hout
      exact hout
  · exact ⟨by simp, fun _ _ => rfl, by simp⟩

/-- The scan of `glv_lookup`: entry `magnitude − 1`, or `O` for a zero digit. -/
theorem glv_lookup_loop_spec {P : Point Secp256k1.curve.F} {c : Int}
    {t : Array point.ProjectivePoint 16#usize} (ht : TabOk P c t) (digit : mul.SignedDigit)
    (hd : digit.magnitude.val ≤ 16) :
    mul.glv_lookup_loop t digit point.ProjectivePoint.IDENTITY 0#usize
      ⦃ r => r.1 = digit ∧ IsMult P r.2 (c * (digit.magnitude.val : Int)) ⦄ := by
  unfold mul.glv_lookup_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 16 - s.2.val)
    (fun s => s.2.val ≤ 16 ∧ IsMult P s.1
      (c * ((if digit.magnitude.val ≤ s.2.val then digit.magnitude.val else 0 : Nat) : Int)))
  · rintro ⟨out, e⟩ ⟨he, hout⟩
    simp only at he hout ⊢
    unfold mul.glv_lookup_loop.body
    rw [glv_entries_eq, bind_ok]
    split
    · have he16 : e.val < 16 := by scalar_tac
      step as ⟨c0, hc0⟩
      step as ⟨c1, hc1⟩
      step with _root_.ecc_field.choice_from_eq_spec c1 digit.magnitude as ⟨hit, hhit, hhiti⟩
      step as ⟨a, ha⟩
      obtain ⟨ent, hent, hem⟩ := ht e.val he16
      have hae : a = ent := by rw [ha]; exact get_of_some hent
      subst hae
      step with select_multP hout hem hit hhit as ⟨out1, hout1⟩
      step as ⟨e1, he1⟩
      have hcv : c0.val = e.val := by
        rw [hc0]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      refine ⟨by omega, multP_cast hout1 ?_, by omega⟩
      by_cases hh : hit.val = 0
      · have hne : digit.magnitude.val ≠ e.val + 1 := fun h =>
          (hhiti.mpr (UScalar.eq_of_val_eq (by omega))) hh
        rw [ite_eq_left hh]
        congr 2
        split <;> split <;> omega
      · have heq : digit.magnitude.val = e.val + 1 := by rw [← hhiti.mp hh]; omega
        rw [ite_eq_right hh, ite_eq_left (by omega), heq]
        push_cast; rfl
    · rw [WP.spec_ok]
      have : e.val = 16 := by scalar_tac
      rw [this, ite_eq_left hd] at hout
      exact ⟨rfl, hout⟩
  · refine ⟨by simp, multP_cast (multP_zero P identity_spec) ?_⟩
    split
    · rename_i h
      have : digit.magnitude.val = 0 := by simpa using h
      rw [this]; simp
    · simp

/-- A half's sign as a factor. -/
def signOf (c : _root_.ct_choice.choice.Choice) : Int := if c.val = 0 then 1 else -1

/-- The bit `glv_lookup` negates by: the digit's sign times the half's. -/
theorem xor_bit (a b : Std.U64) (ha : _root_.ecc_field.IsMask a) (hb : _root_.ecc_field.IsMask b) :
    ((a ^^^ b) &&& 1#u64).val = if (a.val = 0 ↔ b.val = 0) then 0 else 1 := by
  rw [UScalar.val_and, UScalar.val_xor]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> decide

/-- `glv_lookup`: the digit's multiple under the half's sign. -/
theorem glv_lookup_spec {P : Point Secp256k1.curve.F} {c : Int}
    {t : Array point.ProjectivePoint 16#usize} (ht : TabOk P c t) (digit : mul.SignedDigit)
    (hd : DigitOk32 digit) (flip : _root_.ct_choice.choice.Choice)
    (hf : _root_.ecc_field.IsMask flip) :
    mul.glv_lookup t digit flip ⦃ r => IsMult P r (c * (signOf flip * sdv digit)) ⦄ := by
  unfold mul.glv_lookup
  step with glv_lookup_loop_spec ht digit hd.1 as ⟨d1, out, hd1, hout⟩
  subst hd1
  unfold _root_.ct_choice.choice.Choice.mask
  simp only [bind_ok]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have h3 : i3.val = if (d1.negative.val = 0 ↔ flip.val = 0) then 0 else 1 := by
    rw [← xor_bit _ _ hd.2 hf, hi3, UScalar.val_and, hi2, UScalar.val_and]
  step with _root_.ecc_field.choice_from_bit_spec i3 (by rw [h3]; split <;> omega) as ⟨ng, hng, hngi⟩
  step with neg_multP hout as ⟨pp, hpp⟩
  apply spec_mono (select_multP hout hpp ng hng)
  intro r hr
  refine multP_cast hr ?_
  rw [h3] at hngi
  unfold signOf sdv
  by_cases h1 : d1.negative.val = 0 <;> by_cases h2 : flip.val = 0 <;>
    simp only [h1, h2, if_true, if_false, iff_true, iff_false, iff_self, not_true] at hngi ⊢ <;>
    (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]) <;> ring

theorem double_glv_window_spec {P : Point Secp256k1.curve.F} (acc : point.ProjectivePoint) (z : Int)
    (hacc : IsMult P acc z) : mul.double_glv_window acc ⦃ r => IsMult P r (32 * z) ⦄ := by
  unfold mul.double_glv_window mul.double_glv_window_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 5 - s.2.val)
    (fun s => s.2.val ≤ 5 ∧ IsMult P s.1 (2^s.2.val * z))
  · rintro ⟨out, k⟩ ⟨hk, hout⟩
    simp only at hk hout ⊢
    unfold mul.double_glv_window_loop.body
    rw [glv_window_bits_eq]
    split
    · step with double_multP hout as ⟨o1, ho1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, multP_cast ho1 ?_, by scalar_tac⟩
      rw [show k1.val = k.val + 1 by scalar_tac, pow_succ]; ring
    · rw [WP.spec_ok]
      have : k.val = 5 := by scalar_tac
      rw [this] at hout
      exact multP_cast hout (by norm_num)
  · exact ⟨by simp, multP_cast hacc (by simp)⟩

/-- `add_glv_window` adds both halves' digits. -/
theorem add_glv_window_spec {P : Point Secp256k1.curve.F} {acc : point.ProjectivePoint} {z : Int}
    (hacc : IsMult P acc z) {t0 t1 : Array point.ProjectivePoint 16#usize} (h0 : TabOk P 1 t0)
    (h1 : TabOk P lam t1) {d0 d1 : Array mul.SignedDigit 26#usize}
    (hd0 : ∀ j < 26, DigitOk32 (gAt d0 j)) (hd1 : ∀ j < 26, DigitOk32 (gAt d1 j))
    {s0 s1 : _root_.ct_choice.choice.Choice} (hs0 : _root_.ecc_field.IsMask s0)
    (hs1 : _root_.ecc_field.IsMask s1) (w : Std.Usize) (hw : w.val < 26) :
    mul.add_glv_window acc (Array.make 2#usize [t0, t1]) (Array.make 2#usize [d0, d1])
      (Array.make 2#usize [s0, s1]) w
      ⦃ r => IsMult P r (z + signOf s0 * sdv (gAt d0 w.val) + lam * (signOf s1 * sdv (gAt d1 w.val))) ⦄ := by
  have hg (d : Array mul.SignedDigit 26#usize) (h : w.val < d.val.length) : d.val[w.val] = gAt d w.val := by
    unfold gAt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  unfold mul.add_glv_window
  step as ⟨a, ha⟩
  step as ⟨a1, ha1⟩
  have e0 : a = t0 := ha
  have e1 : a1 = d0 := ha1
  subst e0 e1
  step as ⟨sd, hsd⟩
  rw [hg] at hsd
  step as ⟨c, hc⟩
  have e2 : c = s0 := hc
  subst e2
  step with glv_lookup_spec h0 sd (by rw [hsd]; exact hd0 _ hw) c hs0 as ⟨pp, hpp⟩
  step with add_multP hacc hpp as ⟨acc1, hacc1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  have e3 : a2 = t1 := ha2
  have e4 : a3 = d1 := ha3
  subst e3 e4
  step as ⟨sd1, hsd1⟩
  rw [hg] at hsd1
  step as ⟨c1, hc1⟩
  have e5 : c1 = s1 := hc1
  subst e5
  step with glv_lookup_spec h1 sd1 (by rw [hsd1]; exact hd1 _ hw) c1 hs1 as ⟨pp1, hpp1⟩
  apply spec_mono (add_multP hacc1 hpp1)
  intro r hr
  exact multP_cast hr (by rw [hsd, hsd1]; ring)

/-- The digits from `w` up, in Horner form. -/
def gTail (d : Array mul.SignedDigit 26#usize) (w : Nat) : Int :=
  ∑ j ∈ Finset.range (26 - w), sdv (gAt d (w + j)) * 32^j

theorem gTail_step (d : Array mul.SignedDigit 26#usize) (w : Nat) (hw : w < 26) :
    gTail d w = 32 * gTail d (w + 1) + sdv (gAt d w) := by
  unfold gTail
  rw [show 26 - w = (26 - (w + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_zero, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show w + (j + 1) = w + 1 + j by ring, pow_succ]; ring

theorem gTail_zero (d : Array mul.SignedDigit 26#usize) : gTail d 0 = gSum d 26 := by
  unfold gTail gSum; simp

/-- A signed half is its sign times its magnitude. -/
theorem sign_natAbs (c : _root_.ct_choice.choice.Choice) (z : Int) (h : c.val ≠ 0 ↔ z < 0) :
    signOf c * (z.natAbs : Int) = z := by
  unfold signOf
  split
  · rename_i h0
    have : ¬ z < 0 := fun hz => h.mpr hz h0
    omega
  · rename_i h0
    have := h.mp h0
    omega

/-- A split scalar's two halves make the scalar's multiple. -/
theorem split_smul {P : Point Secp256k1.curve.F} (hP : OnC P) {k : Nat} {z1 z2 : Int}
    (h : SplitOf k z1 z2) {r : point.ProjectivePoint} (hr : IsMult P r (z1 + z2 * lam)) :
    PointRepr r (Secp256k1.curve.smul k P) := by
  obtain ⟨R, hR, hRc, hRι⟩ := hr.ex
  have : R = Secp256k1.curve.smul k P := by
    apply ι_inj hRc (onC_smul hP _)
    rw [hRι, ι_smul hP, ← natCast_zsmul]
    exact (zsmul_congr h.1).symm
  rwa [← this]

/-- **`mul_variable` is the specification's `k P`** for every point `P` of the curve. -/
theorem mul_variable_spec {base : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hb : PointRepr base P) (hP : OnC P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : Secp256k1.Fn) (hk : ReprS k a) :
    mul.mul_variable base k ⦃ r => PointRepr r (Secp256k1.curve.smul a.val P) ⦄ := by
  unfold mul.mul_variable
  step with split_spec k a hk as ⟨r1, r2, z1, z2, hsp, hr1, hr2⟩
  step with magnitude_spec r1 z1 hr1 hsp.2.1 as ⟨m1, n1, hm1, hn1, hs1⟩
  step with magnitude_spec r2 z2 hr2 hsp.2.2 as ⟨m2, n2, hm2, hn2, hs2⟩
  step with glv_multiples_spec hb hP as ⟨t, ht⟩
  step with endomorphism_spec ht as ⟨t2, ht2⟩
  rw [mul_one] at ht2
  step with glv_digits_spec m1 (by rw [hm1]; exact hsp.2.1) as ⟨d1, hd1, hv1⟩
  step with glv_digits_spec m2 (by rw [hm2]; exact hsp.2.2) as ⟨d2, hd2, hv2⟩
  rw [glv_digits_eq]
  step as ⟨i, hi⟩
  have hi25 : i.val = 25 := by omega
  step with add_glv_window_spec (multP_zero P identity_spec) ht ht2 hd1 hd2 hn1 hn2 i (by omega) as
    ⟨acc, hacc⟩
  unfold mul.mul_variable_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => s.2.val)
    (fun s => s.2.val ≤ 25 ∧ IsMult P s.1
      (signOf n1 * gTail d1 s.2.val + lam * (signOf n2 * gTail d2 s.2.val)))
  · rintro ⟨acc, w⟩ ⟨hw, hacc⟩
    simp only at hw hacc ⊢
    unfold mul.mul_variable_loop.body
    split
    · step as ⟨w1, hw1⟩
      step with double_glv_window_spec acc _ hacc as ⟨acc1, hacc1⟩
      step with add_glv_window_spec hacc1 ht ht2 hd1 hd2 hn1 hn2 w1 (by scalar_tac) as ⟨acc2, hacc2⟩
      refine ⟨by scalar_tac, multP_cast hacc2 ?_, by scalar_tac⟩
      rw [gTail_step d1 w1.val (by scalar_tac), gTail_step d2 w1.val (by scalar_tac),
        show w.val = w1.val + 1 by scalar_tac]
      ring
    · rw [WP.spec_ok]
      have : w.val = 0 := by scalar_tac
      rw [this, gTail_zero, gTail_zero, hv1, hv2, hm1, hm2, sign_natAbs _ _ hs1,
        sign_natAbs _ _ hs2] at hacc
      exact split_smul hP hsp (multP_cast hacc (by ring))
  · refine ⟨by show i.val ≤ 25; omega, multP_cast hacc ?_⟩
    simp only [hi25]
    rw [show gTail d1 25 = sdv (gAt d1 25) by simp [gTail],
      show gTail d2 25 = sdv (gAt d2 25) by simp [gTail]]
    ring

end ecc_k256
