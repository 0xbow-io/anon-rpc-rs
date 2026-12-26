/-
`double_mul_vartime` is `u₁ G + u₂ Q`: the shared chain of doublings over the four halves'
non-adjacent forms, with the digits and tables of `EccK256.Proofs.MulDouble`.
-/
import EccK256.Proofs.MulDouble

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

namespace ecc_k256

theorem double_two {Q : Point Secp256k1.curve.F} {r : point.ProjectivePoint} {a b : Int}
    (h : IsTwo Q r a b) : point.ProjectivePoint.double r ⦃ s => IsTwo Q s (2 * a) (2 * b) ⦄ := by
  obtain ⟨R, hR, hRc, hRι⟩ := h.ex
  apply spec_mono (double_spec hR hRc)
  intro s hs
  refine ⟨_, hs, onCurve_add hRc hRc, ?_⟩
  rw [ι_add hRc hRc, hRι, two_mul, two_mul, add_zsmul, add_zsmul]
  abel

/-- The factor of half `h`: its sign, and `λ` for the second half. -/
def coef (neg : Array Bool 2#usize) (h : Nat) : Int :=
  (if h = 1 then (lam : Int) else 1) * sgn (neg.val.getD h false)

/-- Half `h`'s digits. -/
def nafOf (nafs : Array (Array Std.I8 129#usize) 2#usize) (h : Nat) : Array Std.I8 129#usize :=
  nafs.val.getD h (Array.repeat 129#usize 0#i8)

/-- What the first `h` halves add at one position. -/
def partSum (neg : Array Bool 2#usize) (nafs : Array (Array Std.I8 129#usize) 2#usize)
    (pos h : Nat) : Int :=
  ∑ i ∈ Finset.range h, coef neg i * nafD (nafOf nafs i) pos

theorem getD_of_get {α : Type} {n : Std.Usize} (a : Array α n) (i : Nat) (d : α)
    (h : i < a.val.length) : a.val[i] = a.val.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- `Q`'s odd multiples and their images under the endomorphism. -/
abbrev OddTables := Array (Array point.ProjectivePoint 8#usize) 2#usize

/-- The inner loop: both halves of both scalars at one position. -/
theorem inner_spec {Q : Point Secp256k1.curve.F} (bneg pneg : Array Bool 2#usize)
    (bnafs pnafs : Array (Array Std.I8 129#usize) 2#usize)
    (tables : OddTables)
    (hb : ∀ h < 2, NafDigits 7 (nafOf bnafs h)) (hp : ∀ h < 2, NafDigits 5 (nafOf pnafs h))
    (ht : ∀ h < 2, ∃ t, tables.val[h]? = some t ∧ TabOdd Q (if h = 1 then (lam : Int) else 1) t)
    (acc : point.ProjectivePoint) (started : Bool) (pos : Std.Usize) (hpos : pos.val < 129)
    {a b : Int} (hacc : IsTwo Q acc a b) (hst : started = false → a = 0 ∧ b = 0) :
    mul.double_mul_vartime_loop0_loop0 bneg pneg bnafs pnafs tables acc started pos 0#usize
      ⦃ r => IsTwo Q r.1 (a + partSum bneg bnafs pos.val 2) (b + partSum pneg pnafs pos.val 2) ∧
        (r.2 = false → a + partSum bneg bnafs pos.val 2 = 0 ∧
          b + partSum pneg pnafs pos.val 2 = 0) ⦄ := by
  unfold mul.double_mul_vartime_loop0_loop0
  apply loop.spec_decr_nat
    (fun (s : point.ProjectivePoint × Bool × Std.Usize) => 2 - s.2.2.val)
    (fun s => s.2.2.val ≤ 2 ∧
      IsTwo Q s.1 (a + partSum bneg bnafs pos.val s.2.2.val)
        (b + partSum pneg pnafs pos.val s.2.2.val) ∧
      (s.2.1 = false → a + partSum bneg bnafs pos.val s.2.2.val = 0 ∧
        b + partSum pneg pnafs pos.val s.2.2.val = 0))
  · rintro ⟨acc, st, h⟩ ⟨hh, hacc, hst⟩
    simp only at hh hacc hst ⊢
    unfold mul.double_mul_vartime_loop0_loop0.body
    split
    · have hh2 : h.val < 2 := by scalar_tac
      step as ⟨nb, hnb⟩
      have enb : nb = nafOf bnafs h.val := by
        rw [hnb]; exact getD_of_get _ _ _ _
      step as ⟨d, hd⟩
      have hdv : d.val = nafD (nafOf bnafs h.val) pos.val := by
        rw [hd, getD_of_get nb pos.val 0#i8, enb]; rfl
      have hA : ∀ neg nafs, partSum neg nafs pos.val (h.val + 1) =
          partSum neg nafs pos.val h.val + coef neg h.val * nafD (nafOf nafs h.val) pos.val :=
        fun _ _ => Finset.sum_range_succ _ _
      apply WP.spec_bind (Pₘ := fun r : point.ProjectivePoint × Bool =>
        IsTwo Q r.1 (a + partSum bneg bnafs pos.val (h.val + 1)) (b + partSum pneg pnafs pos.val h.val) ∧
        (r.2 = false → a + partSum bneg bnafs pos.val (h.val + 1) = 0 ∧
          b + partSum pneg pnafs pos.val h.val = 0))
      · split
        · rename_i hne
          have hd0 : nafD (nafOf bnafs h.val) pos.val ≠ 0 := by
            rw [← hdv]; intro h0
            exact (bne_iff_ne.mp hne) (IScalar.eq_of_val_eq (by rw [h0]; rfl))
          obtain ⟨ho, hl⟩ := (hb h.val hh2 pos.val hpos).resolve_left hd0
          rw [← hdv] at ho hl
          step as ⟨nn, hnn⟩
          rw [getD_of_get bneg h.val false] at hnn
          step with add_base_digit_spec hacc d ho hl as ⟨r, hr⟩
          refine ⟨isTwo_cast hr ?_ rfl, by simp⟩
          rw [hA, coef, ← hdv, ← hnn]
          have hc : (if decide (h = 1#usize) = true then (lam : Int) else 1) =
              if h.val = 1 then (lam : Int) else 1 := by
            have : (h = 1#usize) ↔ h.val = 1 := by
              rw [UScalar.eq_equiv]; simp
            simp only [decide_eq_true_eq, this]
          rw [hc]; ring
        · rename_i heq
          have hd0 : nafD (nafOf bnafs h.val) pos.val = 0 := by
            rw [← hdv]
            have := bne_eq_false_iff_eq.mp (Bool.not_eq_true _ ▸ heq)
            rw [this]; rfl
          rw [WP.spec_ok, hA, hd0, mul_zero, add_zero]
          exact ⟨hacc, hst⟩
      rintro ⟨acc1, st1⟩ ⟨hacc1, hst1⟩
      simp only at hacc1 hst1 ⊢
      step as ⟨np, hnp⟩
      have enp : np = nafOf pnafs h.val := by
        rw [hnp]; exact getD_of_get _ _ _ _
      step as ⟨d1, hd1⟩
      have hdv1 : d1.val = nafD (nafOf pnafs h.val) pos.val := by
        rw [hd1, getD_of_get np pos.val 0#i8, enp]; rfl
      apply WP.spec_bind (Pₘ := fun r : point.ProjectivePoint × Bool =>
        IsTwo Q r.1 (a + partSum bneg bnafs pos.val (h.val + 1))
          (b + partSum pneg pnafs pos.val (h.val + 1)) ∧
        (r.2 = false → a + partSum bneg bnafs pos.val (h.val + 1) = 0 ∧
          b + partSum pneg pnafs pos.val (h.val + 1) = 0))
      · split
        · rename_i hne
          have hd0 : nafD (nafOf pnafs h.val) pos.val ≠ 0 := by
            rw [← hdv1]; intro h0
            exact (bne_iff_ne.mp hne) (IScalar.eq_of_val_eq (by rw [h0]; rfl))
          obtain ⟨ho, hl⟩ := (hp h.val hh2 pos.val hpos).resolve_left hd0
          rw [← hdv1] at ho hl
          step as ⟨tt, htt⟩
          obtain ⟨t', ht', hto⟩ := ht h.val hh2
          have ett : tt = t' := by rw [htt]; exact get_of_some ht'
          subst ett
          step as ⟨nn, hnn⟩
          rw [getD_of_get pneg h.val false] at hnn
          step with add_point_digit_spec hacc1 hto d1 ho hl as ⟨r, hr⟩
          refine ⟨isTwo_cast hr rfl ?_, by simp⟩
          rw [hA, coef, ← hdv1, ← hnn]; ring
        · rename_i heq
          have hd0 : nafD (nafOf pnafs h.val) pos.val = 0 := by
            rw [← hdv1]
            have := bne_eq_false_iff_eq.mp (Bool.not_eq_true _ ▸ heq)
            rw [this]; rfl
          rw [WP.spec_ok, hA pneg pnafs, hd0, mul_zero, add_zero]
          exact ⟨hacc1, hst1⟩
      rintro ⟨acc2, st2⟩ ⟨hacc2, hst2⟩
      simp only at hacc2 hst2 ⊢
      step as ⟨h1, hh1⟩
      rw [hh1]
      exact ⟨by omega, hacc2, hst2, by omega⟩
    · rw [WP.spec_ok]
      have : h.val = 2 := by scalar_tac
      rw [this] at hacc hst
      exact ⟨hacc, hst⟩
  · refine ⟨by simp, ?_, ?_⟩
    · simpa [partSum] using hacc
    · simpa [partSum] using hst

/-- The halves' digits from `t` up, with signs and `λ`. -/
def hiSum (neg : Array Bool 2#usize) (nafs : Array (Array Std.I8 129#usize) 2#usize) (t : Nat) :
    Int :=
  ∑ i ∈ Finset.range 2, coef neg i * nafHi (nafOf nafs i) t

theorem hiSum_step (neg : Array Bool 2#usize) (nafs : Array (Array Std.I8 129#usize) 2#usize)
    (t : Nat) (ht : t < 129) : hiSum neg nafs t = 2 * hiSum neg nafs (t + 1) + partSum neg nafs t 2 := by
  unfold hiSum partSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, nafHi_step _ t ht]
  ring

/-- The whole chain. -/
theorem chain_spec {Q : Point Secp256k1.curve.F} (bneg pneg : Array Bool 2#usize)
    (bnafs pnafs : Array (Array Std.I8 129#usize) 2#usize)
    (tables : OddTables)
    (hb : ∀ h < 2, NafDigits 7 (nafOf bnafs h)) (hp : ∀ h < 2, NafDigits 5 (nafOf pnafs h))
    (ht : ∀ h < 2, ∃ t, tables.val[h]? = some t ∧ TabOdd Q (if h = 1 then (lam : Int) else 1) t) :
    mul.double_mul_vartime_loop0 bneg pneg bnafs pnafs tables point.ProjectivePoint.IDENTITY false
      mul.NAF_DIGITS ⦃ r => IsTwo Q r (hiSum bneg bnafs 0) (hiSum pneg pnafs 0) ⦄ := by
  have hnd : mul.NAF_DIGITS.val = 129 := by unfold mul.NAF_DIGITS; rfl
  unfold mul.double_mul_vartime_loop0
  apply loop.spec_decr_nat
    (fun (s : point.ProjectivePoint × Bool × Std.Usize) => s.2.2.val)
    (fun s => s.2.2.val ≤ 129 ∧
      IsTwo Q s.1 (hiSum bneg bnafs s.2.2.val) (hiSum pneg pnafs s.2.2.val) ∧
      (s.2.1 = false → hiSum bneg bnafs s.2.2.val = 0 ∧ hiSum pneg pnafs s.2.2.val = 0))
  · rintro ⟨acc, st, p⟩ ⟨hpl, hacc, hst⟩
    simp only at hpl hacc hst ⊢
    unfold mul.double_mul_vartime_loop0.body
    split
    · step as ⟨p1, hp1⟩
      have hpp : p.val = p1.val + 1 := by scalar_tac
      rw [hpp] at hacc hst
      apply WP.spec_bind (Pₘ := fun r : point.ProjectivePoint =>
        IsTwo Q r (2 * hiSum bneg bnafs (p1.val + 1)) (2 * hiSum pneg pnafs (p1.val + 1)))
      · split
        · exact double_two hacc
        · rename_i hs
          obtain ⟨h0, h1⟩ := hst (by simpa using hs)
          rw [WP.spec_ok]
          exact isTwo_cast hacc (by rw [h0]; rfl) (by rw [h1]; rfl)
      intro acc1 hacc1
      step with inner_spec bneg pneg bnafs pnafs tables hb hp ht acc1 st p1 (by omega) hacc1
        (fun h => by obtain ⟨h0, h1⟩ := hst h; rw [h0, h1]; exact ⟨rfl, rfl⟩) as
        ⟨acc2, st2, hacc2, hst2⟩
      rw [← hiSum_step _ _ _ (by omega), ← hiSum_step _ _ _ (by omega)] at hacc2 hst2
      exact ⟨by omega, hacc2, hst2, by omega⟩
    · rw [WP.spec_ok]
      have : p.val = 0 := by scalar_tac
      rw [this] at hacc
      exact hacc
  · simp only [hnd]
    have hz : ∀ neg nafs, hiSum neg nafs 129 = 0 := by
      intro neg nafs
      unfold hiSum
      apply Finset.sum_eq_zero
      intro i _
      rw [nafHi_of_zeros _ 129 (fun j hj hj' => absurd hj' (by omega)), mul_zero]
    rw [hz, hz]
    refine ⟨le_refl _, ⟨.infinity, identity_spec, onC_inf, ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
    rw [ι_inf, zero_zsmul, zero_zsmul, add_zero]

/-- `split_magnitudes` gives both halves as magnitudes below `2^128` and signs. -/
theorem split_magnitudes_spec (k : FeS) (d : Secp256k1.Fn) (hk : ReprS k d) :
    mul.split_magnitudes k ⦃ r => ∃ z1 z2 : Int, SplitOf d.val z1 z2 ∧
      ∃ m1 m2 : Array Std.U64 4#usize, r.1.val = [m1, m2] ∧
        _root_.ecc_field.val m1 = z1.natAbs ∧ _root_.ecc_field.val m2 = z2.natAbs ∧
        sgn (r.2.val.getD 0 false) * (z1.natAbs : Int) = z1 ∧
        sgn (r.2.val.getD 1 false) * (z2.natAbs : Int) = z2 ⦄ := by
  unfold mul.split_magnitudes
  step with split_spec k d hk as ⟨r1, r2, z1, z2, hsp, hr1, hr2⟩
  step with magnitude_spec r1 z1 hr1 hsp.2.1 as ⟨m1, n1, hm1, hn1, hs1⟩
  step with magnitude_spec r2 z2 hr2 hsp.2.2 as ⟨m2, n2, hm2, hn2, hs2⟩
  step with to_bool_dec n1 as ⟨b1, hb1⟩
  step with to_bool_dec n2 as ⟨b2, hb2⟩
  have key : ∀ (c : _root_.ct_choice.choice.Choice) (z : Int) (b : Bool),
      b = decide (c.val ≠ 0) → (c.val ≠ 0 ↔ z < 0) → sgn b * (z.natAbs : Int) = z := by
    intro c z b hb h
    have hb' : b = decide (z < 0) := by rw [hb]; exact decide_eq_decide.mpr h
    unfold sgn
    by_cases hz : z < 0
    · rw [hb', ite_eq_left (by simpa using hz)]; omega
    · rw [hb', ite_eq_right (by simpa using hz)]; omega
  exact ⟨z1, z2, hsp, m1, m2, rfl, hm1, hm2, key _ _ _ hb1 hs1, key _ _ _ hb2 hs2⟩

theorem hiSum_zero (neg : Array Bool 2#usize) (n0 n1 : Array Std.I8 129#usize) (z0 z1 : Int)
    (h0 : nsum n0 = (z0.natAbs : Int)) (h1 : nsum n1 = (z1.natAbs : Int))
    (s0 : sgn (neg.val.getD 0 false) * (z0.natAbs : Int) = z0)
    (s1 : sgn (neg.val.getD 1 false) * (z1.natAbs : Int) = z1) :
    hiSum neg (Array.make 2#usize [n0, n1]) 0 = z0 + z1 * lam := by
  unfold hiSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, nafHi_zero]
  rw [show nafOf (Array.make 2#usize [n0, n1]) 0 = n0 from rfl,
    show nafOf (Array.make 2#usize [n0, n1]) 1 = n1 from rfl, h0, h1]
  unfold coef
  rw [ite_eq_right (by norm_num), ite_eq_left rfl]
  linear_combination s0 + (lam : Int) * s1

theorem nafOf_make0 (n0 n1 : Array Std.I8 129#usize) : nafOf (Array.make 2#usize [n0, n1]) 0 = n0 :=
  rfl

theorem nafOf_make1 (n0 n1 : Array Std.I8 129#usize) : nafOf (Array.make 2#usize [n0, n1]) 1 = n1 :=
  rfl

theorem both_digits {w : Nat} {n0 n1 : Array Std.I8 129#usize} (h0 : NafDigits w n0)
    (h1 : NafDigits w n1) : ∀ h < 2, NafDigits w (nafOf (Array.make 2#usize [n0, n1]) h) := by
  intro h hh
  rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
  · rw [nafOf_make0]; exact h0
  · rw [nafOf_make1]; exact h1

/-- The chain over four halves that split `a` and `b`. -/
theorem chain_smul_spec (a b : Nat) {Q : Point Secp256k1.curve.F} (hQ : OnC Q)
    (bn pn : Array Bool 2#usize) (n0 n1 n2 n3 : Array Std.I8 129#usize)
    (t t' : Array point.ProjectivePoint 8#usize) (ht : TabOdd Q 1 t) (ht' : TabOdd Q lam t')
    (hd0 : NafDigits 7 n0) (hd1 : NafDigits 7 n1) (hd2 : NafDigits 5 n2) (hd3 : NafDigits 5 n3)
    {y1 y2 z1 z2 : Int} (hs1 : SplitOf a y1 y2) (hs2 : SplitOf b z1 z2)
    (h0 : hiSum bn (Array.make 2#usize [n0, n1]) 0 = y1 + y2 * lam)
    (h1 : hiSum pn (Array.make 2#usize [n2, n3]) 0 = z1 + z2 * lam) :
    mul.double_mul_vartime_loop0 bn pn (Array.make 2#usize [n0, n1]) (Array.make 2#usize [n2, n3])
      (Array.make 2#usize [t, t']) point.ProjectivePoint.IDENTITY false mul.NAF_DIGITS
      ⦃ r => PointRepr r (Secp256k1.curve.add (Secp256k1.curve.smul a Secp256k1.curve.g)
        (Secp256k1.curve.smul b Q)) ⦄ := by
  apply spec_mono (chain_spec (Q := Q) bn pn _ _ _ (both_digits hd0 hd1) (both_digits hd2 hd3) (by
    intro h hh
    rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl
    · exact ⟨t, rfl, ht⟩
    · exact ⟨t', rfl, ht'⟩))
  intro r hr
  rw [h0, h1] at hr
  obtain ⟨R, hR, hRc, hRι⟩ := hr.ex
  have : R = Secp256k1.curve.add
      (Secp256k1.curve.smul a Secp256k1.curve.g) (Secp256k1.curve.smul b Q) := by
    apply ι_inj hRc (onCurve_add (onC_smul onC_g _) (onC_smul hQ _))
    rw [hRι, ι_add (onC_smul onC_g _) (onC_smul hQ _), ι_smul onC_g, ι_smul hQ, ← natCast_zsmul,
      ← natCast_zsmul, zsmul_congr hs1.1, zsmul_congr hs2.1]
  rwa [← this]

/-- **`double_mul_vartime` is the specification's `u₁ G + u₂ Q`** for every point `Q` of the
curve. -/
theorem double_mul_vartime_spec (u1 u2 : FeS) (a b : Secp256k1.Fn) (h1 : ReprS u1 a)
    (h2 : ReprS u2 b) {q : point.ProjectivePoint} {Q : Point Secp256k1.curve.F}
    (hq : PointRepr q Q) (hQ : OnC Q) :
    mul.double_mul_vartime u1 u2 q ⦃ r => PointRepr r (Secp256k1.curve.add
      (Secp256k1.curve.smul a.val Secp256k1.curve.g) (Secp256k1.curve.smul b.val Q)) ⦄ := by
  unfold mul.double_mul_vartime
  step with split_magnitudes_spec u1 a h1 as
    ⟨bh, bn, y1, y2, hs1, m1, m2, hbh, hm1, hm2, hg1, hg2⟩
  step with split_magnitudes_spec u2 b h2 as
    ⟨ph, pn, z1, z2, hs2, m3, m4, hph, hm3, hm4, hg3, hg4⟩
  have w7 : mul.BASE_NAF_WIDTH.val = 7 := by unfold mul.BASE_NAF_WIDTH; simp
  have w5 : mul.POINT_NAF_WIDTH.val = 5 := by unfold mul.POINT_NAF_WIDTH; simp
  step as ⟨x0, hx0⟩
  have e0 : x0 = m1 := by rw [hx0]; simp [hbh]
  step with naf_spec x0 (by rw [e0, hm1]; exact hs1.2.1) mul.BASE_NAF_WIDTH (by omega) (by omega) as
    ⟨n0, hn0, hd0⟩
  step as ⟨x1, hx1⟩
  have e1 : x1 = m2 := by rw [hx1]; simp [hbh]
  step with naf_spec x1 (by rw [e1, hm2]; exact hs1.2.2) mul.BASE_NAF_WIDTH (by omega) (by omega) as
    ⟨n1, hn1, hd1⟩
  step as ⟨x2, hx2⟩
  have e2 : x2 = m3 := by rw [hx2]; simp [hph]
  step with naf_spec x2 (by rw [e2, hm3]; exact hs2.2.1) mul.POINT_NAF_WIDTH (by omega) (by omega) as
    ⟨n2, hn2, hd2⟩
  step as ⟨x3, hx3⟩
  have e3 : x3 = m4 := by rw [hx3]; simp [hph]
  step with naf_spec x3 (by rw [e3, hm4]; exact hs2.2.2) mul.POINT_NAF_WIDTH (by omega) (by omega) as
    ⟨n3, hn3, hd3⟩
  step with point_odd_spec hq hQ as ⟨t, ht⟩
  step with endomorphism_odd_spec ht as ⟨t', ht'⟩
  rw [e0, hm1] at hn0
  rw [e1, hm2] at hn1
  rw [e2, hm3] at hn2
  rw [e3, hm4] at hn3
  rw [w7] at hd0 hd1
  rw [w5] at hd2 hd3
  rw [mul_one] at ht'
  exact chain_smul_spec a.val b.val hQ bn pn n0 n1 n2 n3 t t' ht ht' hd0 hd1 hd2 hd3 hs1 hs2
    (hiSum_zero bn n0 n1 y1 y2 hn0 hn1 hg1 hg2) (hiSum_zero pn n2 n3 z1 z2 hn2 hn3 hg3 hg4)

end ecc_k256
