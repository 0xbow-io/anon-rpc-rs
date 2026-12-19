/-
The remaining point operations of `src/edwards.rs` on the 64-bit backend: the identity,
`select`, `sub`, `ct_eq`, `is_identity`, `mul_by_cofactor`, `is_small_order`, and the
variable-base `mul` with its 4-bit fixed windows (`multiples`, `lookup`), against `[k]P`.
-/
import Ecc25519.Proofs.EdwardsGroup
import Ecc25519.Proofs.EdwardsDecode

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

theorem guard_set_spec' : ecc_field.dit.dit_state.Guard.set ⦃ _ => True ⦄ := by
  unfold ecc_field.dit.dit_state.Guard.set
  exact (WP.spec_ok (p := fun _ => True) (() : ecc_field.dit.dit_state.Guard)).mpr trivial

theorem identity_repr : PtRepr edwards.EdwardsPoint.IDENTITY O := by
  unfold edwards.EdwardsPoint.IDENTITY
  refine ⟨onE_O, 1, one_ne_zero, ?_, ?_, one_elem, ?_⟩
  · simpa [O] using zero_elem
  · simpa [O] using one_elem
  · simpa [O] using zero_elem

theorem pt_select_spec (a b : edwards.EdwardsPoint) (c : _root_.ct_choice.choice.Choice)
    (hc : _root_.ecc_field.IsMask c) :
    edwards.EdwardsPoint.select a b c ⦃ r => r = if c.val = 0 then a else b ⦄ := by
  unfold edwards.EdwardsPoint.select
  step with fe_select_spec a.x b.x c hc as ⟨x, hx⟩
  step with fe_select_spec a.y b.y c hc as ⟨y, hy⟩
  step with fe_select_spec a.z b.z c hc as ⟨z, hz⟩
  step with fe_select_spec a.t b.t c hc as ⟨t, ht⟩
  by_cases h : c.val = 0 <;> simp_all

theorem sub_spec {a b : edwards.EdwardsPoint} {P Q : Pt} (ha : PtRepr a P) (hb : PtRepr b Q) :
    edwards.EdwardsPoint.sub a b ⦃ r => PtRepr r (addE dE P (negE Q)) ⦄ := by
  unfold edwards.EdwardsPoint.sub
  step with neg_spec hb as ⟨n, hn⟩
  exact add_spec ha hn

/-- `ct_eq`: set exactly when the two projective points are the same affine point. -/
theorem pt_ct_eq_spec {a b : edwards.EdwardsPoint} {P Q : Pt} (ha : ProjRepr a P)
    (hb : ProjRepr b Q) : edwards.EdwardsPoint.ct_eq a b ⦃ c => Ch c (P = Q) ⦄ := by
  obtain ⟨-, Z1, hz1, hx1, hy1, hzz1⟩ := ha
  obtain ⟨-, Z2, hz2, hx2, hy2, hzz2⟩ := hb
  unfold edwards.EdwardsPoint.ct_eq
  step with fe_mul hx1 hzz2 as ⟨f, hf⟩
  step with fe_mul hx2 hzz1 as ⟨f1, hf1⟩
  step with fe_ct_eq hf hf1 as ⟨cx, hcx⟩
  step with fe_mul hy1 hzz2 as ⟨f2, hf2⟩
  step with fe_mul hy2 hzz1 as ⟨f3, hf3⟩
  step with fe_ct_eq hf2 hf3 as ⟨cy, hcy⟩
  apply WP.spec_mono (ch_and_spec hcx hcy)
  rintro c ⟨hm, hc⟩
  refine ⟨hm, hc.trans ?_⟩
  have hz : Z1 * Z2 ≠ 0 := mul_ne_zero hz1 hz2
  constructor
  · rintro ⟨h1, h2⟩
    have ex : P.x = Q.x := mul_right_cancel₀ hz (by linear_combination h1)
    have ey : P.y = Q.y := mul_right_cancel₀ hz (by linear_combination h2)
    cases P; cases Q; simp_all
  · rintro rfl
    exact ⟨by ring, by ring⟩

/-- `is_identity`: set exactly when the point is `(0, 1)`. -/
theorem is_identity_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : ProjRepr a P) :
    edwards.EdwardsPoint.is_identity a ⦃ c => Ch c (P = O) ⦄ := by
  obtain ⟨-, Z, hz, hx, hy, hzz⟩ := ha
  unfold edwards.EdwardsPoint.is_identity
  step with fe_is_zero hx as ⟨cx, hcx⟩
  step with fe_ct_eq hy hzz as ⟨cy, hcy⟩
  apply WP.spec_mono (ch_and_spec hcx hcy)
  rintro c ⟨hm, hc⟩
  refine ⟨hm, hc.trans ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have ex : P.x = 0 := (mul_eq_zero.mp h1).resolve_right hz
    have ey : P.y = 1 := mul_right_cancel₀ hz (by linear_combination h2)
    cases P; simp_all [O]
  · rintro rfl
    exact ⟨by simp [O], by simp [O]⟩

theorem cofactor_doublings : edwards.COFACTOR_DOUBLINGS = 3#usize := by
  unfold edwards.COFACTOR_DOUBLINGS; rfl

/-- `mul_by_cofactor`: three doublings, `[8]P`. -/
theorem mul_by_cofactor_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P) :
    edwards.EdwardsPoint.mul_by_cofactor a ⦃ r => PtRepr r (smulE 8 P) ⦄ := by
  have hP := ha.1
  unfold edwards.EdwardsPoint.mul_by_cofactor edwards.EdwardsPoint.mul_by_cofactor_loop
  apply loop.spec_decr_nat (fun (x : edwards.EdwardsPoint × Std.Usize) => 3 - x.2.val)
    (fun x => x.2.val ≤ 3 ∧ PtRepr x.1 (smulE (2 ^ x.2.val) P))
  · rintro ⟨out, i⟩ ⟨hi, hout⟩
    simp only at hi hout ⊢
    unfold edwards.EdwardsPoint.mul_by_cofactor_loop.body
    rw [cofactor_doublings]
    split
    · step with double_spec hout.proj as ⟨o, ho⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hi1, pow_succ, Nat.mul_comm, smul_mul hP, smul_two]
      exact ho
    · simp only [WP.spec_ok]
      have : i.val = 3 := by scalar_tac
      rw [this] at hout
      exact hout
  · exact ⟨by simp, by simpa [smul_one] using ha⟩

/-- `is_small_order`: set exactly when `[8]P` is the identity. -/
theorem is_small_order_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P) :
    edwards.EdwardsPoint.is_small_order a ⦃ c => Ch c (smulE 8 P = O) ⦄ := by
  unfold edwards.EdwardsPoint.is_small_order
  step with mul_by_cofactor_spec ha as ⟨r, hr⟩
  exact is_identity_spec hr.proj

/-! ## The variable-base multiplication -/

theorem window_entries : edwards.WINDOW_ENTRIES ⦃ n => n.val = 16 ⦄ := by
  unfold edwards.WINDOW_ENTRIES edwards.WINDOW_BITS
  have hb : 4 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  step as ⟨n, hn⟩
  rw [hn]
  have h16 : 16 < 2 ^ System.Platform.numBits :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb)
  simp only [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by rw [Usize.size]; simpa [Usize.numBits] using h16)

theorem windows : edwards.WINDOWS ⦃ n => n.val = 64 ⦄ := by
  unfold edwards.WINDOWS edwards.WINDOW_BITS
  step as ⟨n, hn⟩
  simp_all

/-- The table of `multiples`: entry `j` holds `[j]P`. -/
def TableRepr (table : Array edwards.EdwardsPoint 16#usize) (P : Pt) (n : Nat) : Prop :=
  ∀ j < n, PtRepr (table.val.getD j edwards.EdwardsPoint.IDENTITY) (smulE j P)

theorem multiples_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P) :
    edwards.multiples a ⦃ t => TableRepr t P 16 ⦄ := by
  unfold edwards.multiples edwards.multiples_loop
  apply loop.spec_decr_nat
    (fun (x : (Array edwards.EdwardsPoint 16#usize) × Std.Usize) => 16 - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 16 ∧ TableRepr x.1 P x.2.val)
  · rintro ⟨table, e⟩ ⟨he1, he, ht⟩
    simp only at he1 he ht ⊢
    unfold edwards.multiples_loop.body
    step with window_entries as ⟨n16, hn16⟩
    split
    · step as ⟨e1, he1'⟩
      step as ⟨ep, hep⟩
      have hep' : ep = table.val.getD e1.val edwards.EdwardsPoint.IDENTITY := by
        rw [hep, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [table.property]; scalar_tac)]; rfl
      step with add_spec (hep' ▸ ht e1.val (by scalar_tac)) ha as ⟨s, hs⟩
      step as ⟨t', ht'⟩
      step as ⟨e2, he2⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [ht', Array.set_val_eq, getD_set _ _ _ _ _ (by rw [table.property]; scalar_tac)]
      split_ifs with hje
      · have : smulE j P = addE dE (smulE e1.val P) P := by
          rw [hje, show e.val = e1.val + 1 by scalar_tac]; rfl
        rw [this]; exact hs
      · exact ht j (by scalar_tac)
    · simp only [WP.spec_ok]
      have : e.val = 16 := by scalar_tac
      rw [this] at ht
      exact ht
  · refine ⟨by simp, by simp, fun j hj => ?_⟩
    have : j = 0 := by simp at hj; omega
    subst this
    exact identity_repr

theorem lookup_spec (table : Array edwards.EdwardsPoint 16#usize) (P : Pt)
    (ht : TableRepr table P 16) (digit : Std.U64) (hd : digit.val < 16) :
    edwards.lookup table digit ⦃ r => PtRepr r (smulE digit.val P) ⦄ := by
  unfold edwards.lookup edwards.lookup_loop
  apply loop.spec_decr_nat (fun (x : edwards.EdwardsPoint × Std.Usize) => 16 - x.2.val)
    (fun x => x.2.val ≤ 16 ∧
      PtRepr x.1 (smulE (if digit.val < x.2.val then digit.val else 0) P))
  · rintro ⟨out, e⟩ ⟨he, hout⟩
    simp only at he hout ⊢
    unfold edwards.lookup_loop.body
    step with window_entries as ⟨n16, hn16⟩
    simp only [lift]
    split
    · step as ⟨ep, hep⟩
      have hep' : ep = table.val.getD e.val edwards.EdwardsPoint.IDENTITY := by
        rw [hep, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [table.property]; scalar_tac)]; rfl
      step with ch_from_eq_spec as ⟨c, hc⟩
      step with pt_select_spec out ep c hc.1 as ⟨o, ho⟩
      step as ⟨e1, he1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hcast : (UScalar.cast UScalarTy.U64 e).val = e.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      rw [ho, he1]
      by_cases hde : e.val = digit.val
      · have hc0 : c.val ≠ 0 := hc.2.mpr (by rw [hcast, hde])
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc0), ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hep', hde]
        exact ht digit.val hd
      · have hc0 : c.val = 0 := by
          by_contra h; exact hde (by rw [← hcast]; exact hc.2.mp h)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc0)]
        convert hout using 2
        by_cases hl : digit.val < e.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hl), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · simp only [WP.spec_ok]
      have : e.val = 16 := by scalar_tac
      rw [this, ite_eq_left_of_eq_true _ _ (eq_true hd)] at hout
      exact hout
  · exact ⟨by simp, by
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))]; exact identity_repr⟩

/-- Window `w` of `k`: bits `4w` to `4w + 3`. -/
theorem nibble (k : Array Std.U8 32#usize) (w : Nat) :
    ((k.val.getD (w / 2) 0#u8).val >>> (4 * (w % 2))) % 16 = leNat k / 16 ^ w % 16 := by
  have hb := leNat_byte k (w / 2)
  rw [← hb, Nat.shiftRight_eq_div_pow]
  have h16 : (16 : Nat) ^ w = 2 ^ (8 * (w / 2)) * 2 ^ (4 * (w % 2)) := by
    rw [← pow_add, show (16 : Nat) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; omega
  rw [h16, ← Nat.div_div_eq_div_mul]
  generalize leNat k / 2 ^ (8 * (w / 2)) = m
  rcases Nat.mod_two_eq_zero_or_one w with h | h <;> rw [h] <;> simp
  omega

/-- `mul`: `[k]P` for the 256-bit little-endian `k`, by 64 windows of 4 bits from the top. -/
theorem mul_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P)
    (k : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.mul a k ⦃ r => PtRepr r (smulE (leNat k) P) ⦄ := by
  have hP := ha.1
  unfold edwards.EdwardsPoint.mul
  step with guard_set_spec'
  step with multiples_spec ha as ⟨table, ht⟩
  step with windows as ⟨n64, hn64⟩
  unfold edwards.EdwardsPoint.mul_loop
  apply loop.spec_decr_nat (fun (x : edwards.EdwardsPoint × Std.Usize) => x.2.val)
    (fun x => x.2.val ≤ 64 ∧ PtRepr x.1 (smulE (leNat k / 16 ^ x.2.val) P))
  · rintro ⟨acc, w⟩ ⟨hw, hacc⟩
    simp only at hw hacc ⊢
    unfold edwards.EdwardsPoint.mul_loop.body
    split
    · step as ⟨w1, hw1⟩
      step with double_spec hacc.proj as ⟨d1, hd1⟩
      rw [← smul_two, ← smul_mul hP] at hd1
      step with double_spec hd1.proj as ⟨d2, hd2⟩
      rw [← smul_two, ← smul_mul hP] at hd2
      step with double_spec hd2.proj as ⟨d3, hd3⟩
      rw [← smul_two, ← smul_mul hP] at hd3
      step with double_spec hd3.proj as ⟨d4, hd4⟩
      rw [← smul_two, ← smul_mul hP] at hd4
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      simp only [lift, bind_ok]
      have hdig : (core.convert.num.FromU64U8.from (i4 &&& 15#u8)).val =
          leNat k / 16 ^ w1.val % 16 := by
        rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_and,
          show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hi4, hi3, hi2,
          ← nibble k w1.val]
        congr 3
        rw [hi1, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [k.property]; scalar_tac)]
        simp [hi]
      step with lookup_spec table P ht _ (by rw [hdig]; omega) as ⟨l, hl⟩
      step with add_spec hd4 hl as ⟨s, hs⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hq : leNat k / 16 ^ w1.val = 16 * (leNat k / 16 ^ w.val) + leNat k / 16 ^ w1.val % 16 := by
        have : w.val = w1.val + 1 := by scalar_tac
        rw [this, pow_succ, ← Nat.div_div_eq_div_mul]
        omega
      rw [← smul_add hP] at hs
      convert hs using 2
      rw [hdig]
      omega
    · simp only [WP.spec_ok]
      have : w.val = 0 := by scalar_tac
      rw [this] at hacc
      simpa using hacc
  · refine ⟨by simp only; omega, ?_⟩
    simp only
    rw [hn64]
    have : leNat k / 16 ^ 64 = 0 := by
      have := scalar.leNat_lt k
      simp only [show (32#usize).val = 32 from rfl] at this
      apply Nat.div_eq_of_lt
      simpa using this
    rw [this]
    exact identity_repr

/-! ## Against the specification's group law -/

/-- `mul` computes the specification's `[k]Q`. -/
theorem mul_curve_spec {a : edwards.EdwardsPoint} {Q : Ed25519.Point} (ha : PtRepr a (toPt Q))
    (k : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.mul a k ⦃ r => PtRepr r (toPt (Ed25519.curve.smul (leNat k) Q)) ⦄ := by
  rw [smul_spec Q ha.1]
  exact mul_spec ha k

/-- `is_small_order` decides the specification's `isSmallOrder`. -/
theorem is_small_order_curve_spec {a : edwards.EdwardsPoint} {Q : Ed25519.Point}
    (ha : PtRepr a (toPt Q)) :
    edwards.EdwardsPoint.is_small_order a ⦃ c => Ch c (Ed25519.curve.isSmallOrder Q = true) ⦄ := by
  apply WP.spec_mono (is_small_order_spec ha)
  rintro c ⟨hm, hc⟩
  refine ⟨hm, hc.trans ?_⟩
  have h8 : Ed25519.curve.h = 8 := rfl
  rw [EdwardsCurve.isSmallOrder, h8, decide_eq_true_iff, ← smul_spec Q ha.1 8]
  constructor
  · intro h
    exact toPt_injective (h.trans toPt_identity.symm)
  · intro h
    rw [h, toPt_identity]; rfl

/-- `sub` computes the specification's `P + (−Q)`. -/
theorem sub_curve_spec {a b : edwards.EdwardsPoint} {P Q : Ed25519.Point} (ha : PtRepr a (toPt P))
    (hb : PtRepr b (toPt Q)) :
    edwards.EdwardsPoint.sub a b ⦃ r =>
      PtRepr r (toPt (Ed25519.curve.add P (Ed25519.curve.neg Q))) ⦄ := by
  rw [toPt_add, toPt_neg]
  exact sub_spec ha hb

end ecc_25519
