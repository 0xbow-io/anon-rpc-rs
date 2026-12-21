/-
The remaining point operations of `src/edwards.rs` on the 64-bit backend: the identity,
`select`, `sub`, `ct_eq`, `is_identity`, `mul_by_cofactor`, `is_small_order`, the projective
Niels points, and the variable-base `mul` with its signed 4-bit windows (`offset_scalar`,
`signed_multiples`, `signed_lookup`), against `[k]P`.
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

/-! ## Projective Niels points -/

/-- `n` holds `P` as `(Y + X, Y − X, Z, 2 d T)` with `T = XY/Z`. -/
def PNRepr (n : edwards.ProjectiveNiels) (P : Pt) : Prop :=
  OnE dE P ∧ ∃ Z : F, Z ≠ 0 ∧ Elem n.y_plus_x ((P.y + P.x) * Z) ∧
    Elem n.y_minus_x ((P.y - P.x) * Z) ∧ Elem n.z Z ∧ Elem n.t2d (P.x * P.y * Z * (2 * dE))

theorem pniels_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P) :
    edwards.EdwardsPoint.niels a ⦃ n => PNRepr n P ⦄ := by
  obtain ⟨hP, Z, hZ, hx, hy, hz, ht⟩ := ha
  unfold edwards.EdwardsPoint.niels
  step with fe_add hy hx as ⟨s, hs⟩
  step with fe_sub hy hx as ⟨d, hd⟩
  step with d2_spec as ⟨d2, hd2⟩
  step with fe_mul ht hd2 as ⟨t, htt⟩
  refine ⟨hP, Z, hZ, ?_, ?_, hz, htt⟩
  · convert hs using 1; ring
  · convert hd using 1; ring

theorem pn_neg_spec {n : edwards.ProjectiveNiels} {P : Pt} (h : PNRepr n P) :
    edwards.ProjectiveNiels.neg n ⦃ r => PNRepr r (negE P) ⦄ := by
  obtain ⟨hP, Z, hZ, hp, hm, hz, ht⟩ := h
  unfold edwards.ProjectiveNiels.neg
  step with fe_neg ht as ⟨t, htt⟩
  refine ⟨onE_neg hP, Z, hZ, ?_, ?_, hz, ?_⟩
  · unfold negE; simp only; convert hm using 1; ring
  · unfold negE; simp only; convert hp using 1; ring
  · unfold negE; simp only; convert htt using 1; ring

theorem add_niels_completed_spec {a : edwards.EdwardsPoint} {q : edwards.ProjectiveNiels}
    {P Q : Pt} (ha : PtRepr a P) (hq : PNRepr q Q) :
    edwards.EdwardsPoint.add_niels_completed a q ⦃ c => CRepr c (addE dE P Q) ⦄ := by
  obtain ⟨hP, Z1, hz1, hx1, hy1, hzz1, ht1⟩ := ha
  obtain ⟨hQ, Z2, hz2, hp, hm, hzz2, ht⟩ := hq
  unfold edwards.EdwardsPoint.add_niels_completed
  step with sub_for_mul hy1 hx1 as ⟨s, hs⟩
  step with sum_mul hs hm as ⟨aa, haa⟩
  step with add_for_mul hy1 hx1 as ⟨s1, hs1⟩
  step with sum_mul hs1 hp as ⟨bb, hbb⟩
  step with fe_mul ht1 ht as ⟨cc, hcc⟩
  step with fe_mul hzz1 hzz2 as ⟨zz, hzz⟩
  step with fe_add hzz hzz as ⟨dd, hdd⟩
  apply WP.spec_mono (new_spec haa hbb hcc hdd)
  rintro c ⟨he, hf, hg, hh⟩
  obtain ⟨g0, f0, ex, ey⟩ := add_math P Q hP hQ hz1 hz2
  refine ⟨onE_add dE_not_sq sqrt_neg_one two_ne_zero_F hP hQ, _, _, _, _, he, hf, hg, hh,
    ?_, ?_, ?_, ?_⟩
  · convert g0 using 1; ring
  · convert f0 using 1; ring
  · linear_combination ex
  · linear_combination ey

theorem projective_spec {c : edwards.Completed} {P : Pt} (h : CRepr c P) :
    edwards.Completed.projective c ⦃ r => ProjRepr r P ⦄ := by
  obtain ⟨hP, e, f, g, hh, he, hf, hg, hhh, hg0, hf0, rfl, rfl⟩ := h
  unfold edwards.Completed.projective
  step with sum_mul_sum he hf as ⟨X, hX⟩
  step with sum_mul_sum hg hhh as ⟨Y, hY⟩
  step with sum_mul_sum hg hf as ⟨Z, hZ⟩
  refine ⟨hP, g * f, mul_ne_zero hg0 hf0, ?_, ?_, hZ⟩
  · convert hX using 1; ring
  · convert hY using 1; ring

/-- The default entry of a table of projective Niels points, never read. -/
def dPN : edwards.ProjectiveNiels := ⟨field.radix51.FieldElement.ZERO,
  field.radix51.FieldElement.ZERO, field.radix51.FieldElement.ZERO,
  field.radix51.FieldElement.ZERO⟩

/-! ## The variable-base multiplication -/

theorem windows : edwards.WINDOWS ⦃ n => n.val = 64 ⦄ := by
  unfold edwards.WINDOWS edwards.WINDOW_BITS
  step as ⟨n, hn⟩
  simp_all

theorem signed_entries : edwards.SIGNED_ENTRIES ⦃ n => n.val = 8 ⦄ := by
  unfold edwards.SIGNED_ENTRIES edwards.WINDOW_BITS
  have hb : 3 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  step as ⟨i, hi⟩
  have hi3 : i.val = 3 := by scalar_tac
  step as ⟨n, hn⟩
  rw [hn, hi3]
  have h8 : 8 < 2 ^ System.Platform.numBits :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb)
  simp only [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by rw [Usize.size]; simpa [Usize.numBits] using h8)

theorem digit_offset : edwards.DIGIT_OFFSET ⦃ n => n.val = 8 ⦄ := by
  unfold edwards.DIGIT_OFFSET edwards.WINDOW_BITS
  step as ⟨i, hi⟩
  have hi3 : i.val = 3 := by scalar_tac
  step as ⟨n, hn⟩
  rw [hn, hi3, Nat.shiftLeft_eq]
  first
  | simp [U8.size, U8.numBits]
  | norm_num [U8.size, U8.numBits]
  | scalar_tac

@[step] theorem hide_spec (x : Std.U64) : ct_choice.barrier.hide x ⦃ r => r = x ⦄ := by
  unfold ct_choice.barrier.hide; simp

theorem usz64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [u64_size]

/-! ### The offset scalar -/

/-- `0x88..88`, 64 nibbles of 8: added to `k`, it makes each nibble less 8 a signed digit. -/
def Boff : Nat := 0x8888888888888888888888888888888888888888888888888888888888888888

theorem boff_bytes : ∀ j < 32, Boff / 256 ^ j % 256 = 136 := by decide

theorem boff_nibbles : ∀ j < 64, Boff / 16 ^ j % 16 = 8 := by decide

theorem boff_lt : Boff < 16 ^ 64 := by decide

theorem boff_digits (i : Nat) (hi : i ≤ 32) :
    scalar.digitSum 256 (fun _ => 136) i = Boff % 256 ^ i := by
  rw [← scalar.digitSum_digits (by norm_num)]
  exact scalar.digitSum_congr 256 i (fun j hj => (boff_bytes j (by omega)).symm)

/-- Byte 0 of `u16::to_le_bytes` is the value's low octet. -/
theorem le_byte16 (x : Std.U16) :
    ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)).getD 0 0#u8).val = x.val % 256 := by
  have h := scalar.toLEBytes_getD x.bv 0 (by simp)
  have hl : 0 < x.bv.toLEBytes.length := by simp [BitVec.toLEBytes_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getD_eq_getElem?_getD] at h
  rw [List.getElem?_eq_getElem hl] at h ⊢
  simp only [Option.map_some, Option.getD_some, pow_zero, Nat.div_one] at h ⊢
  exact h

theorem from_u16_u8_spec (x : Std.U8) :
    lift (core.convert.num.FromU16U8.from x) ⦃ r => r.val = x.val ⦄ := by
  simp only [lift, WP.spec_ok, core.convert.num.FromU16U8.from_val_eq]

/-- Setting octet `i` adds it to the digits below `i + 1`. -/
theorem digitSum_set (out : Array Std.U8 32#usize) (i : Nat) (hi : i < 32) (v : Std.U8) :
    scalar.digitSum 256 (fun j => ((out.val.set i v).getD j 0#u8).val) (i + 1) =
      scalar.digitSum 256 (fun j => (out.val.getD j 0#u8).val) i + v.val * 256 ^ i := by
  have hl : i < out.val.length := by rw [out.property]; exact hi
  rw [scalar.digitSum_succ, scalar.getD_set_u8 _ _ _ _ hl, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  congr 1
  apply scalar.digitSum_congr
  intro j hj
  rw [scalar.getD_set_u8 _ _ _ _ hl, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- The state of `offset_scalar`'s loop before octet `i`: the octets written and the carry hold
the low `i` octets of `k + Boff`. -/
def OffsetInv (k out : Array Std.U8 32#usize) (carry : Std.U16) (i : Nat) : Prop :=
  i ≤ 32 ∧ carry.val ≤ 1 ∧
    scalar.digitSum 256 (fun j => (out.val.getD j 0#u8).val) i + 256 ^ i * carry.val =
      scalar.digitSum 256 (fun j => (k.val.getD j 0#u8).val) i +
        scalar.digitSum 256 (fun _ => 136) i

theorem offset_scalar_loop_spec (k out : Array Std.U8 32#usize) (carry : Std.U16)
    (i : Std.Usize) (h : OffsetInv k out carry i.val) :
    edwards.offset_scalar_loop k out carry i ⦃ r => OffsetInv k r.1 r.2 32 ⦄ := by
  unfold edwards.offset_scalar_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.U8 32#usize × Std.U16 × Std.Usize) => 32 - x.2.2.val)
    (fun x => OffsetInv k x.1 x.2.1 x.2.2.val)
  · rintro ⟨out, carry, i⟩ ⟨hi, hc, hs⟩
    simp only at hi hc hs ⊢
    unfold edwards.offset_scalar_loop.body
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step*
      step with from_u16_u8_spec as ⟨i5, hi5⟩
      step*
      have hk : i5.val = (k.val.getD i.val 0#u8).val := by
        rw [hi5, i4_post, scalar.getElem_getD _ _ 0#u8 (by rw [a.property]; norm_num), a_post,
          scalar.le_byte _ _ (by norm_num), i3_post, i2_post, i1_post,
          scalar.getElem_getD _ _ 0#u8 (by rw [k.property]; scalar_tac)]
        have := scalar.u8_lt (k.val.getD i.val 0#u8)
        simp only [pow_zero, Nat.div_one]
        omega
      have h7 : i7.val = sum.val % 256 := by
        rw [i7_post, scalar.getElem_getD _ _ 0#u8 (by rw [a1.property]; norm_num), a1_post,
          le_byte16]
      have hc1 : carry1.val = sum.val / 256 := by
        rw [carry1_post, Nat.shiftRight_eq_div_pow]
      have hkb := scalar.u8_lt (k.val.getD i.val 0#u8)
      have hS : sum.val = (k.val.getD i.val 0#u8).val + 136 + carry.val := by
        rw [sum_post, i6_post, hk]
      refine ⟨⟨by scalar_tac, by rw [hc1, hS]; omega, ?_⟩, by scalar_tac⟩
      rw [i8_post, a2_post, Array.set_val_eq, digitSum_set out i.val hi32 i7, scalar.digitSum_succ,
        scalar.digitSum_succ, h7, hc1, pow_succ]
      have e1 : sum.val % 256 * 256 ^ i.val + 256 ^ i.val * 256 * (sum.val / 256) =
          256 ^ i.val * sum.val := by
        calc sum.val % 256 * 256 ^ i.val + 256 ^ i.val * 256 * (sum.val / 256)
            = 256 ^ i.val * (sum.val % 256 + 256 * (sum.val / 256)) := by ring
          _ = 256 ^ i.val * sum.val := by rw [Nat.mod_add_div]
      have e2 : 256 ^ i.val * sum.val = 256 ^ i.val * (k.val.getD i.val 0#u8).val +
          136 * 256 ^ i.val + 256 ^ i.val * carry.val := by
        rw [hS]; ring
      generalize 256 ^ i.val = M at e1 e2 hs ⊢
      linarith
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      rw [this] at hs
      exact ⟨by omega, hc, hs⟩
  · exact h

theorem offset_scalar_spec (k : Array Std.U8 32#usize) :
    edwards.offset_scalar k ⦃ r =>
      leNat r.1 + 2 ^ 256 * r.2.val = leNat k + Boff ∧ r.2.val ≤ 1 ⦄ := by
  unfold edwards.offset_scalar
  step with offset_scalar_loop_spec k (Array.repeat 32#usize 0#u8) 0#u16 0#usize
    ⟨by simp, by simp, by simp [scalar.digitSum_zero]⟩ as ⟨out, carry, hpost⟩
  simp only [lift, bind_ok, WP.spec_ok, core.convert.num.FromU64U16.from_val_eq]
  obtain ⟨-, hc, hs⟩ := hpost
  refine ⟨?_, hc⟩
  have hB : Boff % 256 ^ 32 = Boff := Nat.mod_eq_of_lt (by have := boff_lt; norm_num at this ⊢; omega)
  rw [scalar.leNat_eq out, scalar.leNat_eq k, show (32#usize).val = 32 from rfl,
    show (2 : Nat) ^ 256 = 256 ^ 32 by norm_num, ← hB, ← boff_digits 32 le_rfl]
  exact hs

/-! ### The table and its signed lookup -/

theorem pn_identity_repr : PNRepr edwards.ProjectiveNiels.IDENTITY O := by
  unfold edwards.ProjectiveNiels.IDENTITY
  refine ⟨onE_O, 1, one_ne_zero, ?_, ?_, one_elem, ?_⟩
  · simpa [O] using one_elem
  · simpa [O] using one_elem
  · simpa [O] using zero_elem

theorem pn_select_spec (a b : edwards.ProjectiveNiels) (c : _root_.ct_choice.choice.Choice)
    (hc : _root_.ecc_field.IsMask c) :
    edwards.ProjectiveNiels.select a b c ⦃ r => r = if c.val = 0 then a else b ⦄ := by
  unfold edwards.ProjectiveNiels.select
  step with fe_select_spec a.y_plus_x b.y_plus_x c hc as ⟨x, hx⟩
  step with fe_select_spec a.y_minus_x b.y_minus_x c hc as ⟨y, hy⟩
  step with fe_select_spec a.z b.z c hc as ⟨z, hz⟩
  step with fe_select_spec a.t2d b.t2d c hc as ⟨t, ht⟩
  by_cases h : c.val = 0 <;> simp_all

/-- Twice the point `[z]X` is `[2z]X`. -/
theorem dbl_z (X : CPt) (z : ℤ) : addE dE (z • X).1 (z • X).1 = ((2 * z) • X).1 := by
  rw [← CPt.add_val, ← add_zsmul, two_mul]

theorem add_z (X : CPt) (a b : ℤ) : addE dE (a • X).1 (b • X).1 = ((a + b) • X).1 := by
  rw [← CPt.add_val, ← add_zsmul]

/-- The table of `signed_multiples`: entry `e` holds `[e + 1]P`. -/
def SignedTable (table : Array edwards.ProjectiveNiels 8#usize) (X : CPt) : Prop :=
  ∀ e < 8, PNRepr (table.val.getD e dPN) (((e + 1 : Nat) : ℤ) • X).1

/-- `ProjectiveNiels::projective`: `(2XZ : 2YZ : 2Z)` from `(Y + X, Y − X, Z)`. -/
theorem pn_projective_spec {n : edwards.ProjectiveNiels} {P : Pt} (h : PNRepr n P) :
    edwards.ProjectiveNiels.projective n ⦃ r => ProjRepr r P ⦄ := by
  obtain ⟨hP, Z, hZ, hp, hm, hz, -⟩ := h
  unfold edwards.ProjectiveNiels.projective
  step with fe_sub hp hm as ⟨x, hx⟩
  step with fe_add hp hm as ⟨y, hy⟩
  step with fe_add hz hz as ⟨z, hzz⟩
  refine ⟨hP, Z + Z, ?_, ?_, ?_, hzz⟩
  · rw [← two_mul]; exact mul_ne_zero two_ne_zero_F hZ
  · convert hx using 1; ring
  · convert hy using 1; ring

theorem signed_multiples_spec (X : CPt) {a : edwards.EdwardsPoint} (ha : PtRepr a X.1) :
    edwards.signed_multiples a ⦃ t => SignedTable t X ⦄ := by
  unfold edwards.signed_multiples edwards.signed_multiples_loop
  step with pniels_spec ha as ⟨single, hsingle⟩
  have hs1 : PNRepr single (((1 : Nat) : ℤ) • X).1 := by simpa using hsingle
  apply loop.spec_decr_nat
    (fun (x : Array edwards.ProjectiveNiels 8#usize × edwards.EdwardsPoint × Std.Usize) =>
      8 - x.2.2.val)
    (fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ 8 ∧ PtRepr x.2.1 (((x.2.2.val : Nat) : ℤ) • X).1 ∧
      ∀ e < x.2.2.val, PNRepr (x.1.val.getD e dPN) (((e + 1 : Nat) : ℤ) • X).1)
  · rintro ⟨table, multiple, entry⟩ ⟨he1, he8, hm, ht⟩
    simp only at he1 he8 hm ht ⊢
    unfold edwards.signed_multiples_loop.body
    step with signed_entries as ⟨n8, hn8⟩
    split
    · have hlt : entry.val < 8 := by scalar_tac
      have htl : entry.val < table.val.length := by rw [table.property]; exact hlt
      step as ⟨i1, hi1⟩
      have hif : (if i1 = 1#usize then do
          let i2 ← entry / 2#usize
          let pn ← Array.index_usize table i2
          let ep ← edwards.ProjectiveNiels.projective pn
          edwards.EdwardsPoint.double ep
        else do
          let c ← edwards.EdwardsPoint.add_niels_completed multiple single
          edwards.Completed.extended c) ⦃ ep =>
            PtRepr ep (((entry.val + 1 : Nat) : ℤ) • X).1 ⦄ := by
        split
        · rename_i hodd
          have ho : entry.val % 2 = 1 := by rw [← hi1, hodd]; rfl
          step as ⟨h2, hh2⟩
          step as ⟨x, hx⟩
          have hr : PNRepr x (((h2.val + 1 : Nat) : ℤ) • X).1 := by
            rw [hx, scalar.getElem_getD _ _ dPN (by scalar_tac)]
            exact ht h2.val (by scalar_tac)
          step with pn_projective_spec hr as ⟨p, hp⟩
          step with double_spec hp as ⟨ep, hep⟩
          rw [dbl_z] at hep
          convert hep using 3
          push_cast
          omega
        · step with add_niels_completed_spec hm hs1 as ⟨c, hc⟩
          rw [add_z] at hc
          step with extended_spec hc as ⟨ep, hep⟩
          convert hep using 3
          push_cast
          ring
      step with hif as ⟨ep, hep⟩
      step with pniels_spec hep as ⟨pn, hpn⟩
      step as ⟨t1, ht1⟩
      step as ⟨e1, he1'⟩
      refine ⟨by omega, by omega, by rw [he1']; exact hep, fun e he => ?_, by omega⟩
      rw [ht1, Array.set_val_eq, getD_set _ _ _ _ _ htl]
      by_cases hee : e = entry.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hee), hee]; exact hpn
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hee)]; exact ht e (by omega)
    · simp only [WP.spec_ok]
      have : entry.val = 8 := by scalar_tac
      intro e he
      exact ht e (by omega)
  · refine ⟨by simp, by simp, by simpa using ha, fun e he => ?_⟩
    have : e = 0 := by simp at he; omega
    subst this
    simpa using hsingle

theorem signed_lookup_loop_spec (X : CPt) (table : Array edwards.ProjectiveNiels 8#usize)
    (ht : SignedTable table X) (m : Std.U64) (hm : m.val ≤ 8) :
    edwards.signed_lookup_loop table m edwards.ProjectiveNiels.IDENTITY 0#usize
      ⦃ r => PNRepr r ((m.val : ℤ) • X).1 ⦄ := by
  unfold edwards.signed_lookup_loop
  apply loop.spec_decr_nat (fun (x : edwards.ProjectiveNiels × Std.Usize) => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧
      PNRepr x.1 (((if m.val ≤ x.2.val then m.val else 0 : Nat) : ℤ) • X).1)
  · rintro ⟨out, e⟩ ⟨he, hout⟩
    simp only at he hout ⊢
    unfold edwards.signed_lookup_loop.body
    step with signed_entries as ⟨n8, hn8⟩
    split
    · step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with ch_from_eq_spec as ⟨hit, hhit⟩
      step as ⟨pn, hpn⟩
      step with pn_select_spec out pn hit hhit.1 as ⟨o, ho⟩
      step as ⟨e1, he1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hcast : i1.val = e.val := by
        rw [hi1, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
      rw [ho]
      by_cases hme : m.val = e.val + 1
      · have hc0 : hit.val ≠ 0 := hhit.2.mpr (by rw [hi2, hcast, hme])
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc0),
          ite_eq_left_of_eq_true _ _ (eq_true (show m.val ≤ e1.val by omega)), hpn,
          scalar.getElem_getD _ _ dPN (by rw [table.property]; scalar_tac), hme]
        exact ht e.val (by scalar_tac)
      · have hc0 : hit.val = 0 := by
          by_contra h
          have := hhit.2.mp h
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc0)]
        have hif : (if m.val ≤ e1.val then m.val else 0) = (if m.val ≤ e.val then m.val else 0) := by
          split_ifs <;> omega
        rw [hif]
        exact hout
    · simp only [WP.spec_ok]
      have : e.val = 8 := by scalar_tac
      rw [this, if_pos hm] at hout
      exact hout
  · refine ⟨by simp, ?_⟩
    by_cases h0 : m.val = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [h0])), h0]
      simpa [CPt.zero_val] using pn_identity_repr
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
      simpa [CPt.zero_val] using pn_identity_repr

/-- The sign and the magnitude `signed_lookup` takes from a nibble. -/
theorem magnitude_decode : ∀ n < 16, ∀ m ∈ [0, 2 ^ 64 - 1],
    (m ≠ 0 ↔ ((n >>> 3) &&& 1) ^^^ 1 = 1) →
      ((((n ^^^ (m &&& 15)) + (m &&& 1)) % 2 ^ 64 + (2 ^ 64 - 8)) % 2 ^ 64) &&& 15 =
        if n < 8 then 8 - n else n - 8 := by
  decide

theorem negative_decode : ∀ n < 16, (((n >>> 3) &&& 1) ^^^ 1 = 1 ↔ n < 8) ∧
    ((n >>> 3) &&& 1) ^^^ 1 ≤ 1 := by
  decide

theorem signed_lookup_spec (X : CPt) (table : Array edwards.ProjectiveNiels 8#usize)
    (ht : SignedTable table X) (nibble : Std.U64) (hn : nibble.val < 16) :
    edwards.signed_lookup table nibble ⦃ r => PNRepr r ((nibble.val - 8 : ℤ) • X).1 ⦄ := by
  unfold edwards.signed_lookup edwards.WINDOW_BITS
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have hneg := negative_decode nibble.val hn
  have hx : (i1 &&& 1#u64 ^^^ 1#u64).val = ((nibble.val >>> 3) &&& 1) ^^^ 1 := by
    rw [UScalar.val_xor, UScalar.val_and, hi1, hi]; rfl
  step with ch_from_bit_spec _ (by rw [hx]; exact hneg.2) as ⟨neg, hng⟩
  step with ch_mask_spec as ⟨i4, hi4⟩
  step with digit_offset as ⟨i9, hi9⟩
  have hmag : (core.num.U64.wrapping_sub (core.num.U64.wrapping_add (nibble ^^^ i4 &&& 15#u64)
      (i4 &&& 1#u64)) (core.convert.num.FromU64U8.from i9) &&& 15#u64).val =
      if nibble.val < 8 then 8 - nibble.val else nibble.val - 8 := by
    rw [UScalar.val_and, core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq,
      UScalar.val_xor, UScalar.val_and, UScalar.val_and, core.convert.num.FromU64U8.from_val_eq,
      hi9, hi4, usz64]
    refine magnitude_decode nibble.val hn neg.val ?_ (by rw [← hx]; exact hng.2)
    rcases mask_cases hng.1 with h | h <;> simp [h]
  step with signed_lookup_loop_spec X table ht _ (by rw [hmag]; split <;> omega) as ⟨out, hout⟩
  rw [hmag] at hout
  step with pn_neg_spec hout as ⟨pn, hpn⟩
  step with pn_select_spec out pn neg hng.1 as ⟨r, hr⟩
  rw [hr]
  by_cases h8 : nibble.val < 8
  · have h0 : neg.val ≠ 0 := hng.2.mpr (by rw [hx]; exact hneg.1.mpr h8)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h8)] at hpn
    have e : negE ((((8 - nibble.val : Nat)) : ℤ) • X).1 = (((nibble.val : ℤ) - 8) • X).1 := by
      rw [← CPt.neg_val, ← neg_zsmul]
      congr 2
      push_cast [Nat.cast_sub (by omega : nibble.val ≤ 8)]
      ring
    rw [e] at hpn
    exact hpn
  · have h0 : neg.val = 0 := by
      by_contra h
      exact h8 (hneg.1.mp (hx ▸ hng.2.mp h))
    rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h8)] at hout
    convert hout using 4
    push_cast [Nat.cast_sub (by omega : 8 ≤ nibble.val)]
    ring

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

/-- The accumulator's multiple of `P` once the windows from `w` up are in: the offset nibbles
from `w` up less their eights, above the carry. -/
def accZ (D c w : Nat) : ℤ :=
  ((D / 16 ^ w : Nat) : ℤ) - ((Boff / 16 ^ w : Nat) : ℤ) + (c : ℤ) * 16 ^ (64 - w)

theorem accZ_step (D c w : Nat) (hw : w < 64) :
    accZ D c w = 2 * (2 * (2 * (2 * accZ D c (w + 1)))) + (((D / 16 ^ w % 16 : Nat) : ℤ) - 8) := by
  unfold accZ
  have hd : D / 16 ^ w = 16 * (D / 16 ^ (w + 1)) + D / 16 ^ w % 16 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
  have hb : Boff / 16 ^ w = 16 * (Boff / 16 ^ (w + 1)) + 8 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← boff_nibbles w hw]; omega
  have hp : (16 : ℤ) ^ (64 - w) = 16 * 16 ^ (64 - (w + 1)) := by
    rw [← pow_succ']; congr 1; omega
  generalize D / 16 ^ w % 16 = r at hd ⊢
  rw [hd, hb, hp]
  generalize D / 16 ^ (w + 1) = q
  generalize Boff / 16 ^ (w + 1) = qb
  push_cast
  ring

theorem accZ_top (D c : Nat) (hD : D < 2 ^ 256) : accZ D c 64 = c := by
  unfold accZ
  rw [Nat.div_eq_of_lt (by simpa using hD), Nat.div_eq_of_lt boff_lt]
  simp

theorem accZ_bottom (D c K : Nat) (h : D + 2 ^ 256 * c = K + Boff) : accZ D c 0 = K := by
  unfold accZ
  simp only [pow_zero, Nat.div_one, Nat.sub_zero]
  have h' : (D : ℤ) + 2 ^ 256 * c = K + Boff := by exact_mod_cast h
  rw [show (16 : ℤ) ^ 64 = 2 ^ 256 by norm_num]
  linarith

theorem mul_loop_spec (X : CPt) (table : Array edwards.ProjectiveNiels 8#usize)
    (ht : SignedTable table X) (offset : Array Std.U8 32#usize) (c : Nat)
    (acc : edwards.EdwardsPoint) (w : Std.Usize) (hw : w.val ≤ 64)
    (hacc : ProjRepr acc (accZ (leNat offset) c w.val • X).1)
    (hacc0 : w.val = 0 → PtRepr acc (accZ (leNat offset) c w.val • X).1) :
    edwards.EdwardsPoint.mul_loop table offset acc w ⦃ r =>
      PtRepr r (accZ (leNat offset) c 0 • X).1 ⦄ := by
  unfold edwards.EdwardsPoint.mul_loop
  apply loop.spec_decr_nat (fun (x : edwards.EdwardsPoint × Std.Usize) => x.2.val)
    (fun x => x.2.val ≤ 64 ∧ ProjRepr x.1 (accZ (leNat offset) c x.2.val • X).1 ∧
      (x.2.val = 0 → PtRepr x.1 (accZ (leNat offset) c x.2.val • X).1))
  · rintro ⟨acc, w⟩ ⟨hw, hacc, hacc0⟩
    simp only at hw hacc hacc0 ⊢
    unfold edwards.EdwardsPoint.mul_loop.body
    split
    · step as ⟨w1, hw1⟩
      step with double_completed_spec hacc as ⟨c1, hc1⟩
      rw [dbl_z] at hc1
      step with projective_spec hc1 as ⟨p1, hp1⟩
      step with double_completed_spec hp1 as ⟨c2, hc2⟩
      rw [dbl_z] at hc2
      step with projective_spec hc2 as ⟨p2, hp2⟩
      step with double_completed_spec hp2 as ⟨c3, hc3⟩
      rw [dbl_z] at hc3
      step with projective_spec hc3 as ⟨p3, hp3⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      simp only [lift, bind_ok]
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      have hnib : (i6 &&& 15#u64).val = leNat offset / 16 ^ w1.val % 16 := by
        rw [UScalar.val_and, show (15#u64).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          hi6, hi5, hi4, hi3, core.convert.num.FromU64U8.from_val_eq, hi1,
          scalar.getElem_getD _ _ 0#u8 (by rw [offset.property]; scalar_tac), hi,
          ← nibble offset w1.val]
      step with double_completed_spec hp3 as ⟨c4, hc4⟩
      rw [dbl_z] at hc4
      step with extended_spec hc4 as ⟨e4, he4⟩
      step with signed_lookup_spec X table ht _ (by rw [hnib]; omega) as ⟨pn, hpn⟩
      step with add_niels_completed_spec he4 hpn as ⟨added, hadded⟩
      rw [add_z, hnib] at hadded
      have hw' : w.val = w1.val + 1 := by scalar_tac
      rw [hw', ← accZ_step (leNat offset) c w1.val (by omega)] at hadded
      split
      · step with extended_spec hadded as ⟨r, hr⟩
        exact ⟨by omega, hr.proj, fun _ => hr, by omega⟩
      · rename_i hz
        step with projective_spec hadded as ⟨r, hr⟩
        exact ⟨by omega, hr, fun h => absurd (UScalar.eq_of_val_eq
          (by rw [show (0#usize).val = 0 from rfl]; exact h)) hz, by omega⟩
    · simp only [WP.spec_ok]
      have : w.val = 0 := by scalar_tac
      rw [this] at hacc0
      exact hacc0 rfl
  · exact ⟨hw, hacc, hacc0⟩

/-- `mul`: `[k]P` for the 256-bit little-endian `k`, by 64 signed windows of 4 bits from the
top. -/
theorem mul_spec {a : edwards.EdwardsPoint} {P : Pt} (ha : PtRepr a P)
    (k : Array Std.U8 32#usize) :
    edwards.EdwardsPoint.mul a k ⦃ r => PtRepr r (smulE (leNat k) P) ⦄ := by
  let X : CPt := ⟨P, ha.1⟩
  unfold edwards.EdwardsPoint.mul
  step with guard_set_spec'
  step with signed_multiples_spec X ha as ⟨table, ht⟩
  step with offset_scalar_spec k as ⟨offset, carry, hoff, hc1⟩
  step with ch_from_bit_spec carry hc1 as ⟨c, hc⟩
  step with pt_select_spec _ _ c hc.1 as ⟨acc, hacc⟩
  step with windows as ⟨n64, hn64⟩
  have hacc' : PtRepr acc (accZ (leNat offset) carry.val n64.val • X).1 := by
    rw [hn64, accZ_top _ _ (leNat_lt32 offset), hacc]
    by_cases h1 : carry.val = 1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (hc.2.mpr h1)), h1]
      simpa using ha
    · have h0 : c.val = 0 := by
        by_contra h
        exact h1 (hc.2.mp h)
      have hc0 : carry.val = 0 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0), hc0]
      simpa [CPt.zero_val] using identity_repr
  step with mul_loop_spec X table ht offset carry.val acc n64 (by omega) hacc'.proj
    (fun _ => hacc') as ⟨r, hr⟩
  step with wipe_spec U8.Insts.Ct_wipeWipePlain 0#u8 rfl offset
  rw [accZ_bottom _ _ _ hoff, natCast_zsmul, CPt.nsmul_val] at hr
  exact hr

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
