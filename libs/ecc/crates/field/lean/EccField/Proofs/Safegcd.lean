/-
`src/safegcd.rs`: the inversion, from the word-level pieces to `safegcd_inverts`. `product` is the
exact signed product; `update_fg` and `update_de` apply a batch's transition matrix to `f`, `g`
and to `d`, `e` and divide by `2^62`; `divsteps` runs 59 steps on the low words as two packed runs
of 30 and 29 steps, each matching `dstep`, the division step on integers, from the identity
matrix, and `split59` composes them into the 59 steps from `8 I`. The 10 batches follow `traj`,
keeping `d x = f` and `e x = g` modulo `P`, and `safegcd_inverts` proves `invert` correct from
`SafegcdBound`, which `SafegcdBound.lean` proves. The constants, the limb conversions, `carry`,
`add_masked` and `normalize` are in `Modulus.lean`.
-/
import EccField.Proofs.Modulus

open Aeneas Aeneas.Std Result

namespace ecc_field

/-- `product`: the exact 128-bit product of two signed words. -/
@[step] theorem product_spec (a b : Std.I64) :
    safegcd.product a b ⦃ c => c.val = a.val * b.val ⦄ := by
  unfold safegcd.product
  have ha := a.hBounds
  have hb := b.hBounds
  simp only [IScalarTy.I64_numBits_eq] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  norm_num at ha1 ha2 hb1 hb2
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hxv : x.val = a.val := by rw [hx]; exact IScalar.val_mod_pow_greater_numBits _ _ (by decide)
  have hyv : y.val = b.val := by rw [hy]; exact IScalar.val_mod_pow_greater_numBits _ _ (by decide)
  have h1 : -2^126 ≤ a.val * b.val := by
    nlinarith [mul_nonneg (by linarith : (0:Int) ≤ a.val + 9223372036854775808)
      (by linarith : (0:Int) ≤ 9223372036854775808 - b.val),
      mul_nonneg (by linarith : (0:Int) ≤ 9223372036854775808 - a.val)
      (by linarith : (0:Int) ≤ b.val + 9223372036854775808)]
  have h2 : a.val * b.val ≤ 2^126 := by
    nlinarith [mul_nonneg (by linarith : (0:Int) ≤ a.val + 9223372036854775808)
      (by linarith : (0:Int) ≤ b.val + 9223372036854775808),
      mul_nonneg (by linarith : (0:Int) ≤ 9223372036854775808 - a.val)
      (by linarith : (0:Int) ≤ 9223372036854775808 - b.val)]
  step as ⟨c, hc⟩
  rw [hc, hxv, hyv]


/-- The value of the first `n` signed 62-bit limbs. -/
def sv (l : List Std.I64) (n : Nat) : Int :=
  ∑ j ∈ Finset.range n, (l.getD j 0#i64).val * 2^(62 * j)

theorem sv_five (a : Array Std.I64 5#usize) : sv a.val 5 = sval a := by
  simp [sv, sval, Finset.sum_range_succ]; ring

/-- The first `n` limbs of `u f + v g`, weighted. -/
def lin (u v : Int) (f g : Array Std.I64 5#usize) (n : Nat) : Int :=
  ∑ j ∈ Finset.range n,
    (u * (f.val.getD j 0#i64).val + v * (g.val.getD j 0#i64).val) * 2^(62 * j)

theorem lin_five (u v : Int) (f g : Array Std.I64 5#usize) :
    lin u v f g 5 = u * sval f + v * sval g := by
  simp [lin, sval, Finset.sum_range_succ]; ring

theorem sv_set_below (l : List Std.I64) (k n : Nat) (x : Std.I64) (hk : n ≤ k) :
    sv (l.set k x) n = sv l n := by
  unfold sv
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

theorem sv_set_at (l : List Std.I64) (k : Nat) (x : Std.I64) (hk : k < l.length) :
    sv (l.set k x) (k + 1) = sv l k + x.val * 2^(62 * k) := by
  unfold sv
  rw [Finset.sum_range_succ]
  congr 1
  · exact sv_set_below l k k x le_rfl
  · rw [getD_set_i64 _ _ _ _ hk, ite_eq_left rfl]

/-- A 128-bit word's low 62 bits, through `u64` and the mask, as a signed word. -/
theorem low62 (c : Std.I128) (m : Std.U64) (hm : m.val = 2^62 - 1) :
    (UScalar.hcast .I64 ((IScalar.hcast .U64 c) &&& m)).val = c.val % 2^62 := by
  have hand : ((IScalar.hcast .U64 c) &&& m).val = (c.val % 2^64).toNat % 2^62 := by
    rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, IScalar.hcast_val_eq]; rfl
  rw [hcast_small _ (by rw [hand]; omega), hand]
  have h0 : 0 ≤ c.val % 2^64 := Int.emod_nonneg _ (by norm_num)
  rw [Int.natCast_mod, Int.toNat_of_nonneg h0]
  push_cast
  exact Int.emod_emod_of_dvd _ (by norm_num)

/-- Within `2^62` either way. -/
def B62 (x : Int) : Prop := -2^62 ≤ x ∧ x ≤ 2^62

theorem prod_bound (a b : Int) (ha : B62 a) (hb : B62 b) : -2^124 ≤ a * b ∧ a * b ≤ 2^124 := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:Int) ≤ a + 2^62) (by linarith : (0:Int) ≤ 2^62 - b),
      mul_nonneg (by linarith : (0:Int) ≤ 2^62 - a) (by linarith : (0:Int) ≤ b + 2^62)]
  · nlinarith [mul_nonneg (by linarith : (0:Int) ≤ a + 2^62) (by linarith : (0:Int) ≤ b + 2^62),
      mul_nonneg (by linarith : (0:Int) ≤ 2^62 - a) (by linarith : (0:Int) ≤ 2^62 - b)]

theorem m62_val : (UScalar.ofNat 4611686018427387903 (by decide) : Std.U64).val = 2^62 - 1 := rfl

/-- One column of a transition's row applied to `f` and `g`: the 62-bit digit and the carry. -/
theorem column (cf : Std.I128) (s : Int) (hcf : -2^64 ≤ cf.val ∧ cf.val ≤ 2^64)
    (hs : -2^125 ≤ s ∧ s ≤ 2^125) :
    -2^64 ≤ (cf.val + s) / 2^62 ∧ (cf.val + s) / 2^62 ≤ 2^64 := by
  constructor <;> omega

/-- The loop of `update_fg`: columns `1` to `4` of `t [f, g]`, digit by digit. -/
theorem update_fg_loop_spec (f g : Array Std.I64 5#usize) (u v q r : Std.I64)
    (hu : B62 u.val) (hv : B62 v.val) (hq : B62 q.val) (hr : B62 r.val)
    (hf : ∀ k < 5, B62 (f.val.getD k 0#i64).val) (hg : ∀ k < 5, B62 (g.val.getD k 0#i64).val)
    (cf cg : Std.I128) (nf ng : Array Std.I64 5#usize) (i : Std.Usize)
    (hi1 : 1 ≤ i.val) (hi5 : i.val ≤ 5)
    (hcf : -2^64 ≤ cf.val ∧ cf.val ≤ 2^64) (hcg : -2^64 ≤ cg.val ∧ cg.val ≤ 2^64)
    (hF : 2^62 * (sv nf.val (i.val - 1) + 2^(62 * (i.val - 1)) * cf.val)
      = lin u.val v.val f g i.val)
    (hG : 2^62 * (sv ng.val (i.val - 1) + 2^(62 * (i.val - 1)) * cg.val)
      = lin q.val r.val f g i.val)
    (hnf : ∀ j < i.val - 1, 0 ≤ (nf.val.getD j 0#i64).val ∧ (nf.val.getD j 0#i64).val < 2^62)
    (hng : ∀ j < i.val - 1, 0 ≤ (ng.val.getD j 0#i64).val ∧ (ng.val.getD j 0#i64).val < 2^62) :
    safegcd.update_fg_loop f g u v q r cf cg nf ng i ⦃ res =>
      (-2^64 ≤ res.1.val ∧ res.1.val ≤ 2^64) ∧ (-2^64 ≤ res.2.1.val ∧ res.2.1.val ≤ 2^64) ∧
      2^62 * (sv res.2.2.1.val 4 + 2^248 * res.1.val) = u.val * sval f + v.val * sval g ∧
      2^62 * (sv res.2.2.2.val 4 + 2^248 * res.2.1.val) = q.val * sval f + r.val * sval g ∧
      (∀ j < 4, 0 ≤ (res.2.2.1.val.getD j 0#i64).val ∧ (res.2.2.1.val.getD j 0#i64).val < 2^62) ∧
      (∀ j < 4, 0 ≤ (res.2.2.2.val.getD j 0#i64).val ∧ (res.2.2.2.val.getD j 0#i64).val < 2^62) ⦄ := by
  unfold safegcd.update_fg_loop
  apply loop.spec_decr_nat
    (fun (y : Std.I128 × Std.I128 × Array Std.I64 5#usize × Array Std.I64 5#usize × Std.Usize) =>
      5 - y.2.2.2.2.val)
    (fun y => 1 ≤ y.2.2.2.2.val ∧ y.2.2.2.2.val ≤ 5 ∧
      (-2^64 ≤ y.1.val ∧ y.1.val ≤ 2^64) ∧ (-2^64 ≤ y.2.1.val ∧ y.2.1.val ≤ 2^64) ∧
      2^62 * (sv y.2.2.1.val (y.2.2.2.2.val - 1) + 2^(62 * (y.2.2.2.2.val - 1)) * y.1.val)
        = lin u.val v.val f g y.2.2.2.2.val ∧
      2^62 * (sv y.2.2.2.1.val (y.2.2.2.2.val - 1) + 2^(62 * (y.2.2.2.2.val - 1)) * y.2.1.val)
        = lin q.val r.val f g y.2.2.2.2.val ∧
      (∀ j < y.2.2.2.2.val - 1,
        0 ≤ (y.2.2.1.val.getD j 0#i64).val ∧ (y.2.2.1.val.getD j 0#i64).val < 2^62) ∧
      (∀ j < y.2.2.2.2.val - 1,
        0 ≤ (y.2.2.2.1.val.getD j 0#i64).val ∧ (y.2.2.2.1.val.getD j 0#i64).val < 2^62))
  · rintro ⟨cf, cg, nf, ng, i⟩ ⟨hi1, hi5, hcf, hcg, hF, hG, hnf, hng⟩
    simp only at hi1 hi5 hcf hcg hF hG hnf hng ⊢
    unfold safegcd.update_fg_loop.body
    rw [limbs_eq]
    split
    · have hi : i.val < 5 := by scalar_tac
      have hfi := hf i.val hi
      have hgi := hg i.val hi
      step as ⟨fi, hfi'⟩
      rw [getElem_getD_i64] at hfi'
      step as ⟨p1, hp1⟩
      step as ⟨gi, hgi'⟩
      rw [getElem_getD_i64] at hgi'
      have b1 := prod_bound u.val fi.val hu (by rw [hfi']; exact hfi)
      have b2 := prod_bound v.val gi.val hv (by rw [hgi']; exact hgi)
      have b3 := prod_bound q.val fi.val hq (by rw [hfi']; exact hfi)
      have b4 := prod_bound r.val gi.val hr (by rw [hgi']; exact hgi)
      step as ⟨p2, hp2⟩
      step as ⟨s1, hs1⟩
      step as ⟨cf1, hcf1⟩
      step as ⟨p3, hp3⟩
      step as ⟨p4, hp4⟩
      step as ⟨s2, hs2⟩
      step as ⟨cg1, hcg1⟩
      step as ⟨i9, hi9⟩
      rw [m62_eq]
      step as ⟨i11, hi11, _⟩
      step as ⟨i12, hi12⟩
      step as ⟨i13, hi13⟩
      step as ⟨nf1, hnf1⟩
      step as ⟨i14, hi14⟩
      step as ⟨i15, hi15, _⟩
      step as ⟨i16, hi16⟩
      step as ⟨ng1, hng1⟩
      step as ⟨cf2, hcf2, _⟩
      step as ⟨cg2, hcg2, _⟩
      step as ⟨i17, hi17⟩
      have hlf := nf.property
      have hlg := ng.property
      simp only [show (5#usize).val = 5 from rfl] at hlf hlg
      have hcf1v : cf1.val = cf.val + (u.val * (f.val.getD i.val 0#i64).val +
          v.val * (g.val.getD i.val 0#i64).val) := by rw [hcf1, hs1, hp1, hp2, hfi', hgi']
      have hcg1v : cg1.val = cg.val + (q.val * (f.val.getD i.val 0#i64).val +
          r.val * (g.val.getD i.val 0#i64).val) := by rw [hcg1, hs2, hp3, hp4, hfi', hgi']
      have hi13v : i13.val = cf1.val % 2^62 := by
        have e11 : i11 = i9 &&& (UScalar.ofNat 4611686018427387903 (by decide) : Std.U64) :=
          UScalar.eq_of_val_eq hi11
        rw [hi13, e11, hi9]; exact low62 _ _ m62_val
      have hi16v : i16.val = cg1.val % 2^62 := by
        have e15 : i15 = i14 &&& (UScalar.ofNat 4611686018427387903 (by decide) : Std.U64) :=
          UScalar.eq_of_val_eq hi15
        rw [hi16, e15, hi14]; exact low62 _ _ m62_val
      have hcf2v : cf2.val = cf1.val / 2^62 := by rw [hcf2, Int.shiftRight_eq_div_pow]; rfl
      have hcg2v : cg2.val = cg1.val / 2^62 := by rw [hcg2, Int.shiftRight_eq_div_pow]; rfl
      have hnf1v : nf1.val = nf.val.set (i.val - 1) i13 := by
        rw [hnf1, Array.set_val_eq, hi12]
      have hng1v : ng1.val = ng.val.set (i.val - 1) i16 := by
        rw [hng1, Array.set_val_eq, hi12]
      have hdf := Int.emod_add_mul_ediv cf1.val (2^62)
      have hdg := Int.emod_add_mul_ediv cg1.val (2^62)
      have hmf := Int.emod_nonneg cf1.val (by norm_num : (2:Int)^62 ≠ 0)
      have hmf' := Int.emod_lt_of_pos cf1.val (by norm_num : (0:Int) < 2^62)
      have hmg := Int.emod_nonneg cg1.val (by norm_num : (2:Int)^62 ≠ 0)
      have hmg' := Int.emod_lt_of_pos cg1.val (by norm_num : (0:Int) < 2^62)
      have hii : i17.val - 1 = (i.val - 1) + 1 := by omega
      have hsucc : i17.val = i.val + 1 := by omega
      have hpow : (2 : Int)^(62 * i.val) = 2^(62 * (i.val - 1)) * 2^62 := by
        rw [← pow_add]; congr 1; omega
      have hlin : ∀ a b : Int, lin a b f g (i.val + 1) = lin a b f g i.val +
          (a * (f.val.getD i.val 0#i64).val + b * (g.val.getD i.val 0#i64).val) * 2^(62 * i.val) :=
        fun a b => by simp only [lin, Finset.sum_range_succ]
      rw [hfi'] at b1 b3
      rw [hgi'] at b2 b4
      have hc1 : -2^64 ≤ cf2.val ∧ cf2.val ≤ 2^64 := by
        rw [hcf2v, hcf1v]; exact column cf _ hcf (by constructor <;> omega)
      have hc2 : -2^64 ≤ cg2.val ∧ cg2.val ≤ 2^64 := by
        rw [hcg2v, hcg1v]; exact column cg _ hcg (by constructor <;> omega)
      refine ⟨by omega, by omega, hc1.1, hc1.2, hc2.1, hc2.2, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hii, hnf1v, sv_set_at _ _ _ (by omega), ← hii, hsucc, hlin, ← hF, hi13v, hcf2v,
          show i.val + 1 - 1 = i.val by omega, hpow]
        linear_combination (2^62 * 2^(62 * (i.val - 1)) : Int) * hdf +
          (2^62 * 2^(62 * (i.val - 1)) : Int) * hcf1v
      · rw [hii, hng1v, sv_set_at _ _ _ (by omega), ← hii, hsucc, hlin, ← hG, hi16v, hcg2v,
          show i.val + 1 - 1 = i.val by omega, hpow]
        linear_combination (2^62 * 2^(62 * (i.val - 1)) : Int) * hdg +
          (2^62 * 2^(62 * (i.val - 1)) : Int) * hcg1v
      · intro j hj
        rw [hnf1v, getD_set_i64 _ _ _ _ (by omega)]
        by_cases hji : j = i.val - 1
        · rw [ite_eq_left hji, hi13v]; exact ⟨hmf, hmf'⟩
        · rw [ite_eq_right hji]; exact hnf j (by omega)
      · intro j hj
        rw [hng1v, getD_set_i64 _ _ _ _ (by omega)]
        by_cases hji : j = i.val - 1
        · rw [ite_eq_left hji, hi16v]; exact ⟨hmg, hmg'⟩
        · rw [ite_eq_right hji]; exact hng j (by omega)
    · rw [WP.spec_ok]
      have h5 : i.val = 5 := by scalar_tac
      rw [h5] at hF hG hnf hng
      rw [lin_five] at hF hG
      exact ⟨hcf, hcg, hF, hG, hnf, hng⟩
  · exact ⟨hi1, hi5, hcf, hcg, hF, hG, hnf, hng⟩

theorem sv_four_bounds (l : List Std.I64)
    (h : ∀ j < 4, 0 ≤ (l.getD j 0#i64).val ∧ (l.getD j 0#i64).val < 2^62) :
    0 ≤ sv l 4 ∧ sv l 4 < 2^248 := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
  simp only [sv, Finset.sum_range_succ, Finset.sum_range_zero]
  constructor <;> omega

theorem cast_i64 (c : Std.I128) (h : -2^63 ≤ c.val ∧ c.val < 2^63) :
    (IScalar.cast .I64 c).val = c.val := by
  rw [IScalar.cast_val_eq, show min IScalarTy.I64.numBits IScalarTy.I128.numBits = 64 from rfl]
  unfold Int.bmod
  simp only []
  split <;> omega

set_option exponentiation.threshold 320 in
/-- `update_fg`: `t [f, g] / 2^62`, for a batch whose divisions are exact and whose results
stay within `2^257`. -/
@[step] theorem update_fg_spec (f g : Array Std.I64 5#usize) (t : safegcd.Transition)
    (hu : B62 t.u.val) (hv : B62 t.v.val) (hq : B62 t.q.val) (hr : B62 t.r.val)
    (hf : ∀ k < 5, B62 (f.val.getD k 0#i64).val) (hg : ∀ k < 5, B62 (g.val.getD k 0#i64).val)
    (hexf : (t.u.val * (f.val.getD 0 0#i64).val + t.v.val * (g.val.getD 0 0#i64).val) % 2^62 = 0)
    (hexg : (t.q.val * (f.val.getD 0 0#i64).val + t.r.val * (g.val.getD 0 0#i64).val) % 2^62 = 0)
    (hbf : -(2^62 * 2^257) ≤ t.u.val * sval f + t.v.val * sval g ∧
      t.u.val * sval f + t.v.val * sval g ≤ 2^62 * 2^257)
    (hbg : -(2^62 * 2^257) ≤ t.q.val * sval f + t.r.val * sval g ∧
      t.q.val * sval f + t.r.val * sval g ≤ 2^62 * 2^257) :
    safegcd.update_fg f g t ⦃ res =>
      2^62 * sval res.1 = t.u.val * sval f + t.v.val * sval g ∧
      2^62 * sval res.2 = t.q.val * sval f + t.r.val * sval g ∧
      (∀ j < 4, 0 ≤ (res.1.val.getD j 0#i64).val ∧ (res.1.val.getD j 0#i64).val < 2^62) ∧
      (∀ j < 4, 0 ≤ (res.2.val.getD j 0#i64).val ∧ (res.2.val.getD j 0#i64).val < 2^62) ⦄ := by
  unfold safegcd.update_fg
  step as ⟨f0, hf0⟩
  rw [getElem_getD_i64] at hf0
  step as ⟨p1, hp1⟩
  step as ⟨g0, hg0⟩
  rw [getElem_getD_i64] at hg0
  have b1 := prod_bound t.u.val f0.val hu (by rw [hf0]; exact hf 0 (by norm_num))
  have b2 := prod_bound t.v.val g0.val hv (by rw [hg0]; exact hg 0 (by norm_num))
  have b3 := prod_bound t.q.val f0.val hq (by rw [hf0]; exact hf 0 (by norm_num))
  have b4 := prod_bound t.r.val g0.val hr (by rw [hg0]; exact hg 0 (by norm_num))
  step as ⟨p2, hp2⟩
  step as ⟨cf, hcf⟩
  step as ⟨p3, hp3⟩
  step as ⟨p4, hp4⟩
  step as ⟨cg, hcg⟩
  step as ⟨cf1, hcf1, _⟩
  step as ⟨cg1, hcg1, _⟩
  have hcfv : cf.val = t.u.val * (f.val.getD 0 0#i64).val + t.v.val * (g.val.getD 0 0#i64).val := by
    rw [hcf, hp1, hp2, hf0, hg0]
  have hcgv : cg.val = t.q.val * (f.val.getD 0 0#i64).val + t.r.val * (g.val.getD 0 0#i64).val := by
    rw [hcg, hp3, hp4, hf0, hg0]
  have hcf1v : cf1.val = cf.val / 2^62 := by rw [hcf1, Int.shiftRight_eq_div_pow]; rfl
  have hcg1v : cg1.val = cg.val / 2^62 := by rw [hcg1, Int.shiftRight_eq_div_pow]; rfl
  have hdf := Int.emod_add_mul_ediv cf.val (2^62)
  have hdg := Int.emod_add_mul_ediv cg.val (2^62)
  rw [hcfv, hexf] at hdf
  rw [hcgv, hexg] at hdg
  rw [hf0] at b1 b3
  rw [hg0] at b2 b4
  step with update_fg_loop_spec f g t.u t.v t.q t.r hu hv hq hr hf hg cf1 cg1
    (Array.repeat 5#usize 0#i64) (Array.repeat 5#usize 0#i64) 1#usize (by simp) (by simp)
    (by rw [hcf1v, hcfv]; constructor <;> omega) (by rw [hcg1v, hcgv]; constructor <;> omega)
    (by simp only [show (1#usize).val = 1 from rfl, lin, sv, Finset.sum_range_one]; rw [hcf1v, hcfv]; linear_combination hdf)
    (by simp only [show (1#usize).val = 1 from rfl, lin, sv, Finset.sum_range_one]; rw [hcg1v, hcgv]; linear_combination hdg)
    (fun j hj => by simp at hj) (fun j hj => by simp at hj)
    as ⟨cf2, cg2, nf1, ng1, _, _, _, _, hF, hG, hnf, hng⟩
  rw [limbs_eq]
  step as ⟨i6, hi6⟩
  have hsvf := sv_four_bounds nf1.val hnf
  have hsvg := sv_four_bounds ng1.val hng
  have htf : -2^63 ≤ cf2.val ∧ cf2.val < 2^63 := by
    have h := hF
    have hb := hbf
    generalize t.u.val * sval f + t.v.val * sval g = X at h hb
    constructor <;> omega
  have htg : -2^63 ≤ cg2.val ∧ cg2.val < 2^63 := by
    have h := hG
    have hb := hbg
    generalize t.q.val * sval f + t.r.val * sval g = X at h hb
    constructor <;> omega
  step as ⟨i7, hi7⟩
  step as ⟨nf2, hnf2⟩
  step as ⟨i8, hi8⟩
  step as ⟨ng2, hng2⟩
  have hi6v : i6.val = 4 := by scalar_tac
  have hlf := nf1.property
  have hlg := ng1.property
  simp only [show (5#usize).val = 5 from rfl] at hlf hlg
  have hnf2v : nf2.val = nf1.val.set 4 i7 := by rw [hnf2, Array.set_val_eq, hi6v]
  have hng2v : ng2.val = ng1.val.set 4 i8 := by rw [hng2, Array.set_val_eq, hi6v]
  have hsf : sval nf2 = sv nf1.val 4 + i7.val * 2^248 := by
    rw [← sv_five, hnf2v, sv_set_at _ _ _ (by omega)]
  have hsg : sval ng2 = sv ng1.val 4 + i8.val * 2^248 := by
    rw [← sv_five, hng2v, sv_set_at _ _ _ (by omega)]
  rw [hi7, cast_i64 _ htf] at hsf
  rw [hi8, cast_i64 _ htg] at hsg
  refine ⟨by rw [hsf, ← hF]; ring, by rw [hsg, ← hG]; ring, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hnf2v, getD_set_i64 _ _ _ _ (by omega), ite_eq_right (by omega)]; exact hnf j hj
  · rw [hng2v, getD_set_i64 _ _ _ _ (by omega), ite_eq_right (by omega)]; exact hng j hj

/-- The first `n` limbs of `a f + b g + c m`, weighted. -/
def lin3 (a b c : Int) (f g m : Array Std.I64 5#usize) (n : Nat) : Int :=
  ∑ j ∈ Finset.range n, (a * (f.val.getD j 0#i64).val + b * (g.val.getD j 0#i64).val +
    (m.val.getD j 0#i64).val * c) * 2^(62 * j)

theorem lin3_five (a b c : Int) (f g m : Array Std.I64 5#usize) :
    lin3 a b c f g m 5 = a * sval f + b * sval g + c * sval m := by
  simp [lin3, sval, Finset.sum_range_succ]; ring

theorem prod_bound' (a b : Int) (ha : 0 ≤ a ∧ a < 2^62) (hb : -2^63 ≤ b ∧ b ≤ 2^63) :
    -2^125 ≤ a * b ∧ a * b ≤ 2^125 := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  constructor
  · nlinarith [mul_nonneg ha1 (by linarith : (0:Int) ≤ b + 2^63),
      mul_nonneg (by linarith : (0:Int) ≤ 2^62 - a) (by linarith : (0:Int) ≤ 2^63)]
  · nlinarith [mul_nonneg ha1 (by linarith : (0:Int) ≤ 2^63 - b),
      mul_nonneg (by linarith : (0:Int) ≤ 2^62 - a) (by linarith : (0:Int) ≤ 2^63)]

theorem column3 (cf : Std.I128) (s : Int) (hcf : -2^65 ≤ cf.val ∧ cf.val ≤ 2^65)
    (hs : -2^126 ≤ s ∧ s ≤ 2^126) :
    -2^65 ≤ (cf.val + s) / 2^62 ∧ (cf.val + s) / 2^62 ≤ 2^65 := by
  constructor <;> omega

/-- The loop of `update_de`: columns `1` to `4` of `t [d, e] + p [md, me]`, digit by digit. -/
theorem update_de_loop_spec (mk : Std.U64) (hmk : mk.val = 2^62 - 1)
    (f g : Array Std.I64 5#usize) (u v q r : Std.I64) (m : Array Std.I64 5#usize) (md me : Std.I64)
    (hm : ∀ k < 5, 0 ≤ (m.val.getD k 0#i64).val ∧ (m.val.getD k 0#i64).val < 2^62)
    (hu : B62 u.val) (hv : B62 v.val) (hq : B62 q.val) (hr : B62 r.val)
    (hf : ∀ k < 5, B62 (f.val.getD k 0#i64).val) (hg : ∀ k < 5, B62 (g.val.getD k 0#i64).val)
    (cf cg : Std.I128) (nf ng : Array Std.I64 5#usize) (i : Std.Usize)
    (hi1 : 1 ≤ i.val) (hi5 : i.val ≤ 5)
    (hcf : -2^65 ≤ cf.val ∧ cf.val ≤ 2^65) (hcg : -2^65 ≤ cg.val ∧ cg.val ≤ 2^65)
    (hF : 2^62 * (sv nf.val (i.val - 1) + 2^(62 * (i.val - 1)) * cf.val)
      = lin3 u.val v.val md.val f g m i.val)
    (hG : 2^62 * (sv ng.val (i.val - 1) + 2^(62 * (i.val - 1)) * cg.val)
      = lin3 q.val r.val me.val f g m i.val)
    (hnf : ∀ j < i.val - 1, 0 ≤ (nf.val.getD j 0#i64).val ∧ (nf.val.getD j 0#i64).val < 2^62)
    (hng : ∀ j < i.val - 1, 0 ≤ (ng.val.getD j 0#i64).val ∧ (ng.val.getD j 0#i64).val < 2^62) :
    safegcd.update_de_loop mk f g u v q r m md me cf cg nf ng i ⦃ res =>
      (-2^65 ≤ res.1.val ∧ res.1.val ≤ 2^65) ∧ (-2^65 ≤ res.2.1.val ∧ res.2.1.val ≤ 2^65) ∧
      2^62 * (sv res.2.2.1.val 4 + 2^248 * res.1.val) = u.val * sval f + v.val * sval g + md.val * sval m ∧
      2^62 * (sv res.2.2.2.val 4 + 2^248 * res.2.1.val) = q.val * sval f + r.val * sval g + me.val * sval m ∧
      (∀ j < 4, 0 ≤ (res.2.2.1.val.getD j 0#i64).val ∧ (res.2.2.1.val.getD j 0#i64).val < 2^62) ∧
      (∀ j < 4, 0 ≤ (res.2.2.2.val.getD j 0#i64).val ∧ (res.2.2.2.val.getD j 0#i64).val < 2^62) ⦄ := by
  unfold safegcd.update_de_loop
  apply loop.spec_decr_nat
    (fun (y : Std.I128 × Std.I128 × Array Std.I64 5#usize × Array Std.I64 5#usize × Std.Usize) =>
      5 - y.2.2.2.2.val)
    (fun y => 1 ≤ y.2.2.2.2.val ∧ y.2.2.2.2.val ≤ 5 ∧
      (-2^65 ≤ y.1.val ∧ y.1.val ≤ 2^65) ∧ (-2^65 ≤ y.2.1.val ∧ y.2.1.val ≤ 2^65) ∧
      2^62 * (sv y.2.2.1.val (y.2.2.2.2.val - 1) + 2^(62 * (y.2.2.2.2.val - 1)) * y.1.val)
        = lin3 u.val v.val md.val f g m y.2.2.2.2.val ∧
      2^62 * (sv y.2.2.2.1.val (y.2.2.2.2.val - 1) + 2^(62 * (y.2.2.2.2.val - 1)) * y.2.1.val)
        = lin3 q.val r.val me.val f g m y.2.2.2.2.val ∧
      (∀ j < y.2.2.2.2.val - 1,
        0 ≤ (y.2.2.1.val.getD j 0#i64).val ∧ (y.2.2.1.val.getD j 0#i64).val < 2^62) ∧
      (∀ j < y.2.2.2.2.val - 1,
        0 ≤ (y.2.2.2.1.val.getD j 0#i64).val ∧ (y.2.2.2.1.val.getD j 0#i64).val < 2^62))
  · rintro ⟨cf, cg, nf, ng, i⟩ ⟨hi1, hi5, hcf, hcg, hF, hG, hnf, hng⟩
    simp only at hi1 hi5 hcf hcg hF hG hnf hng ⊢
    unfold safegcd.update_de_loop.body
    rw [limbs_eq]
    split
    · have hi : i.val < 5 := by scalar_tac
      have hfi := hf i.val hi
      have hgi := hg i.val hi
      have hmi := hm i.val hi
      have hmd := md.hBounds
      have hme := me.hBounds
      simp only [IScalarTy.I64_numBits_eq] at hmd hme
      step as ⟨fi, hfi'⟩
      rw [getElem_getD_i64] at hfi'
      step as ⟨p1, hp1⟩
      step as ⟨gi, hgi'⟩
      rw [getElem_getD_i64] at hgi'
      have b1 := prod_bound u.val fi.val hu (by rw [hfi']; exact hfi)
      have b2 := prod_bound v.val gi.val hv (by rw [hgi']; exact hgi)
      have b3 := prod_bound q.val fi.val hq (by rw [hfi']; exact hfi)
      have b4 := prod_bound r.val gi.val hr (by rw [hgi']; exact hgi)
      step as ⟨p2, hp2⟩
      step as ⟨s1, hs1⟩
      step as ⟨mi, hmi'⟩
      rw [getElem_getD_i64] at hmi'
      have b5 := prod_bound' mi.val md.val (by rw [hmi']; exact hmi) (by omega)
      have b6 := prod_bound' mi.val me.val (by rw [hmi']; exact hmi) (by omega)
      step as ⟨p5, hp5⟩
      step as ⟨s3, hs3⟩
      step as ⟨cf1, hcf1⟩
      step as ⟨p3, hp3⟩
      step as ⟨p4, hp4⟩
      step as ⟨s2, hs2⟩
      step as ⟨p6, hp6⟩
      step as ⟨s4, hs4⟩
      step as ⟨cg1, hcg1⟩
      step as ⟨i9, hi9⟩
      step as ⟨i11, hi11, _⟩
      step as ⟨i12, hi12⟩
      step as ⟨i13, hi13⟩
      step as ⟨nf1, hnf1⟩
      step as ⟨i14, hi14⟩
      step as ⟨i15, hi15, _⟩
      step as ⟨i16, hi16⟩
      step as ⟨ng1, hng1⟩
      step as ⟨cf2, hcf2, _⟩
      step as ⟨cg2, hcg2, _⟩
      step as ⟨i17, hi17⟩
      have hlf := nf.property
      have hlg := ng.property
      simp only [show (5#usize).val = 5 from rfl] at hlf hlg
      have hcf1v : cf1.val = cf.val + (u.val * (f.val.getD i.val 0#i64).val +
          v.val * (g.val.getD i.val 0#i64).val + (m.val.getD i.val 0#i64).val * md.val) := by
        rw [hcf1, hs3, hs1, hp1, hp2, hp5, hfi', hgi', hmi']
      have hcg1v : cg1.val = cg.val + (q.val * (f.val.getD i.val 0#i64).val +
          r.val * (g.val.getD i.val 0#i64).val + (m.val.getD i.val 0#i64).val * me.val) := by
        rw [hcg1, hs4, hs2, hp3, hp4, hp6, hfi', hgi', hmi']
      have hi13v : i13.val = cf1.val % 2^62 := by
        have e11 : i11 = i9 &&& mk := UScalar.eq_of_val_eq hi11
        rw [hi13, e11, hi9]; exact low62 _ _ hmk
      have hi16v : i16.val = cg1.val % 2^62 := by
        have e15 : i15 = i14 &&& mk := UScalar.eq_of_val_eq hi15
        rw [hi16, e15, hi14]; exact low62 _ _ hmk
      have hcf2v : cf2.val = cf1.val / 2^62 := by rw [hcf2, Int.shiftRight_eq_div_pow]; rfl
      have hcg2v : cg2.val = cg1.val / 2^62 := by rw [hcg2, Int.shiftRight_eq_div_pow]; rfl
      have hnf1v : nf1.val = nf.val.set (i.val - 1) i13 := by
        rw [hnf1, Array.set_val_eq, hi12]
      have hng1v : ng1.val = ng.val.set (i.val - 1) i16 := by
        rw [hng1, Array.set_val_eq, hi12]
      have hdf := Int.emod_add_mul_ediv cf1.val (2^62)
      have hdg := Int.emod_add_mul_ediv cg1.val (2^62)
      have hmf := Int.emod_nonneg cf1.val (by norm_num : (2:Int)^62 ≠ 0)
      have hmf' := Int.emod_lt_of_pos cf1.val (by norm_num : (0:Int) < 2^62)
      have hmg := Int.emod_nonneg cg1.val (by norm_num : (2:Int)^62 ≠ 0)
      have hmg' := Int.emod_lt_of_pos cg1.val (by norm_num : (0:Int) < 2^62)
      have hii : i17.val - 1 = (i.val - 1) + 1 := by omega
      have hsucc : i17.val = i.val + 1 := by omega
      have hpow : (2 : Int)^(62 * i.val) = 2^(62 * (i.val - 1)) * 2^62 := by
        rw [← pow_add]; congr 1; omega
      have hlin : ∀ a b c : Int, lin3 a b c f g m (i.val + 1) = lin3 a b c f g m i.val +
          (a * (f.val.getD i.val 0#i64).val + b * (g.val.getD i.val 0#i64).val +
            (m.val.getD i.val 0#i64).val * c) * 2^(62 * i.val) :=
        fun a b c => by simp only [lin3, Finset.sum_range_succ]
      rw [hfi'] at b1 b3
      rw [hgi'] at b2 b4
      rw [hmi'] at b5 b6
      have hc1 : -2^65 ≤ cf2.val ∧ cf2.val ≤ 2^65 := by
        rw [hcf2v, hcf1v]; exact column3 cf _ hcf (by constructor <;> omega)
      have hc2 : -2^65 ≤ cg2.val ∧ cg2.val ≤ 2^65 := by
        rw [hcg2v, hcg1v]; exact column3 cg _ hcg (by constructor <;> omega)
      refine ⟨by omega, by omega, hc1.1, hc1.2, hc2.1, hc2.2, ?_, ?_, ?_, ?_, by omega⟩
      · rw [hii, hnf1v, sv_set_at _ _ _ (by omega), ← hii, hsucc, hlin, ← hF, hi13v, hcf2v,
          show i.val + 1 - 1 = i.val by omega, hpow]
        linear_combination (2^62 * 2^(62 * (i.val - 1)) : Int) * hdf +
          (2^62 * 2^(62 * (i.val - 1)) : Int) * hcf1v
      · rw [hii, hng1v, sv_set_at _ _ _ (by omega), ← hii, hsucc, hlin, ← hG, hi16v, hcg2v,
          show i.val + 1 - 1 = i.val by omega, hpow]
        linear_combination (2^62 * 2^(62 * (i.val - 1)) : Int) * hdg +
          (2^62 * 2^(62 * (i.val - 1)) : Int) * hcg1v
      · intro j hj
        rw [hnf1v, getD_set_i64 _ _ _ _ (by omega)]
        by_cases hji : j = i.val - 1
        · rw [ite_eq_left hji, hi13v]; exact ⟨hmf, hmf'⟩
        · rw [ite_eq_right hji]; exact hnf j (by omega)
      · intro j hj
        rw [hng1v, getD_set_i64 _ _ _ _ (by omega)]
        by_cases hji : j = i.val - 1
        · rw [ite_eq_left hji, hi16v]; exact ⟨hmg, hmg'⟩
        · rw [ite_eq_right hji]; exact hng j (by omega)
    · rw [WP.spec_ok]
      have h5 : i.val = 5 := by scalar_tac
      rw [h5] at hF hG hnf hng
      rw [lin3_five] at hF hG
      exact ⟨hcf, hcg, hF, hG, hnf, hng⟩
  · exact ⟨hi1, hi5, hcf, hcg, hF, hG, hnf, hng⟩

theorem hcast_u64_int {ty : IScalarTy} (c : IScalar ty) :
    ((IScalar.hcast .U64 c).val : Int) = c.val % 2^64 := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]; rfl

theorem mod64_62 (x : Int) : Int.ModEq (2^62) (x % 2^64) x :=
  (Int.mod_modEq x (2^64)).of_dvd (by norm_num)

/-- `update_de`'s correction digit: `(inv cd + md) mod 2^62`, through `u64` words. -/
theorem corr_digit (inv : Std.U64) (cd : Std.I128) (md : Std.I64) (mk : Std.U64)
    (hmk : mk.val = 2^62 - 1) :
    (UScalar.hcast .I64 ((core.num.U64.wrapping_add
      (core.num.U64.wrapping_mul inv (IScalar.hcast .U64 cd)) (IScalar.hcast .U64 md)) &&& mk)).val
      = (inv.val * cd.val + md.val) % 2^62 := by
  have hw : ((core.num.U64.wrapping_add (core.num.U64.wrapping_mul inv (IScalar.hcast .U64 cd))
      (IScalar.hcast .U64 md)).val : Int)
      = ((inv.val * (cd.val % 2^64)) % 2^64 + md.val % 2^64) % 2^64 := by
    rw [core.num.U64.wrapping_add_val_eq, u64_size, wrapping_mul_val]
    push_cast
    rw [hcast_u64_int, hcast_u64_int]
    norm_num
  have hand : ((core.num.U64.wrapping_add (core.num.U64.wrapping_mul inv (IScalar.hcast .U64 cd))
      (IScalar.hcast .U64 md)) &&& mk).val
      = (core.num.U64.wrapping_add (core.num.U64.wrapping_mul inv (IScalar.hcast .U64 cd))
        (IScalar.hcast .U64 md)).val % 2^62 := by
    rw [UScalar.val_and, hmk, Nat.and_two_pow_sub_one_eq_mod]
  rw [hcast_small _ (by rw [hand]; omega), hand]
  push_cast
  rw [hw]
  have := ((mod64_62 _).trans (((mod64_62 _).trans ((mod64_62 cd.val).mul_left inv.val)).add
    (mod64_62 md.val)))
  exact this

/-- A row of a batch matrix moves values within `K` to within `2^62 K`. -/
theorem mat_bound (u v a b K : Int) (huv : |u| + |v| ≤ 2^62) (ha : |a| ≤ K) (hb : |b| ≤ K) :
    |u * a + v * b| ≤ 2^62 * K := by
  have hK : 0 ≤ K := le_trans (abs_nonneg _) ha
  calc |u * a + v * b| ≤ |u * a| + |v * b| := abs_add_le _ _
    _ = |u| * |a| + |v| * |b| := by rw [abs_mul, abs_mul]
    _ ≤ |u| * K + |v| * K :=
        add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    _ = (|u| + |v|) * K := by ring
    _ ≤ 2^62 * K := mul_le_mul_of_nonneg_right huv hK

/-- The low limb is the value modulo `2^62`, for limbs `0` to `3` in `[0, 2^62)`. -/
theorem sval_modEq (a : Array Std.I64 5#usize) :
    Int.ModEq (2^62) (sval a) (a.val.getD 0 0#i64).val := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-((a.val.getD 1 0#i64).val + 2^62 * (a.val.getD 2 0#i64).val +
    2^124 * (a.val.getD 3 0#i64).val + 2^186 * (a.val.getD 4 0#i64).val), ?_⟩
  unfold sval
  ring

/-- The correction makes the low column divisible: `cd + m0 (md - (inv cd + md mod 2^62))`. -/
theorem corr_exact (cd md m0 inv P : Int) (hP : Int.ModEq (2^62) P m0)
    (hinv : Int.ModEq (2^62) (P * inv) 1) :
    (cd + m0 * (md - (inv * cd + md) % 2^62)) % 2^62 = 0 := by
  have hw : Int.ModEq (2^62) ((inv * cd + md) % 2^62) (inv * cd + md) := Int.mod_modEq _ _
  have hm : Int.ModEq (2^62) (m0 * inv) 1 := (hP.symm.mul_right inv).trans hinv
  have : Int.ModEq (2^62) (cd + m0 * (md - (inv * cd + md) % 2^62)) 0 :=
    calc cd + m0 * (md - (inv * cd + md) % 2^62)
        ≡ cd + m0 * (md - (inv * cd + md)) [ZMOD 2^62] :=
          ((hw.sub_left md).mul_left m0).add_left cd
      _ = cd - (m0 * inv) * cd := by ring
      _ ≡ cd - 1 * cd [ZMOD 2^62] := (hm.mul_right cd).sub_left cd
      _ = 0 := by ring
  exact this

set_option exponentiation.threshold 320 in
set_option maxHeartbeats 1000000 in
/-- `update_de`: `(t [d, e] + p [md, me]) / 2^62`, exact, with `d` and `e` kept in `(-2p, p)`:
each result times `2^62` is the row applied to `d` and `e` plus a multiple of `p`. -/
@[step] theorem update_de_spec (d e : Array Std.I64 5#usize) (t : safegcd.Transition)
    (sg : safegcd.Modulus256) (P : Nat) (hsg : SafegcdFor sg P) (hP : 0 < P)
    (hP256 : P < 2^256)
    (hm : ∀ k < 5, 0 ≤ (sg.limbs.val.getD k 0#i64).val ∧ (sg.limbs.val.getD k 0#i64).val < 2^62)
    (hu : B62 t.u.val) (hv : B62 t.v.val) (hq : B62 t.q.val) (hr : B62 t.r.val)
    (huv : |t.u.val| + |t.v.val| ≤ 2^62) (hqr : |t.q.val| + |t.r.val| ≤ 2^62)
    (hdl : ∀ k < 4, 0 ≤ (d.val.getD k 0#i64).val ∧ (d.val.getD k 0#i64).val < 2^62)
    (hel : ∀ k < 4, 0 ≤ (e.val.getD k 0#i64).val ∧ (e.val.getD k 0#i64).val < 2^62)
    (hd4 : B62 (d.val.getD 4 0#i64).val) (he4 : B62 (e.val.getD 4 0#i64).val)
    (hD : -(2 * (P : Int)) < sval d ∧ sval d < P) (hE : -(2 * (P : Int)) < sval e ∧ sval e < P) :
    safegcd.update_de d e t sg ⦃ res =>
      (∃ k : Int, 2^62 * sval res.1 = t.u.val * sval d + t.v.val * sval e + P * k) ∧
      (∃ k : Int, 2^62 * sval res.2 = t.q.val * sval d + t.r.val * sval e + P * k) ∧
      (-(2 * (P : Int)) < sval res.1 ∧ sval res.1 < P) ∧
      (-(2 * (P : Int)) < sval res.2 ∧ sval res.2 < P) ∧
      (∀ j < 4, 0 ≤ (res.1.val.getD j 0#i64).val ∧ (res.1.val.getD j 0#i64).val < 2^62) ∧
      (∀ j < 4, 0 ≤ (res.2.val.getD j 0#i64).val ∧ (res.2.val.getD j 0#i64).val < 2^62) ∧
      (t.v.val = 0 → sval d = 0 → sval res.1 = 0) ⦄ := by
  unfold safegcd.update_de
  rw [limbs_eq]
  have hd : ∀ k < 5, B62 (d.val.getD k 0#i64).val := fun k hk => by
    by_cases h4 : k = 4
    · subst h4; exact hd4
    · have := hdl k (by omega); constructor <;> omega
  have he : ∀ k < 5, B62 (e.val.getD k 0#i64).val := fun k hk => by
    by_cases h4 : k = 4
    · subst h4; exact he4
    · have := hel k (by omega); constructor <;> omega
  have hdt := sval_top d hdl
  have het := sval_top e hel
  step as ⟨i, hi⟩
  have hi4 : i.val = 4 := by scalar_tac
  step as ⟨i1, hi1⟩
  rw [getElem_getD_i64, hi4] at hi1
  step as ⟨sd, hsd, _⟩
  have hsd' := sign_mask i1 sd (by rw [hsd, Int.shiftRight_eq_div_pow]; rfl)
  step as ⟨i2, hi2⟩
  rw [getElem_getD_i64, hi4] at hi2
  step as ⟨se, hse, _⟩
  have hse' := sign_mask i2 se (by rw [hse, Int.shiftRight_eq_div_pow]; rfl)
  have hsdD : sd.val = 0 ↔ 0 ≤ sval d := by
    rw [hsd'.2, hi1]; constructor <;> intro <;> omega
  have hseE : se.val = 0 ↔ 0 ≤ sval e := by
    rw [hse'.2, hi2]; constructor <;> intro <;> omega
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4'⟩
  have hi3v : i3.val = if sd.val = 0 then 0 else t.u.val := by rw [hi3, land_mask _ _ hsd'.1]
  have hi4v : i4.val = if se.val = 0 then 0 else t.v.val := by rw [hi4', land_mask _ _ hse'.1]
  have hau := abs_nonneg t.u.val
  have hav := abs_nonneg t.v.val
  have haq := abs_nonneg t.q.val
  have har := abs_nonneg t.r.val
  have hmdb : -2^62 ≤ i3.val + i4.val ∧ i3.val + i4.val ≤ 2^62 := by
    rw [hi3v, hi4v]
    have h1 := neg_abs_le t.u.val
    have h2 := le_abs_self t.u.val
    have h3 := neg_abs_le t.v.val
    have h4 := le_abs_self t.v.val
    split <;> split <;> constructor <;> linarith
  step as ⟨md, hmd⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hi5v : i5.val = if sd.val = 0 then 0 else t.q.val := by rw [hi5, land_mask _ _ hsd'.1]
  have hi6v : i6.val = if se.val = 0 then 0 else t.r.val := by rw [hi6, land_mask _ _ hse'.1]
  have hmeb : -2^62 ≤ i5.val + i6.val ∧ i5.val + i6.val ≤ 2^62 := by
    rw [hi5v, hi6v]
    have h1 := neg_abs_le t.q.val
    have h2 := le_abs_self t.q.val
    have h3 := neg_abs_le t.r.val
    have h4 := le_abs_self t.r.val
    split <;> split <;> constructor <;> linarith
  step as ⟨me, hme⟩
  step as ⟨d0, hd0⟩
  rw [getElem_getD_i64] at hd0
  step as ⟨p1, hp1⟩
  step as ⟨e0, he0⟩
  rw [getElem_getD_i64] at he0
  have b1 := prod_bound t.u.val d0.val hu (by rw [hd0]; exact hd 0 (by norm_num))
  have b2 := prod_bound t.v.val e0.val hv (by rw [he0]; exact he 0 (by norm_num))
  have b3 := prod_bound t.q.val d0.val hq (by rw [hd0]; exact hd 0 (by norm_num))
  have b4 := prod_bound t.r.val e0.val hr (by rw [he0]; exact he 0 (by norm_num))
  step as ⟨p2, hp2⟩
  step as ⟨cd, hcd⟩
  step as ⟨p3, hp3⟩
  step as ⟨p4, hp4⟩
  step as ⟨ce, hce⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  rw [m62_eq]
  step as ⟨i18, hi18, _⟩
  step as ⟨i19, hi19⟩
  have hw1 : i19.val = (sg.inv62.val * cd.val + md.val) % 2^62 := by
    have e18 : i18 = i16 &&& (UScalar.ofNat 4611686018427387903 (by decide) : Std.U64) :=
      UScalar.eq_of_val_eq hi18
    rw [hi19, e18, hi16, hi14, hi13, hi15]
    exact corr_digit _ _ _ _ m62_val
  have hw1b : 0 ≤ i19.val ∧ i19.val < 2^62 := by
    rw [hw1]; exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  step as ⟨md1, hmd1⟩
  step as ⟨i20, hi20⟩
  step as ⟨i21, hi21⟩
  step as ⟨i22, hi22⟩
  step as ⟨i23, hi23⟩
  step as ⟨i24, hi24, _⟩
  step as ⟨i25, hi25⟩
  have hw2 : i25.val = (sg.inv62.val * ce.val + me.val) % 2^62 := by
    have e24 : i24 = i23 &&& (UScalar.ofNat 4611686018427387903 (by decide) : Std.U64) :=
      UScalar.eq_of_val_eq hi24
    rw [hi25, e24, hi23, hi21, hi20, hi22]
    exact corr_digit _ _ _ _ m62_val
  have hw2b : 0 ≤ i25.val ∧ i25.val < 2^62 := by
    rw [hw2]; exact ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩
  step as ⟨me1, hme1⟩
  step as ⟨m0, hm0⟩
  rw [getElem_getD_i64] at hm0
  have hm0b : 0 ≤ m0.val ∧ m0.val < 2^62 := by rw [hm0]; exact hm 0 (by norm_num)
  have b5 := prod_bound' m0.val md1.val hm0b (by constructor <;> omega)
  have b6 := prod_bound' m0.val me1.val hm0b (by constructor <;> omega)
  step as ⟨p5, hp5⟩
  step as ⟨cd1, hcd1⟩
  step as ⟨p6, hp6⟩
  step as ⟨ce1, hce1⟩
  step as ⟨cd2, hcd2, _⟩
  step as ⟨ce2, hce2, _⟩
  -- the low column is exact
  have hPm : Int.ModEq (2^62) (P : Int) m0.val := by
    rw [hm0, ← hsg.1]; exact sval_modEq _
  have hPinv : Int.ModEq (2^62) ((P : Int) * sg.inv62.val) 1 := by
    have h := hsg.2.1
    unfold Int.ModEq
    exact_mod_cast h
  have hexd : cd1.val % 2^62 = 0 := by
    rw [hcd1, hp5, hmd1, hw1]; exact corr_exact _ _ _ _ _ hPm hPinv
  have hexe : ce1.val % 2^62 = 0 := by
    rw [hce1, hp6, hme1, hw2]; exact corr_exact _ _ _ _ _ hPm hPinv
  have hdd := Int.emod_add_mul_ediv cd1.val (2^62)
  have hde := Int.emod_add_mul_ediv ce1.val (2^62)
  rw [hexd] at hdd
  rw [hexe] at hde
  have hcd2v : cd2.val = cd1.val / 2^62 := by rw [hcd2, Int.shiftRight_eq_div_pow]; rfl
  have hce2v : ce2.val = ce1.val / 2^62 := by rw [hce2, Int.shiftRight_eq_div_pow]; rfl
  rw [hd0] at b1 b3
  rw [he0] at b2 b4
  have hcdv : cd.val = t.u.val * (d.val.getD 0 0#i64).val + t.v.val * (e.val.getD 0 0#i64).val := by
    rw [hcd, hp1, hp2, hd0, he0]
  have hcev : ce.val = t.q.val * (d.val.getD 0 0#i64).val + t.r.val * (e.val.getD 0 0#i64).val := by
    rw [hce, hp3, hp4, hd0, he0]
  step with update_de_loop_spec (UScalar.ofNat 4611686018427387903 (by decide)) m62_val d e
    t.u t.v t.q t.r sg.limbs md1 me1 hm hu hv hq hr hd he cd2 ce2
    (Array.repeat 5#usize 0#i64) (Array.repeat 5#usize 0#i64) 1#usize (by simp) (by simp)
    (by rw [hcd2v, hcd1, hp5, hcdv]; constructor <;> omega)
    (by rw [hce2v, hce1, hp6, hcev]; constructor <;> omega)
    (by simp only [show (1#usize).val = 1 from rfl, lin3, sv, Finset.sum_range_one]
        rw [hcd2v, ← hm0]; linear_combination hdd + (hcd1.trans (by rw [hp5, hcdv]) : _))
    (by simp only [show (1#usize).val = 1 from rfl, lin3, sv, Finset.sum_range_one]
        rw [hce2v, ← hm0]; linear_combination hde + (hce1.trans (by rw [hp6, hcev]) : _))
    (fun j hj => by simp at hj) (fun j hj => by simp at hj)
    as ⟨cd3, ce3, nd1, ne1, _, _, _, _, hF, hG, hnd, hne⟩
  rw [hsg.1] at hF hG
  have hmdv : md.val = (if sd.val = 0 then 0 else t.u.val) + (if se.val = 0 then 0 else t.v.val) := by
    rw [hmd, hi3v, hi4v]
  have hmev : me.val = (if sd.val = 0 then 0 else t.q.val) + (if se.val = 0 then 0 else t.r.val) := by
    rw [hme, hi5v, hi6v]
  have hDt : |sval d + (if sd.val = 0 then 0 else (P : Int))| ≤ P - 1 := by
    rw [abs_le]; split <;> rename_i h
    · have := hsdD.mp h; constructor <;> omega
    · have : ¬ 0 ≤ sval d := fun h' => h (hsdD.mpr h'); constructor <;> omega
  have hEt : |sval e + (if se.val = 0 then 0 else (P : Int))| ≤ P - 1 := by
    rw [abs_le]; split <;> rename_i h
    · have := hseE.mp h; constructor <;> omega
    · have : ¬ 0 ≤ sval e := fun h' => h (hseE.mpr h'); constructor <;> omega
  have hrowd := abs_le.mp (mat_bound _ _ _ _ _ huv hDt hEt)
  have hrowe := abs_le.mp (mat_bound _ _ _ _ _ hqr hDt hEt)
  have hXd : t.u.val * sval d + t.v.val * sval e + md1.val * P =
      t.u.val * (sval d + (if sd.val = 0 then 0 else (P : Int))) +
        t.v.val * (sval e + (if se.val = 0 then 0 else (P : Int))) - i19.val * P := by
    rw [hmd1, hmdv]; split <;> split <;> ring
  have hXe : t.q.val * sval d + t.r.val * sval e + me1.val * P =
      t.q.val * (sval d + (if sd.val = 0 then 0 else (P : Int))) +
        t.r.val * (sval e + (if se.val = 0 then 0 else (P : Int))) - i25.val * P := by
    rw [hme1, hmev]; split <;> split <;> ring
  have hwP1 : 0 ≤ i19.val * (P : Int) ∧ i19.val * (P : Int) ≤ (2^62 - 1) * P :=
    ⟨mul_nonneg hw1b.1 (by positivity), mul_le_mul_of_nonneg_right (by omega) (by positivity)⟩
  have hwP2 : 0 ≤ i25.val * (P : Int) ∧ i25.val * (P : Int) ≤ (2^62 - 1) * P :=
    ⟨mul_nonneg hw2b.1 (by positivity), mul_le_mul_of_nonneg_right (by omega) (by positivity)⟩
  have hsvd := sv_four_bounds nd1.val hnd
  have hsve := sv_four_bounds ne1.val hne
  have hrd : -(2 * (P : Int)) < sv nd1.val 4 + 2^248 * cd3.val ∧
      sv nd1.val 4 + 2^248 * cd3.val < P := by
    have h := hF
    rw [hXd] at h
    generalize t.u.val * (sval d + (if sd.val = 0 then 0 else (P : Int))) +
      t.v.val * (sval e + (if se.val = 0 then 0 else (P : Int))) = Y at h hrowd
    generalize i19.val * (P : Int) = Z at h hwP1
    constructor <;> linarith
  have hre : -(2 * (P : Int)) < sv ne1.val 4 + 2^248 * ce3.val ∧
      sv ne1.val 4 + 2^248 * ce3.val < P := by
    have h := hG
    rw [hXe] at h
    generalize t.q.val * (sval d + (if sd.val = 0 then 0 else (P : Int))) +
      t.r.val * (sval e + (if se.val = 0 then 0 else (P : Int))) = Y at h hrowe
    generalize i25.val * (P : Int) = Z at h hwP2
    constructor <;> linarith
  have htd : -2^63 ≤ cd3.val ∧ cd3.val < 2^63 := by constructor <;> omega
  have hte : -2^63 ≤ ce3.val ∧ ce3.val < 2^63 := by constructor <;> omega
  step as ⟨i29, hi29⟩
  step as ⟨nd2, hnd2⟩
  step as ⟨i30, hi30⟩
  step as ⟨ne2, hne2⟩
  have hld := nd1.property
  have hle := ne1.property
  simp only [show (5#usize).val = 5 from rfl] at hld hle
  have hnd2v : nd2.val = nd1.val.set 4 i29 := by rw [hnd2, Array.set_val_eq, hi4]
  have hne2v : ne2.val = ne1.val.set 4 i30 := by rw [hne2, Array.set_val_eq, hi4]
  have hsd2 : sval nd2 = sv nd1.val 4 + 2^248 * cd3.val := by
    rw [← sv_five, hnd2v, sv_set_at _ _ _ (by omega), hi29, cast_i64 _ htd]; ring
  have hse2 : sval ne2 = sv ne1.val 4 + 2^248 * ce3.val := by
    rw [← sv_five, hne2v, sv_set_at _ _ _ (by omega), hi30, cast_i64 _ hte]; ring
  rw [← hsd2] at hrd
  rw [← hse2] at hre
  refine ⟨⟨md1.val, by rw [hsd2, hF]; ring⟩, ⟨me1.val, by rw [hse2, hG]; ring⟩,
    hrd.1, hrd.2, hre.1, hre.2, fun j hj => ?_, fun j hj => ?_, fun hvz hdz => ?_⟩
  · rw [hnd2v, getD_set_i64 _ _ _ _ (by omega), ite_eq_right (by omega)]; exact hnd j hj
  · rw [hne2v, getD_set_i64 _ _ _ _ (by omega), ite_eq_right (by omega)]; exact hne j hj
  · have l0 := hdl 0 (by norm_num)
    have l1 := hdl 1 (by norm_num)
    have l2 := hdl 2 (by norm_num)
    have l3 := hdl 3 (by norm_num)
    have h4 : (d.val.getD 4 0#i64).val = 0 := by rw [hdz] at hdt; omega
    have h0 : (d.val.getD 0 0#i64).val = 0 := by unfold sval at hdz; omega
    have hsd0 : sd.val = 0 := hsdD.mpr (by omega)
    have hmd0 : md.val = 0 := by rw [hmdv, hsd0, hvz]; simp
    have hcd0 : cd.val = 0 := by rw [hcdv, h0, hvz]; ring
    have hmd10 : md1.val = 0 := by rw [hmd1, hw1, hcd0, hmd0]; simp
    rw [hdz, hvz, hmd10] at hF
    rw [hsd2]
    linarith

/-! ## The division step on integers -/

/-- The state of the division steps: `zeta`, `f`, `g` and the matrix `[u v; q r]`. -/
structure DS where
  z : Int
  f : Int
  g : Int
  u : Int
  v : Int
  q : Int
  r : Int

/-- One division step as `divsteps` takes it, on integers: with `g` odd, add `f` to `g` (subtract
where `zeta < 0`, then swap), then halve `g` and double the first row. -/
def dstep (s : DS) : DS :=
  if s.g % 2 = 1 then
    if s.z < 0 then
      { z := -s.z - 2, f := s.g, g := (s.g - s.f) / 2, u := 2 * s.q, v := 2 * s.r,
        q := s.q - s.u, r := s.r - s.v }
    else
      { z := s.z - 1, f := s.f, g := (s.g + s.f) / 2, u := 2 * s.u, v := 2 * s.v,
        q := s.q + s.u, r := s.r + s.v }
  else
    { z := s.z - 1, f := s.f, g := s.g / 2, u := 2 * s.u, v := 2 * s.v, q := s.q, r := s.r }

/-- The matrix stays scaled: `u f0 + v g0 = 2^k f` and `q f0 + r g0 = 2^k g` after each step that
adds one to `k`, for odd `f`. -/
theorem dstep_rows (s : DS) (f0 g0 : Int) (k : Nat) (hf : s.f % 2 = 1)
    (h1 : s.u * f0 + s.v * g0 = 2^k * s.f) (h2 : s.q * f0 + s.r * g0 = 2^k * s.g) :
    (dstep s).u * f0 + (dstep s).v * g0 = 2^(k + 1) * (dstep s).f ∧
      (dstep s).q * f0 + (dstep s).r * g0 = 2^(k + 1) * (dstep s).g ∧ (dstep s).f % 2 = 1 := by
  unfold dstep
  split
  · rename_i hg
    have he1 : (s.g - s.f) % 2 = 0 := by omega
    have he2 : (s.g + s.f) % 2 = 0 := by omega
    split
    · refine ⟨?_, ?_, hg⟩
      · simp only; rw [pow_succ]; linear_combination 2 * h2
      · simp only
        rw [pow_succ, mul_assoc, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero he1)]
        linear_combination h2 - h1
    · refine ⟨?_, ?_, hf⟩
      · simp only; rw [pow_succ]; linear_combination 2 * h1
      · simp only
        rw [pow_succ, mul_assoc, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero he2)]
        linear_combination h2 + h1
  · rename_i hg
    have he : s.g % 2 = 0 := by omega
    refine ⟨?_, ?_, hf⟩
    · simp only; rw [pow_succ]; linear_combination 2 * h1
    · simp only
      rw [pow_succ, mul_assoc, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero he)]
      exact h2

/-- The matrix rows grow by at most a factor of two a step. -/
theorem dstep_bound (s : DS) (B : Int) (h1 : |s.u| + |s.v| ≤ B) (h2 : |s.q| + |s.r| ≤ B) :
    |(dstep s).u| + |(dstep s).v| ≤ 2 * B ∧ |(dstep s).q| + |(dstep s).r| ≤ 2 * B := by
  have a1 := abs_sub s.q s.u
  have a2 := abs_sub s.r s.v
  have a3 := abs_add_le s.q s.u
  have a4 := abs_add_le s.r s.v
  unfold dstep
  split
  · split
    · simp only [abs_mul, abs_two]; constructor <;> linarith
    · simp only [abs_mul, abs_two]; constructor <;> linarith
  · simp only [abs_mul, abs_two]; constructor <;> linarith [abs_nonneg s.q, abs_nonneg s.r]

theorem dstep_z (s : DS) : |(dstep s).z| ≤ |s.z| + 2 := by
  have h1 := neg_abs_le s.z
  have h2 := le_abs_self s.z
  unfold dstep
  split
  · split
    · show |-s.z - 2| ≤ _; rw [abs_le]; constructor <;> linarith
    · show |s.z - 1| ≤ _; rw [abs_le]; constructor <;> linarith
  · show |s.z - 1| ≤ _; rw [abs_le]; constructor <;> linarith

/-! ## Word-level selection in `divsteps` -/

/-- A word masked by all zeros or all ones. -/
theorem u_and_sel (y m : Std.U64) (c : Prop) [Decidable c]
    (hm : m.val = if c then 2^64 - 1 else 0) : (y &&& m).val = if c then y.val else 0 := by
  rw [UScalar.val_and, hm]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (u64_lt y)]
  · exact Nat.and_zero _

/-- A word negated under a mask: `(x ^ m) - m`. -/
theorem u_neg_sel (x m : Std.U64) (c : Prop) [Decidable c]
    (hm : m.val = if c then 2^64 - 1 else 0) :
    Int.ModEq (2^64) (core.num.U64.wrapping_sub (x ^^^ m) m).val
      (if c then -(x.val : Int) else x.val) := by
  have hx := u64_lt x
  rw [core.num.U64.wrapping_sub_val_eq, u64_size, UScalar.val_xor, hm]
  split
  · have hxor : x.val ^^^ (2^64 - 1) = 2^64 - 1 - x.val := by
      have e : x.val ^^^ (2^64 - 1) = (x.bv ^^^ BitVec.allOnes 64).toNat := by
        rw [BitVec.toNat_xor, BitVec.toNat_allOnes]; rfl
      rw [e, BitVec.xor_allOnes, BitVec.toNat_not]; rfl
    rw [hxor]
    unfold Int.ModEq
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2^64), Nat.cast_sub (by omega : x.val ≤ 2^64 - 1)]
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
    omega
  · rw [Nat.xor_zero]
    unfold Int.ModEq
    push_cast
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
    omega

theorem u_add (a b : Std.U64) :
    Int.ModEq (2^64) (core.num.U64.wrapping_add a b).val ((a.val : Int) + b.val) := by
  rw [core.num.U64.wrapping_add_val_eq, u64_size]
  unfold Int.ModEq
  push_cast
  exact Int.emod_emod_of_dvd _ (dvd_refl _)

/-- A word as an integer mod `2^64` is its residue, and conversely. -/
theorem u_mod (x : Std.U64) (X : Int) (h : Int.ModEq (2^64) x.val X) :
    (x.val : Int) = X % 2^64 := by
  have := u64_lt x
  rw [← h]; exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

/-- Halving keeps a congruence one bit shorter. -/
theorem half_modEq (a b : Int) (m : Nat) (h : Int.ModEq (2^(m+1)) a b) :
    Int.ModEq (2^m) (a / 2) (b / 2) := by
  obtain ⟨t, ht⟩ := (Int.modEq_iff_dvd.mp h)
  rw [Int.modEq_iff_dvd]
  refine ⟨t, ?_⟩
  have ha : a = b + 2^(m+1) * (-t) := by linarith
  rw [ha, pow_succ]
  have : (b + 2^m * 2 * (-t)) / 2 = b / 2 + 2^m * (-t) := by
    rw [show b + 2^m * 2 * (-t) = b + (2^m * (-t)) * 2 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num)]
  rw [this]; ring

theorem hcast_i64_sel (m : Std.U64) (c : Prop) [Decidable c]
    (hm : m.val = if c then 2^64 - 1 else 0) :
    (UScalar.hcast .I64 m).val = if c then -1 else 0 := by
  rw [UScalar.hcast_val_eq, hm]
  split <;> rfl

theorem me_eq {n a b c : Int} (h : Int.ModEq n a b) (e : b = c) : Int.ModEq n a c := e ▸ h

theorem z64 {a b : Int} (h : Int.ModEq (2^64) a b) : (a : ZMod (2^64)) = b :=
  (ZMod.intCast_eq_intCast_iff a b (2^64)).mpr (by exact_mod_cast h)

theorem zm64 {a b : Int} (h : (a : ZMod (2^64)) = b) : Int.ModEq (2^64) a b := by
  have := (ZMod.intCast_eq_intCast_iff a b (2^64)).mp h
  exact_mod_cast this

theorem shl1_z (a b : Std.U64) (h : b.val = (a.val <<< 1) % U64.size) :
    ((b.val : Int) : ZMod (2^64)) = 2 * ((a.val : Int) : ZMod (2^64)) := by
  have e : Int.ModEq (2^64) b.val (2 * a.val) := by
    unfold Int.ModEq
    rw [h, Nat.shiftLeft_eq, u64_size_eq]
    push_cast
    rw [Int.emod_emod_of_dvd _ dvd_rfl]
    ring_nf
  have := z64 e
  push_cast at this
  exact this

/-- The start of a batch: `zeta`, `f`, `g` and the matrix `8 I`. -/
def s0 (z F G : Int) : DS := ⟨z, F, G, 8, 0, 0, 8⟩

theorem steps_eq : safegcd.STEPS = 59#u32 := by unfold safegcd.STEPS; rfl

theorem iter_z (k : Nat) (s : DS) : |(dstep^[k] s).z| ≤ |s.z| + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := dstep_z (dstep^[k] s)
    push_cast; linarith

theorem iter_rows (k : Nat) (s : DS) (F G : Int) (j : Nat) (hf : s.f % 2 = 1)
    (h1 : s.u * F + s.v * G = 2^j * s.f) (h2 : s.q * F + s.r * G = 2^j * s.g) :
    (dstep^[k] s).u * F + (dstep^[k] s).v * G = 2^(j + k) * (dstep^[k] s).f ∧
      (dstep^[k] s).q * F + (dstep^[k] s).r * G = 2^(j + k) * (dstep^[k] s).g ∧
      (dstep^[k] s).f % 2 = 1 := by
  induction k with
  | zero => exact ⟨h1, h2, hf⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact dstep_rows _ F G (j + k) ih.2.2 ih.1 ih.2.1

theorem iter_bound (k : Nat) (s : DS) (B : Int) (h1 : |s.u| + |s.v| ≤ B) (h2 : |s.q| + |s.r| ≤ B) :
    |(dstep^[k] s).u| + |(dstep^[k] s).v| ≤ 2^k * B ∧
      |(dstep^[k] s).q| + |(dstep^[k] s).r| ≤ 2^k * B := by
  induction k with
  | zero => simp only [Function.iterate_zero, id, pow_zero, one_mul]; exact ⟨h1, h2⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2^k : Int) 2, mul_assoc]
    exact dstep_bound _ _ ih.1 ih.2

theorem iter_bound59 (z F G : Int) :
    |(dstep^[59] (s0 z F G)).u| + |(dstep^[59] (s0 z F G)).v| ≤ 2^62 ∧
      |(dstep^[59] (s0 z F G)).q| + |(dstep^[59] (s0 z F G)).r| ≤ 2^62 := by
  have := iter_bound 59 (s0 z F G) 8 (by simp [s0]) (by simp [s0])
  norm_num at this ⊢
  exact this

/-- The start of a packed run: `zeta`, `f`, `g` and the identity matrix. -/
def s1 (z F G : Int) : DS := ⟨z, F, G, 1, 0, 0, 1⟩

theorem run_eq : safegcd.RUN = 30#u32 := by unfold safegcd.RUN; rfl

theorem scale_eq : safegcd.SCALE = 62#u32 := by unfold safegcd.SCALE; rfl

/-- `a ^ ((a ^ b) & m)` under a mask of all ones or zeros: `b` where the mask is ones. -/
theorem u_xor_sel (a b m : Std.U64) (c : Prop) [Decidable c]
    (hm : m.val = if c then 2^64 - 1 else 0) :
    (a ^^^ ((a ^^^ b) &&& m)).val = if c then b.val else a.val := by
  rw [UScalar.val_xor, u_and_sel (a ^^^ b) m c hm]
  split
  · rw [UScalar.val_xor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rw [Nat.xor_zero]

/-- The steps of a packed run match `dstep`: the matrix rows as words `u + 2^32 v` and
`q + 2^32 r` modulo `2^64`, and `f`, `g` on the low `K - i` bits that the steps still read. -/
theorem packed_loop_spec (z0 F G : Int) (hF : F % 2 = 1) (hz0 : |z0| ≤ 2^41)
    (n : Std.U32) (hn : n.val ≤ 30) (K : Nat) (hK1 : n.val ≤ K) (hK2 : K ≤ 64)
    (zeta : Std.I64) (f g uv qr : Std.U64) (i : Std.U32) (hi : i.val ≤ n.val)
    (hz : zeta.val = (dstep^[i.val] (s1 z0 F G)).z)
    (huv : Int.ModEq (2^64) uv.val
      ((dstep^[i.val] (s1 z0 F G)).u + 2^32 * (dstep^[i.val] (s1 z0 F G)).v))
    (hqr : Int.ModEq (2^64) qr.val
      ((dstep^[i.val] (s1 z0 F G)).q + 2^32 * (dstep^[i.val] (s1 z0 F G)).r))
    (hf : Int.ModEq (2^(K - i.val)) f.val (dstep^[i.val] (s1 z0 F G)).f)
    (hg : Int.ModEq (2^(K - i.val)) g.val (dstep^[i.val] (s1 z0 F G)).g) :
    safegcd.packed_loop zeta f g n uv qr i ⦃ res =>
      res.1.val = (dstep^[n.val] (s1 z0 F G)).z ∧
      Int.ModEq (2^64) res.2.1.val
        ((dstep^[n.val] (s1 z0 F G)).u + 2^32 * (dstep^[n.val] (s1 z0 F G)).v) ∧
      Int.ModEq (2^64) res.2.2.val
        ((dstep^[n.val] (s1 z0 F G)).q + 2^32 * (dstep^[n.val] (s1 z0 F G)).r) ⦄ := by
  unfold safegcd.packed_loop
  apply loop.spec_decr_nat
    (fun (y : Std.I64 × Std.U64 × Std.U64 × Std.U64 × Std.U64 × Std.U32) =>
      n.val - y.2.2.2.2.2.val)
    (fun y => y.2.2.2.2.2.val ≤ n.val ∧
      y.1.val = (dstep^[y.2.2.2.2.2.val] (s1 z0 F G)).z ∧
      Int.ModEq (2^64) y.2.2.2.1.val ((dstep^[y.2.2.2.2.2.val] (s1 z0 F G)).u +
        2^32 * (dstep^[y.2.2.2.2.2.val] (s1 z0 F G)).v) ∧
      Int.ModEq (2^64) y.2.2.2.2.1.val ((dstep^[y.2.2.2.2.2.val] (s1 z0 F G)).q +
        2^32 * (dstep^[y.2.2.2.2.2.val] (s1 z0 F G)).r) ∧
      Int.ModEq (2^(K - y.2.2.2.2.2.val)) y.2.1.val (dstep^[y.2.2.2.2.2.val] (s1 z0 F G)).f ∧
      Int.ModEq (2^(K - y.2.2.2.2.2.val)) y.2.2.1.val (dstep^[y.2.2.2.2.2.val] (s1 z0 F G)).g)
  · rintro ⟨zeta, f, g, uv, qr, i⟩ ⟨hi, hz, huv, hqr, hf, hg⟩
    simp only at hi hz huv hqr hf hg ⊢
    unfold safegcd.packed_loop.body
    split
    · have hin : i.val < n.val := by scalar_tac
      generalize hs : dstep^[i.val] (s1 z0 F G) = s at hz huv hqr hf hg
      have hfo : s.f % 2 = 1 := by
        rw [← hs]
        exact (iter_rows i.val (s1 z0 F G) F G 0 hF (by simp [s1]) (by simp [s1])).2.2
      have hzb : |s.z| ≤ 2^41 + 60 := by
        rw [← hs]
        have h1 := iter_z i.val (s1 z0 F G)
        have h2 : (s1 z0 F G).z = z0 := rfl
        have h3 : ((i.val : Nat) : Int) ≤ 30 := by exact_mod_cast (by omega : i.val ≤ 30)
        rw [h2] at h1
        linarith
      have hM : (2:Int)^(K - i.val) = 2^(K - (i.val + 1) + 1) := by congr 1; omega
      have hdvd : (2:Int)^(K - i.val) ∣ 2^64 := pow_dvd_pow 2 (by omega)
      have hdvd2 : (2:Int) ∣ 2^(K - i.val) := dvd_pow_self 2 (by omega)
      have hdvd' : (2:Int)^(K - (i.val + 1)) ∣ 2^(K - i.val) := pow_dvd_pow 2 (by omega)
      step as ⟨i1, hi1⟩
      have hm1 := sign_mask zeta i1 (by rw [hi1, Int.shiftRight_eq_div_pow]; rfl)
      step as ⟨neg, hneg⟩
      have hnegv : neg.val = if s.z < 0 then 2^64 - 1 else 0 := by
        have h := hcast_u64_int i1
        rw [← hneg] at h
        rw [← hz]
        split
        · have e : i1.val = -1 := by
            rcases hm1.1 with h' | h'
            · exact absurd (hm1.2.mp h') (by omega)
            · exact h'
          rw [e] at h; norm_num at h; omega
        · rw [hm1.2.mpr (by omega)] at h; norm_num at h; omega
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = g.val % 2 := by
        rw [hi2, UScalar.val_and]; exact Nat.and_one_is_mod _
      have hgp : ((g.val : Nat) : Int) % 2 = s.g % 2 := (hg.of_dvd hdvd2)
      step as ⟨odd, hodd⟩
      have hoddv : odd.val = if s.g % 2 = 1 then 2^64 - 1 else 0 := by
        rw [hodd, hi2v]; split <;> omega
      step as ⟨swap, hswap⟩
      have hswv : swap.val = if s.g % 2 = 1 ∧ s.z < 0 then 2^64 - 1 else 0 := by
        rw [hswap, u_and_sel neg odd _ hoddv, hnegv]
        split_ifs <;> first | rfl | (exfalso; tauto)
      step as ⟨i3, hi3⟩
      step as ⟨x, hx⟩
      have hxv : Int.ModEq (2^64) x.val (if s.z < 0 then -(f.val : Int) else f.val) := by
        rw [hx, UScalar.eq_of_val_eq hi3]; exact u_neg_sel f neg _ hnegv
      step as ⟨i4, hi4⟩
      step as ⟨y, hy⟩
      have hyv : Int.ModEq (2^64) y.val (if s.z < 0 then -(uv.val : Int) else uv.val) := by
        rw [hy, UScalar.eq_of_val_eq hi4]; exact u_neg_sel uv neg _ hnegv
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨f1, hf1⟩
      have hf1v : f1.val = if s.g % 2 = 1 ∧ s.z < 0 then g.val else f.val := by
        rw [hf1, UScalar.eq_of_val_eq hi6, UScalar.eq_of_val_eq hi5]
        exact u_xor_sel f g swap _ hswv
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      step as ⟨uv1, huv1⟩
      have huv1v : uv1.val = if s.g % 2 = 1 ∧ s.z < 0 then qr.val else uv.val := by
        rw [huv1, UScalar.eq_of_val_eq hi8, UScalar.eq_of_val_eq hi7]
        exact u_xor_sel uv qr swap _ hswv
      step as ⟨i9, hi9⟩
      have hi9v := u_and_sel x odd _ hoddv
      rw [← hi9] at hi9v
      step as ⟨g1, hg1⟩
      have hg1v := u_add g i9
      rw [← hg1] at hg1v
      step as ⟨i10, hi10⟩
      have hi10v := u_and_sel y odd _ hoddv
      rw [← hi10] at hi10v
      step as ⟨qr1, hqr1⟩
      have hqr1v := u_add qr i10
      rw [← hqr1] at hqr1v
      step as ⟨i11, hi11⟩
      have hi11v := hcast_i64_sel swap _ hswv
      rw [← hi11] at hi11v
      step as ⟨i12, hi12⟩
      have hi12v := lxor_mask zeta i11 (by rw [hi11v]; split <;> simp)
      rw [← hi12] at hi12v
      have hzb' := abs_le.mp hzb
      have hi12b : -2^62 ≤ i12.val ∧ i12.val ≤ 2^62 := by
        rw [hi12v, hi11v, hz]; split_ifs <;> constructor <;> omega
      step as ⟨zeta1, hzeta1⟩
      step as ⟨g2, hg2, _⟩
      step as ⟨uv2, huv2, _⟩
      step as ⟨i13, hi13⟩
      have hg2i : ((g2.val : Nat) : Int) = ((g1.val : Nat) : Int) / 2 := by
        rw [hg2, Nat.shiftRight_eq_div_pow]; omega
      have Zuv2 := shl1_z uv1 uv2 huv2
      have Zuv := z64 huv
      have Zqr := z64 hqr
      push_cast at Zuv2 Zuv Zqr
      rw [hi13, Function.iterate_succ_apply', hs]
      by_cases hgo : s.g % 2 = 1
      · by_cases hzn : s.z < 0
        · simp only [hgo, hzn, ↓reduceIte] at hxv hyv hi9v hi10v
          simp only [hgo, hzn, and_self, ↓reduceIte] at hi11v hf1v huv1v
          rw [hi9v] at hg1v
          rw [hi10v] at hqr1v
          rw [hi11v] at hi12v
          rw [huv1v] at Zuv2
          have Zx := z64 hxv
          have Zy := z64 hyv
          have Zg1 := z64 hg1v
          have Zqr1 := z64 hqr1v
          push_cast at Zx Zy Zg1 Zqr1
          have hc : dstep s = ⟨-s.z - 2, s.g, (s.g - s.f) / 2, 2 * s.q,
              2 * s.r, s.q - s.u, s.r - s.v⟩ := by
            simp only [dstep, hgo, hzn, ↓reduceIte]
          rw [hc]
          dsimp only
          have hgf : Int.ModEq (2^64) g1.val ((g.val : Int) - f.val) :=
            zm64 (by push_cast; rw [Zg1, Zx]; ring)
          have hg1m := (hgf.of_dvd hdvd).trans (hg.sub hf)
          rw [hM] at hg1m
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
          · norm_num at hi12v; omega
          · apply zm64; push_cast; rw [Zuv2, Zqr]; ring
          · apply zm64; push_cast; rw [Zqr1, Zy, Zqr, Zuv]; ring
          · rw [hf1v]; exact hg.of_dvd hdvd'
          · rw [hg2i]; exact half_modEq _ _ _ hg1m
        · simp only [hgo, hzn, ↓reduceIte] at hxv hyv hi9v hi10v
          simp only [hgo, hzn, and_false, ↓reduceIte] at hi11v hf1v huv1v
          rw [hi9v] at hg1v
          rw [hi10v] at hqr1v
          rw [hi11v] at hi12v
          rw [huv1v] at Zuv2
          have Zx := z64 hxv
          have Zy := z64 hyv
          have Zg1 := z64 hg1v
          have Zqr1 := z64 hqr1v
          push_cast at Zx Zy Zg1 Zqr1
          have hc : dstep s = ⟨s.z - 1, s.f, (s.g + s.f) / 2, 2 * s.u,
              2 * s.v, s.q + s.u, s.r + s.v⟩ := by
            simp only [dstep, hgo, hzn, ↓reduceIte]
          rw [hc]
          dsimp only
          have hgf : Int.ModEq (2^64) g1.val ((g.val : Int) + f.val) :=
            zm64 (by push_cast; rw [Zg1, Zx])
          have hg1m := (hgf.of_dvd hdvd).trans (hg.add hf)
          rw [hM] at hg1m
          refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
          · norm_num at hi12v; omega
          · apply zm64; push_cast; rw [Zuv2, Zuv]; ring
          · apply zm64; push_cast; rw [Zqr1, Zy, Zqr, Zuv]; ring
          · rw [hf1v]; exact hf.of_dvd hdvd'
          · rw [hg2i]; exact half_modEq _ _ _ hg1m
      · simp only [hgo, false_and, ↓reduceIte] at hi9v hi10v hi11v hf1v huv1v
        rw [hi9v] at hg1v
        rw [hi10v] at hqr1v
        rw [hi11v] at hi12v
        rw [huv1v] at Zuv2
        have Zg1 := z64 hg1v
        have Zqr1 := z64 hqr1v
        push_cast at Zg1 Zqr1
        have hc : dstep s = ⟨s.z - 1, s.f, s.g / 2, 2 * s.u,
            2 * s.v, s.q, s.r⟩ := by
          simp only [dstep, hgo, ↓reduceIte]
        rw [hc]
        dsimp only
        have hgf : Int.ModEq (2^64) g1.val g.val := zm64 (by push_cast; rw [Zg1]; ring)
        have hg1m := (hgf.of_dvd hdvd).trans hg
        rw [hM] at hg1m
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
        · norm_num at hi12v; omega
        · apply zm64; push_cast; rw [Zuv2, Zuv]; ring
        · apply zm64; push_cast; rw [Zqr1, Zqr]; ring
        · rw [hf1v]; exact hf.of_dvd hdvd'
        · rw [hg2i]; exact half_modEq _ _ _ hg1m
    · rw [WP.spec_ok]
      have hn' : i.val = n.val := by scalar_tac
      rw [hn'] at hz huv hqr
      exact ⟨hz, huv, hqr⟩
  · exact ⟨hi, hz, huv, hqr, hf, hg⟩

/-- `packed`: a run of `n` steps from the identity matrix, as `packed_loop_spec` states it. -/
@[step] theorem packed_spec (zeta : Std.I64) (f g : Std.U64) (n : Std.U32) (z0 F G : Int)
    (K : Nat) (hF : F % 2 = 1) (hz0 : |z0| ≤ 2^41) (hn : n.val ≤ 30) (hK1 : n.val ≤ K)
    (hK2 : K ≤ 64) (hz : zeta.val = z0) (hf : Int.ModEq (2^K) f.val F)
    (hg : Int.ModEq (2^K) g.val G) :
    safegcd.packed zeta f g n ⦃ res =>
      res.1.val = (dstep^[n.val] (s1 z0 F G)).z ∧
      Int.ModEq (2^64) res.2.1.val
        ((dstep^[n.val] (s1 z0 F G)).u + 2^32 * (dstep^[n.val] (s1 z0 F G)).v) ∧
      Int.ModEq (2^64) res.2.2.val
        ((dstep^[n.val] (s1 z0 F G)).q + 2^32 * (dstep^[n.val] (s1 z0 F G)).r) ⦄ := by
  unfold safegcd.packed
  step as ⟨qr, hqr, _⟩
  have hqr' : (qr.val : Int) = 2^32 := by rw [hqr, u64_size_eq]; norm_num [Nat.shiftLeft_eq]
  exact packed_loop_spec z0 F G hF hz0 n hn K hK1 hK2 zeta f g 1#u64 qr 0#u32 (by simp)
    (by simpa [s1] using hz) (by simp [s1, Int.ModEq]) (by simp [s1, Int.ModEq, hqr'])
    (by simpa [s1] using hf) (by simpa [s1] using hg)

/-- A word reduced to its signed residue is congruent to it. -/
theorem bmod64 (x : Int) : Int.ModEq (2^64) (x.bmod (2^64)) x := by
  have := @Int.bmod_emod x (2^64)
  push_cast at this
  exact this

theorem i64_size : I64.size = 2^64 := by simp; scalar_tac

/-- The low half of a packed word `A + 2^32 B`, for `|A| ≤ 2^30`, as the extraction computes it. -/
theorem low_val (w : Std.U64) (A B : Int) (h : Int.ModEq (2^64) w.val (A + 2^32 * B))
    (hA : |A| ≤ 2^30) :
    (IScalar.cast .I64 (UScalar.hcast .I32 (UScalar.cast .U32 w))).val = A := by
  have h32 : Int.ModEq (2^32) w.val A := by
    have := h.of_dvd (show (2:Int)^32 ∣ 2^64 from pow_dvd_pow 2 (by norm_num))
    refine this.trans ?_
    unfold Int.ModEq
    rw [Int.add_mul_emod_self_left]
  have hw := u64_lt w
  have a := abs_le.mp hA
  rw [IScalar.cast_val_eq, UScalar.hcast_val_eq, UScalar.cast_val_eq]
  have e : (((w.val % 2^32 : Nat)) : Int) = A % 2^32 := by push_cast; exact h32
  have e2 : (((w.val % 2^(UScalarTy.U32.numBits) : Nat)) : Int) = A % 2^32 := e
  rw [e2]
  have e3 : (A % 2^32).bmod (2^IScalarTy.I32.numBits) = A := by
    show (A % 2^32).bmod (2^32) = A
    unfold Int.bmod
    simp only []
    split <;> omega
  rw [e3]
  show A.bmod (2^32) = A
  unfold Int.bmod
  simp only []
  split <;> omega

/-- `low_factor`: the low half of a packed word `A + 2^32 B`, for `|A| ≤ 2^30`. -/
@[step] theorem low_factor_spec (w : Std.U64) (A B : Int)
    (h : Int.ModEq (2^64) w.val (A + 2^32 * B)) (hA : |A| ≤ 2^30) :
    safegcd.low_factor w ⦃ r => r.val = A ⦄ := by
  unfold safegcd.low_factor
  simp only [lift, bind_ok, WP.spec_ok]
  exact low_val w A B h hA

/-- `high_factor`: the high half of a packed word `A + 2^32 B`, for `|A|, |B| ≤ 2^30`. -/
@[step] theorem high_factor_spec (w : Std.U64) (A B : Int)
    (h : Int.ModEq (2^64) w.val (A + 2^32 * B)) (hA : |A| ≤ 2^30) (hB : |B| ≤ 2^30) :
    safegcd.high_factor w ⦃ r => r.val = B ⦄ := by
  unfold safegcd.high_factor
  step as ⟨a, ha⟩
  step with low_factor_spec w A B h hA as ⟨lo, hlo⟩
  step as ⟨d, hd⟩
  step as ⟨r, hr, _⟩
  have b := abs_le.mp hB
  have hdv : d.val = 2^32 * B := by
    rw [hd, core.num.I64.wrapping_sub_val_eq, hlo, ha, UScalar.hcast_val_eq]
    simp only [IScalarTy.I64_numBits_eq]
    have hm : Int.ModEq (2^64) ((w.val : Int).bmod (2^64) - A) (2^32 * B) := by
      have := ((bmod64 (w.val : Int)).trans h).sub_right A
      simpa using this
    rw [← Int.emod_bmod, show ((w.val : Int).bmod (2^64) - A) % ((2^64 : Nat) : Int) =
      (2^32 * B) % ((2^64 : Nat) : Int) by push_cast; exact hm, Int.emod_bmod]
    unfold Int.bmod
    simp only []
    split <;> omega
  rw [hr, hdv]
  show (2^32 * B) >>> (32 : Nat) = B
  rw [Int.shiftRight_eq_div_pow]
  omega

/-- A row of a run within `2^30`: each entry is. -/
theorem row30 (a b : Int) (h : |a| + |b| ≤ 2^30) : |a| ≤ 2^30 ∧ |b| ≤ 2^30 :=
  ⟨by linarith [abs_nonneg b], by linarith [abs_nonneg a]⟩

/-- The matrix of a state times a matrix `[a b; c d]` on the right, its `zeta`, `f`, `g` kept. -/
def DS.mulR (s : DS) (a b c d : Int) : DS :=
  { s with u := s.u * a + s.v * c, v := s.u * b + s.v * d, q := s.q * a + s.r * c,
           r := s.q * b + s.r * d }

/-- A step's choices read only `zeta`, `f` and `g`, and act on the matrix's rows linearly. -/
theorem dstep_mulR (s : DS) (a b c d : Int) :
    dstep (s.mulR a b c d) = (dstep s).mulR a b c d := by
  unfold dstep DS.mulR
  dsimp only
  split_ifs <;> congr 1 <;> ring

theorem iter_mulR (n : Nat) (s : DS) (a b c d : Int) :
    dstep^[n] (s.mulR a b c d) = (dstep^[n] s).mulR a b c d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, dstep_mulR]

/-- A batch's 59 steps as two runs from the identity, of 30 and 29 steps: the matrix of the
batch is `8` times the second run's times the first's. -/
theorem split59 (z F G : Int) :
    dstep^[59] (s0 z F G) =
      ((dstep^[29] (s1 (dstep^[30] (s1 z F G)).z (dstep^[30] (s1 z F G)).f
        (dstep^[30] (s1 z F G)).g)).mulR (dstep^[30] (s1 z F G)).u (dstep^[30] (s1 z F G)).v
        (dstep^[30] (s1 z F G)).q (dstep^[30] (s1 z F G)).r).mulR 8 0 0 8 := by
  have h0 : s0 z F G = (s1 z F G).mulR 8 0 0 8 := by simp [s0, s1, DS.mulR]
  have hT : ∀ T : DS, T = (s1 T.z T.f T.g).mulR T.u T.v T.q T.r := by
    intro T; cases T; simp [s1, DS.mulR]
  rw [show (59 : Nat) = 29 + 30 from rfl, Function.iterate_add_apply, h0, iter_mulR]
  conv_lhs => rw [hT (dstep^[30] (s1 z F G))]
  rw [iter_mulR, iter_mulR]

/-- The run's word `u f0 + v g0` shifted right by 30: congruent to the run's `f` modulo `2^32`. -/
theorem shifted_run (w : Int) (X : Int) (h : Int.ModEq (2^62) w (2^30 * X)) :
    Int.ModEq (2^32) (w / 2^30) X := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp h
  rw [Int.modEq_iff_dvd]
  refine ⟨t, ?_⟩
  have hw : w = 2^30 * (X - 2^32 * t) := by linarith
  rw [hw, Int.mul_ediv_cancel_left _ (by norm_num)]
  ring

/-- Two run entries within `2^30` multiply within `2^60`. -/
theorem prod30 (x y : Int) (hx : |x| ≤ 2^30) (hy : |y| ≤ 2^30) :
    -2^60 ≤ x * y ∧ x * y ≤ 2^60 := by
  have h : |x * y| ≤ 2^60 := by
    rw [abs_mul]
    calc |x| * |y| ≤ 2^30 * 2^30 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
      _ = 2^60 := by norm_num
  exact abs_le.mp h

/-- The first run's `u f0 + v g0` in wrapping signed words, shifted right by 30: congruent to the
run's `f` modulo `2^32`. -/
theorem run_word (u v f0 g0 F G X : Int) (hf : Int.ModEq (2^62) f0 F)
    (hg : Int.ModEq (2^62) g0 G) (hX : u * F + v * G = 2^30 * X) :
    Int.ModEq (2^32) (((u * f0.bmod (2^64)).bmod (2^64) +
      (v * g0.bmod (2^64)).bmod (2^64)).bmod (2^64) / 2^30) X := by
  apply shifted_run
  have h64 : Int.ModEq (2^64) (((u * f0.bmod (2^64)).bmod (2^64) +
      (v * g0.bmod (2^64)).bmod (2^64)).bmod (2^64)) (u * f0 + v * g0) :=
    (bmod64 _).trans (((bmod64 _).trans ((bmod64 f0).mul_left u)).add
      ((bmod64 _).trans ((bmod64 g0).mul_left v)))
  have h62 := h64.of_dvd (show (2:Int)^62 ∣ 2^64 from pow_dvd_pow 2 (by norm_num))
  rw [← hX]
  exact h62.trans ((hf.mul_left u).add (hg.mul_left v))

/-- A batch entry, `8` times a sum of products, within `2^62`: the wrapping shift keeps it. -/
theorem shl3_val (x : Int) (hx : |x * 8| ≤ 2^62) : Int.bmod (x * 2^3) (2^64) = x * 8 := by
  have := abs_le.mp hx
  rw [show x * 2^3 = x * 8 by norm_num]
  unfold Int.bmod
  simp only []
  split <;> omega

/-- `divsteps`: 59 division steps from the low words of `f` and `g`, as on the integers. -/
@[step] theorem divsteps_spec (zeta : Std.I64) (f0 g0 : Std.U64) (z0 F G : Int)
    (hF : F % 2 = 1) (hz0 : |z0| ≤ 2^40) (hz : zeta.val = z0)
    (hf : Int.ModEq (2^62) f0.val F) (hg : Int.ModEq (2^62) g0.val G) :
    safegcd.divsteps zeta f0 g0 ⦃ res =>
      res.1.val = (dstep^[59] (s0 z0 F G)).z ∧ res.2.u.val = (dstep^[59] (s0 z0 F G)).u ∧
      res.2.v.val = (dstep^[59] (s0 z0 F G)).v ∧ res.2.q.val = (dstep^[59] (s0 z0 F G)).q ∧
      res.2.r.val = (dstep^[59] (s0 z0 F G)).r ⦄ := by
  unfold safegcd.divsteps
  rw [run_eq, steps_eq, scale_eq]
  generalize hT : dstep^[30] (s1 z0 F G) = T
  have hTb := iter_bound 30 (s1 z0 F G) 1 (by simp [s1]) (by simp [s1])
  rw [hT] at hTb
  norm_num at hTb
  have hTr := iter_rows 30 (s1 z0 F G) F G 0 hF (by simp [s1]) (by simp [s1])
  rw [hT] at hTr
  norm_num at hTr
  have hTz := iter_z 30 (s1 z0 F G)
  rw [hT] at hTz
  have hTz' : |T.z| ≤ 2^41 := by
    have : (s1 z0 F G).z = z0 := rfl
    rw [this] at hTz; push_cast at hTz; linarith
  obtain ⟨bu, bv⟩ := row30 _ _ hTb.1
  obtain ⟨bq, br⟩ := row30 _ _ hTb.2
  step with packed_spec zeta f0 g0 30#u32 z0 F G 62 hF (by linarith) (by simp) (by simp)
    (by norm_num) hz hf hg as ⟨zeta1, uv, qr, hz1, huv, hqr⟩
  rw [hT] at hz1 huv hqr
  step with low_factor_spec uv T.u T.v huv bu as ⟨u, hu⟩
  step with high_factor_spec uv T.u T.v huv bu bv as ⟨v, hv⟩
  step with low_factor_spec qr T.q T.r hqr bq as ⟨q, hq⟩
  step with high_factor_spec qr T.q T.r hqr bq br as ⟨r, hr⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨f1, hf1, _⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨g1, hg1, _⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  have hi12v : i12.val = 29 := by scalar_tac
  have hf1v : Int.ModEq (2^32) f1.val T.f := by
    rw [hf1, Int.shiftRight_eq_div_pow, hi4, hi1, hi3, hi, hi2, core.num.I64.wrapping_add_val_eq,
      core.num.I64.wrapping_mul_val_eq, core.num.I64.wrapping_mul_val_eq, hu, hv,
      UScalar.hcast_val_eq, UScalar.hcast_val_eq]
    simp only [IScalarTy.I64_numBits_eq, Nat.cast_pow, Nat.cast_ofNat]
    exact run_word _ _ _ _ F G _ hf hg hTr.1
  have hg1v : Int.ModEq (2^32) g1.val T.g := by
    rw [hg1, Int.shiftRight_eq_div_pow, hi9, hi6, hi8, hi5, hi7, core.num.I64.wrapping_add_val_eq,
      core.num.I64.wrapping_mul_val_eq, core.num.I64.wrapping_mul_val_eq, hq, hr,
      UScalar.hcast_val_eq, UScalar.hcast_val_eq]
    simp only [IScalarTy.I64_numBits_eq, Nat.cast_pow, Nat.cast_ofNat]
    exact run_word _ _ _ _ F G _ hf hg hTr.2.1
  have hf10 : Int.ModEq (2^32) i10.val T.f := by
    rw [hi10, hcast_u64_int]
    exact ((Int.emod_emod_of_dvd _ (show (2:Int)^32 ∣ 2^64 from pow_dvd_pow 2 (by norm_num)))).trans
      hf1v
  have hg11 : Int.ModEq (2^32) i11.val T.g := by
    rw [hi11, hcast_u64_int]
    exact ((Int.emod_emod_of_dvd _ (show (2:Int)^32 ∣ 2^64 from pow_dvd_pow 2 (by norm_num)))).trans
      hg1v
  step with packed_spec zeta1 i10 i11 i12 T.z T.f T.g 32 hTr.2.2 hTz' (by omega) (by omega)
    (by norm_num) hz1 hf10 hg11 as ⟨zeta2, ab, ce, hz2, hab, hce⟩
  rw [hi12v] at hz2 hab hce
  generalize hU : dstep^[29] (s1 T.z T.f T.g) = U at hz2 hab hce
  have hUb := iter_bound 29 (s1 T.z T.f T.g) 1 (by simp [s1]) (by simp [s1])
  rw [hU] at hUb
  norm_num at hUb
  obtain ⟨ba, bb⟩ := row30 U.u U.v (by linarith [hUb.1])
  obtain ⟨bc, be⟩ := row30 U.q U.r (by linarith [hUb.2])
  step with low_factor_spec ab U.u U.v hab ba as ⟨a, ha⟩
  step with high_factor_spec ab U.u U.v hab ba bb as ⟨b, hb⟩
  step with low_factor_spec ce U.q U.r hce bc as ⟨c, hc⟩
  step with high_factor_spec ce U.q U.r hce bc be as ⟨e, he⟩
  have p1 := prod30 _ _ ba bu
  have p2 := prod30 _ _ bb bq
  have p3 := prod30 _ _ ba bv
  have p4 := prod30 _ _ bb br
  have p5 := prod30 _ _ bc bu
  have p6 := prod30 _ _ be bq
  have p7 := prod30 _ _ bc bv
  have p8 := prod30 _ _ be br
  rw [← ha, ← hu] at p1
  rw [← hb, ← hq] at p2
  rw [← ha, ← hv] at p3
  rw [← hb, ← hr] at p4
  rw [← hc, ← hu] at p5
  rw [← he, ← hq] at p6
  rw [← hc, ← hv] at p7
  rw [← he, ← hr] at p8
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  step as ⟨i17, hi17, _⟩
  step as ⟨i18, hi18⟩
  step as ⟨i19, hi19⟩
  step as ⟨i20, hi20⟩
  step as ⟨i21, hi21, _⟩
  step as ⟨i22, hi22⟩
  step as ⟨i23, hi23⟩
  step as ⟨i24, hi24⟩
  step as ⟨i25, hi25, _⟩
  step as ⟨i26, hi26⟩
  step as ⟨i27, hi27⟩
  step as ⟨i28, hi28⟩
  step as ⟨i29, hi29, _⟩
  have hi16v : i16.val = 3 := by scalar_tac
  have hS := split59 z0 F G
  rw [hT, hU] at hS
  have hb59 := iter_bound59 z0 F G
  rw [hS] at hb59 ⊢
  simp only [DS.mulR, mul_zero, add_zero, zero_add] at hb59 ⊢
  have e1 := abs_nonneg ((U.u * T.v + U.v * T.r) * 8)
  have e2 := abs_nonneg ((U.u * T.u + U.v * T.q) * 8)
  have e3 := abs_nonneg ((U.q * T.v + U.r * T.r) * 8)
  have e4 := abs_nonneg ((U.q * T.u + U.r * T.q) * 8)
  refine ⟨hz2, ?_, ?_, ?_, ?_⟩
  · rw [hi17, hi15, hi13, hi14, ha, hu, hb, hq, hi16v, Int.shiftLeft_eq, i64_size]
    refine shl3_val _ ?_
    linarith [hb59.1]
  · rw [hi21, hi20, hi18, hi19, ha, hv, hb, hr, hi16v, Int.shiftLeft_eq, i64_size]
    refine shl3_val _ ?_
    linarith [hb59.1]
  · rw [hi25, hi24, hi22, hi23, hc, hu, he, hq, hi16v, Int.shiftLeft_eq, i64_size]
    refine shl3_val _ ?_
    linarith [hb59.2]
  · rw [hi29, hi28, hi26, hi27, hc, hv, he, hr, hi16v, Int.shiftLeft_eq, i64_size]
    refine shl3_val _ ?_
    linarith [hb59.2]


/-! ## The division steps over a whole inversion -/

/-- The part of a state the steps' choices depend on: `zeta`, `f` and `g`. -/
def DS.fz (s : DS) : Int × Int × Int := (s.z, s.f, s.g)

theorem dstep_fz (s t : DS) (h : s.fz = t.fz) : (dstep s).fz = (dstep t).fz := by
  simp only [DS.fz, Prod.mk.injEq] at h
  obtain ⟨hz, hf, hg⟩ := h
  unfold dstep
  rw [hz, hf, hg]
  split_ifs <;> rfl

theorem iter_fz (n : Nat) (s t : DS) (h : s.fz = t.fz) : (dstep^[n] s).fz = (dstep^[n] t).fz := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact dstep_fz _ _ ih

theorem dstep_odd (s : DS) (hf : s.f % 2 = 1) : (dstep s).f % 2 = 1 := by
  unfold dstep
  split_ifs with h1 <;> assumption

theorem dstep_le (s : DS) (P : Int) (hf : s.f % 2 = 1) (h1 : |s.f| ≤ P) (h2 : |s.g| ≤ P) :
    |(dstep s).f| ≤ P ∧ |(dstep s).g| ≤ P := by
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  unfold dstep
  split_ifs <;> dsimp only
  · exact ⟨h2, abs_le.mpr ⟨by omega, by omega⟩⟩
  · exact ⟨h1, abs_le.mpr ⟨by omega, by omega⟩⟩
  · exact ⟨h1, abs_le.mpr ⟨by omega, by omega⟩⟩

theorem dstep_g0 (s : DS) (hg : s.g = 0) (hv : s.v = 0) :
    (dstep s).g = 0 ∧ (dstep s).v = 0 ∧ (dstep s).f = s.f := by
  unfold dstep
  rw [hg]
  simp [hv]

theorem iter_le (n : Nat) (s : DS) (P : Int) (hf : s.f % 2 = 1) (h1 : |s.f| ≤ P)
    (h2 : |s.g| ≤ P) :
    (dstep^[n] s).f % 2 = 1 ∧ |(dstep^[n] s).f| ≤ P ∧ |(dstep^[n] s).g| ≤ P := by
  induction n with
  | zero => exact ⟨hf, h1, h2⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨dstep_odd _ ih.1, dstep_le _ P ih.1 ih.2.1 ih.2.2⟩

theorem iter_g0 (n : Nat) (s : DS) (hg : s.g = 0) (hv : s.v = 0) :
    (dstep^[n] s).g = 0 ∧ (dstep^[n] s).v = 0 ∧ (dstep^[n] s).f = s.f := by
  induction n with
  | zero => exact ⟨hg, hv, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := dstep_g0 _ ih.1 ih.2.1
    exact ⟨this.1, this.2.1, this.2.2.trans ih.2.2⟩

/-- The steps of an inversion of `X` modulo `P`, from `zeta = -1`, `f = P`, `g = X`. -/
def traj (P X : Int) (n : Nat) : DS := dstep^[n] ⟨-1, P, X, 1, 0, 0, 1⟩

/-- The largest `f` that 590 steps cover, line 590 of safegcd-bounds' `half_delta_output.txt`
and the bound of its Coq theorem `hddivsteps590_gcd`: about `2^256.01`. -/
def safegcdLimit : Int :=
  116598219975581070071883298065196158969310383137833836574946009125721210552002

/-- After 590 steps, `f` is a gcd of `P` and `X`, for odd `P` up to `safegcdLimit` and
`0 ≤ X ≤ P`: the statement of the Coq theorem `hddivsteps590_gcd`, whose state tracks twice
`delta` where this one tracks `zeta = -(delta + 1/2)`. -/
def SafegcdBound : Prop :=
  ∀ P X : Int, P % 2 = 1 → P ≤ safegcdLimit → 0 ≤ X → X ≤ P →
    (traj P X 590).f ∣ P ∧ (traj P X 590).f ∣ X ∧
      ∀ c : Int, c ∣ P → c ∣ X → c ∣ (traj P X 590).f


/-! ## The batches of `invert` -/

/-- Limbs `0` to `3` in `[0, 2^62)`. -/
def Low4 (a : Array Std.I64 5#usize) : Prop :=
  ∀ k < 4, 0 ≤ (a.val.getD k 0#i64).val ∧ (a.val.getD k 0#i64).val < 2^62

theorem limbs_b62 (a : Array Std.I64 5#usize) (hl : Low4 a) (hb : |sval a| ≤ 2^257) :
    ∀ k < 5, B62 (a.val.getD k 0#i64).val := by
  have ht := sval_top a hl
  have := abs_le.mp hb
  intro k hk
  by_cases h4 : k = 4
  · subst h4; constructor <;> omega
  · have := hl k (by omega); constructor <;> omega

theorem fz_eq {s t : DS} (h : s.fz = t.fz) : s.z = t.z ∧ s.f = t.f ∧ s.g = t.g := by
  simp only [DS.fz, Prod.mk.injEq] at h; exact h

/-- One batch of 59 steps, from step `59 b`, lands on step `59 (b + 1)`. -/
theorem batch_fz (P X : Int) (b : Nat) :
    (dstep^[59] (s0 (traj P X (59 * b)).z (traj P X (59 * b)).f (traj P X (59 * b)).g)).fz =
      (traj P X (59 * (b + 1))).fz := by
  rw [iter_fz 59 (s0 (traj P X (59 * b)).z (traj P X (59 * b)).f (traj P X (59 * b)).g)
    (traj P X (59 * b)) rfl]
  unfold traj
  rw [← Function.iterate_add_apply]
  congr 2; ring

theorem batches_eq : safegcd.BATCHES = 10#usize := by unfold safegcd.BATCHES; rfl

theorem two_pow_ne (P : Nat) (hP : P.Prime) (hP3 : 3 ≤ P) : (2 : ZMod P)^62 ≠ 0 := by
  have : Fact P.Prime := ⟨hP⟩
  apply pow_ne_zero
  intro h
  have : ((2 : Nat) : ZMod P) = 0 := by exact_mod_cast h
  have := (ZMod.natCast_eq_zero_iff 2 P).mp this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- What holds of `invert`'s loop state after `b` batches. -/
def BInv (P : Nat) (X : Int) (b : Nat) (d e f g : Array Std.I64 5#usize) (zeta : Std.I64) :
    Prop :=
  zeta.val = (traj P X (59 * b)).z ∧ sval f = (traj P X (59 * b)).f ∧
    sval g = (traj P X (59 * b)).g ∧ Low4 f ∧ Low4 g ∧ Low4 d ∧ Low4 e ∧
    (-(2 * (P : Int)) < sval d ∧ sval d < P) ∧ (-(2 * (P : Int)) < sval e ∧ sval e < P) ∧
    ((sval d : ZMod P) * X = (traj P X (59 * b)).f) ∧
    ((sval e : ZMod P) * X = (traj P X (59 * b)).g) ∧ (X = 0 → sval d = 0)

theorem traj_facts (P : Nat) (X : Int) (hP : P.Prime) (hP3 : 3 ≤ P) (hX0 : 0 ≤ X) (hXP : X < P)
    (n : Nat) :
    (traj P X n).f % 2 = 1 ∧ |(traj P X n).f| ≤ P ∧ |(traj P X n).g| ≤ P ∧
      |(traj P X n).z| ≤ 1 + 2 * n ∧ (X = 0 → (traj P X n).g = 0) := by
  have hodd : (P : Int) % 2 = 1 := by
    have := Nat.odd_iff.mp (hP.odd_of_ne_two (by omega))
    omega
  have h := iter_le n ⟨-1, P, X, 1, 0, 0, 1⟩ P hodd (by simp)
    (abs_le.mpr ⟨by omega, by omega⟩ : |X| ≤ (P : Int))
  have hz := iter_z n ⟨-1, P, X, 1, 0, 0, 1⟩
  simp only [abs_neg, abs_one] at hz
  refine ⟨h.1, h.2.1, h.2.2, hz, fun hX => ?_⟩
  exact (iter_g0 n ⟨-1, P, X, 1, 0, 0, 1⟩ hX rfl).1


theorem canon_limbs (a : Array Std.I64 5#usize) (h : Canonical62 a) :
    ∀ k < 5, 0 ≤ (a.val.getD k 0#i64).val ∧ (a.val.getD k 0#i64).val < 2^62 := by
  intro k hk
  by_cases h4 : k = 4
  · subst h4; have := h.2; constructor <;> omega
  · exact h.1 k (by omega)

theorem low_word (a : Array Std.I64 5#usize) (hl : Low4 a) :
    Int.ModEq (2^62) (IScalar.hcast .U64 (a.val.getD 0 0#i64)).val (sval a) := by
  rw [hcast_u64_int]
  have := hl 0 (by norm_num)
  rw [Int.emod_eq_of_lt this.1 (by omega)]
  exact (sval_modEq a).symm

theorem scaled_bound (y P : Int) (h1 : -P ≤ y) (h2 : y ≤ P) (hP : P < 2^256) :
    -(2^62 * 2^257) ≤ 2^62 * y ∧ 2^62 * y ≤ 2^62 * 2^257 := by
  constructor <;> omega

theorem invert_batches_spec (sg : safegcd.Modulus256) (P : Nat) (hsg : SafegcdFor sg P)
    (hP : P.Prime) (hP3 : 3 ≤ P) (hP256 : P < 2^256) (X : Int) (hX0 : 0 ≤ X) (hXP : X < P)
    (d e f g : Array Std.I64 5#usize) (zeta : Std.I64) (batch : Std.Usize)
    (hb : batch.val ≤ 10) (hinv : BInv P X batch.val d e f g zeta) :
    safegcd.invert_loop sg.limbs sg.inv62 d e f g zeta batch ⦃ res =>
      sval res.2 = (traj P X 590).f ∧ Low4 res.2 ∧ Low4 res.1 ∧
      (-(2 * (P : Int)) < sval res.1 ∧ sval res.1 < P) ∧
      ((sval res.1 : ZMod P) * X = (traj P X 590).f) ∧ (X = 0 → sval res.1 = 0) ⦄ := by
  unfold safegcd.invert_loop
  apply loop.spec_decr_nat
    (fun (y : Array Std.I64 5#usize × Array Std.I64 5#usize × Array Std.I64 5#usize ×
      Array Std.I64 5#usize × Std.I64 × Std.Usize) => 10 - y.2.2.2.2.2.val)
    (fun y => y.2.2.2.2.2.val ≤ 10 ∧
      BInv P X y.2.2.2.2.2.val y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2.1)
  · rintro ⟨d, e, f, g, zeta, b⟩ ⟨hb, hz, hf, hg, hlf, hlg, hld, hle, hdr, her, hdx, hex, hx0⟩
    simp only at hb hz hf hg hlf hlg hld hle hdr her hdx hex hx0 ⊢
    unfold safegcd.invert_loop.body
    rw [batches_eq]
    split
    · have hb10 : b.val < 10 := by scalar_tac
      obtain ⟨tfo, tfb, tgb, tzb, tg0⟩ := traj_facts P X hP hP3 hX0 hXP (59 * b.val)
      obtain ⟨_, tfb', tgb', _, _⟩ := traj_facts P X hP hP3 hX0 hXP (59 * (b.val + 1))
      have hPi : (P : Int) < 2^256 := by exact_mod_cast hP256
      have a1 := abs_le.mp tfb
      have a2 := abs_le.mp tgb
      have a1' := abs_le.mp tfb'
      have a2' := abs_le.mp tgb'
      have hfl := limbs_b62 f hlf (by rw [hf]; exact abs_le.mpr ⟨by omega, by omega⟩)
      have hgl := limbs_b62 g hlg (by rw [hg]; exact abs_le.mpr ⟨by omega, by omega⟩)
      have hdl := limbs_b62 d hld (abs_le.mpr ⟨by omega, by omega⟩)
      have hel := limbs_b62 e hle (abs_le.mpr ⟨by omega, by omega⟩)
      step as ⟨i1, hi1⟩
      rw [getElem_getD_i64] at hi1
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      rw [getElem_getD_i64] at hi3
      step as ⟨i4, hi4⟩
      have hi2v : Int.ModEq (2^62) i2.val (traj P X (59 * b.val)).f := by
        rw [hi2, hi1, ← hf]; exact low_word f hlf
      have hi4v : Int.ModEq (2^62) i4.val (traj P X (59 * b.val)).g := by
        rw [hi4, hi3, ← hg]; exact low_word g hlg
      have hzb : |(traj P X (59 * b.val)).z| ≤ 2^40 := by
        have : ((59 * b.val : Nat) : Int) ≤ 590 := by push_cast; omega
        linarith
      step with divsteps_spec zeta i2 i4 _ _ _ tfo hzb hz hi2v hi4v
        as ⟨next, t, hnext, htu, htv, htq, htr⟩
      obtain ⟨hSz, hSf, hSg⟩ := fz_eq (batch_fz P X b.val)
      have hrows := iter_rows 59 (s0 (traj P X (59 * b.val)).z (traj P X (59 * b.val)).f
        (traj P X (59 * b.val)).g) (traj P X (59 * b.val)).f (traj P X (59 * b.val)).g 3 tfo
        (by simp only [s0]; ring) (by simp only [s0]; ring)
      rw [show (3 + 59 : Nat) = 62 from rfl] at hrows
      have hbnd := iter_bound59 (traj P X (59 * b.val)).z (traj P X (59 * b.val)).f
        (traj P X (59 * b.val)).g
      have hu : B62 t.u.val := by
        rw [htu]; have := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hbnd.1)
        exact this
      have hv : B62 t.v.val := by
        rw [htv]; have := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hbnd.1)
        exact this
      have hq : B62 t.q.val := by
        rw [htq]; have := abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hbnd.2)
        exact this
      have hr : B62 t.r.val := by
        rw [htr]; have := abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hbnd.2)
        exact this
      have huv : |t.u.val| + |t.v.val| ≤ 2^62 := by rw [htu, htv]; exact hbnd.1
      have hqr : |t.q.val| + |t.r.val| ≤ 2^62 := by rw [htq, htr]; exact hbnd.2
      step with update_de_spec d e t sg P hsg (by omega) hP256 (canon_limbs _ hsg.2.2) hu hv hq hr
        huv hqr hld hle (hdl 4 (by norm_num)) (hel 4 (by norm_num)) hdr her
        as ⟨d1, e1, k, hk, k', hk', hd1r1, hd1r2, he1r1, he1r2, hld1, hle1, hd1z⟩
      have hm1 := ((sval_modEq f).mul_left t.u.val).add ((sval_modEq g).mul_left t.v.val)
      have hm2 := ((sval_modEq f).mul_left t.q.val).add ((sval_modEq g).mul_left t.r.val)
      rw [hf, hg, htu, htv, hrows.1] at hm1
      rw [hf, hg, htq, htr, hrows.2.1] at hm2
      rw [← htu, ← htv] at hm1
      rw [← htq, ← htr] at hm2
      have hexf : (t.u.val * (f.val.getD 0 0#i64).val + t.v.val * (g.val.getD 0 0#i64).val)
          % 2^62 = 0 := by
        have := hm1.symm; unfold Int.ModEq at this; rw [this]; exact Int.mul_emod_right _ _
      have hexg : (t.q.val * (f.val.getD 0 0#i64).val + t.r.val * (g.val.getD 0 0#i64).val)
          % 2^62 = 0 := by
        have := hm2.symm; unfold Int.ModEq at this; rw [this]; exact Int.mul_emod_right _ _
      have hF : t.u.val * sval f + t.v.val * sval g = 2^62 * (traj P X (59 * (b.val + 1))).f := by
        rw [hf, hg, htu, htv, hrows.1, hSf]
      have hG : t.q.val * sval f + t.r.val * sval g = 2^62 * (traj P X (59 * (b.val + 1))).g := by
        rw [hf, hg, htq, htr, hrows.2.1, hSg]
      step with update_fg_spec f g t hu hv hq hr hfl hgl hexf hexg
        (by rw [hF]; exact scaled_bound _ _ a1'.1 a1'.2 hPi)
        (by rw [hG]; exact scaled_bound _ _ a2'.1 a2'.2 hPi)
        as ⟨f2, g1, hf2, hg1, hlf2, hlg1⟩
      step as ⟨b1, hb1⟩
      have hb1v : b1.val = b.val + 1 := by scalar_tac
      rw [hb1v]
      have h2 := two_pow_ne P hP hP3
      have : Fact P.Prime := ⟨hP⟩
      have Zk := congrArg (Int.cast : Int → ZMod P) hk
      have Zk' := congrArg (Int.cast : Int → ZMod P) hk'
      have Zr1 := congrArg (Int.cast : Int → ZMod P) hrows.1
      have Zr2 := congrArg (Int.cast : Int → ZMod P) hrows.2.1
      push_cast at Zk Zk' Zr1 Zr2
      rw [ZMod.natCast_self, zero_mul, add_zero] at Zk Zk'
      rw [← htu, ← htv, hSf] at Zr1
      rw [← htq, ← htr, hSg] at Zr2
      refine ⟨by omega, ?_, by omega⟩
      unfold BInv
      refine ⟨by rw [hnext, hSz], by linarith, by linarith, hlf2, hlg1, hld1, hle1,
        ⟨hd1r1, hd1r2⟩, ⟨he1r1, he1r2⟩, ?_, ?_, fun hX => ?_⟩
      · apply mul_left_cancel₀ h2
        linear_combination (X : ZMod P) * Zk + (t.u.val : ZMod P) * hdx +
          (t.v.val : ZMod P) * hex + Zr1
      · apply mul_left_cancel₀ h2
        linear_combination (X : ZMod P) * Zk' + (t.q.val : ZMod P) * hdx +
          (t.r.val : ZMod P) * hex + Zr2
      · have hv0 := (iter_g0 59 (s0 (traj P X (59 * b.val)).z (traj P X (59 * b.val)).f
          (traj P X (59 * b.val)).g) (tg0 hX) rfl).2.1
        exact hd1z (by rw [htv]; exact hv0) (hx0 hX)
    · rw [WP.spec_ok]
      have h10 : b.val = 10 := by scalar_tac
      rw [h10] at hf hdx
      exact ⟨hf, hlf, hld, hdr, hdx, hx0⟩
  · exact ⟨hb, hinv⟩


theorem getD_rep_i64 (k : Nat) : (Array.repeat 5#usize 0#i64).val.getD k 0#i64 = 0#i64 := by
  rw [List.getD_eq_getElem?_getD, Array.repeat_val, List.getElem?_replicate]
  split <;> rfl

/-- The final `f` is `±1` when `X` is not zero: it divides both `P` and `X`. -/
theorem final_f (P : Nat) (X : Int) (hP : P.Prime) (hP3 : 3 ≤ P) (hX0 : 0 < X) (hXP : X < P)
    (h : (traj P X 590).f ∣ P ∧ (traj P X 590).f ∣ X) :
    (traj P X 590).f = 1 ∨ (traj P X 590).f = -1 := by
  have h1 : (traj P X 590).f.natAbs ∣ P := by
    have := Int.natAbs_dvd_natAbs.mpr h.1; simpa using this
  have h2 : (traj P X 590).f.natAbs ∣ X.natAbs := Int.natAbs_dvd_natAbs.mpr h.2
  rcases hP.eq_one_or_self_of_dvd _ h1 with e | e
  · omega
  · rw [e] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega

/-- What `safegcd::invert` computes: `x^(P-2) mod P`, the inverse, for an odd prime `P` below
`2^256` whose constants `sg` are. -/
def SafegcdInverts : Prop :=
  ∀ (x : Array Std.U64 4#usize) (sg : safegcd.Modulus256) (P : Nat), SafegcdFor sg P →
    P.Prime → 3 ≤ P → P < 2^256 → val x < P →
    safegcd.invert x sg ⦃ r => val r = val x ^ (P - 2) % P ⦄

/-- `safegcd::invert` computes `x^(P-2) mod P`, given the 590-step bound. -/
theorem safegcd_inverts (hbound : SafegcdBound) : SafegcdInverts := by
  intro x sg P hsg hP hP3 hP256 hx
  have : Fact P.Prime := ⟨hP⟩
  have hPo : (P : Int) % 2 = 1 := by
    have := Nat.odd_iff.mp (hP.odd_of_ne_two (by omega)); omega
  have hPi : (P : Int) < 2^256 := by exact_mod_cast hP256
  have hXv : ((val x : Nat) : Int) < P := by exact_mod_cast hx
  unfold safegcd.invert
  step as ⟨a, ha⟩
  step as ⟨g, hg, hgc⟩
  have hlen : ((Array.repeat 5#usize 0#i64).val).length = 5 := by simp
  have hag : ∀ k, a.val.getD k 0#i64 = if k = 0 then 1#i64 else 0#i64 := by
    intro k
    rw [ha, Array.set_val_eq, getD_set_i64 _ _ _ _ (by rw [hlen]; norm_num), getD_rep_i64]
    rfl
  have hsa : sval a = 1 := by
    unfold sval; rw [hag, hag, hag, hag, hag]; rfl
  have hs0 : sval (Array.repeat 5#usize 0#i64) = 0 := by
    unfold sval; rw [getD_rep_i64, getD_rep_i64, getD_rep_i64, getD_rep_i64, getD_rep_i64]; rfl
  have hinit : BInv P (val x) 0 (Array.repeat 5#usize 0#i64) a sg.limbs g (-1)#i64 := by
    unfold BInv
    simp only [Nat.mul_zero, traj, Function.iterate_zero, id]
    refine ⟨rfl, hsg.1, hg, hsg.2.2.1, hgc.1, fun k _ => ?_, fun k _ => ?_, ?_, ?_, ?_, ?_,
      fun _ => hs0⟩
    · rw [getD_rep_i64]; exact ⟨le_refl _, by norm_num⟩
    · rw [hag]; split <;> exact ⟨by decide, by decide⟩
    · rw [hs0]; constructor <;> omega
    · rw [hsa]; constructor <;> omega
    · rw [hs0]; simp
    · rw [hsa]; simp
  step with invert_batches_spec sg P hsg hP hP3 hP256 (val x) (by positivity) hXv
    (Array.repeat 5#usize 0#i64) a sg.limbs g (-1)#i64 0#usize (by simp) hinit
    as ⟨d1, f, hF, hlf, hld, hdr1, hdr2, hdx, hx0⟩
  rw [limbs_eq]
  step as ⟨i, hi⟩
  have hi4 : i.val = 4 := by scalar_tac
  step as ⟨i1, hi1⟩
  rw [getElem_getD_i64, hi4] at hi1
  have hdt := sval_top d1 hld
  have hd4 : -2^62 < (d1.val.getD 4 0#i64).val ∧ (d1.val.getD 4 0#i64).val < 2^62 := by
    constructor <;> omega
  step with normalize_spec d1 i1 sg P hsg.1 (by omega) hP256 (canon_limbs _ hsg.2.2) hld hd4
    ⟨hdr1, hdr2⟩ as ⟨r, hrc, hrv⟩
  step with from_signed62_spec r hrc as ⟨out, hout⟩
  have hT := hbound P (val x) hPo (by unfold safegcdLimit; omega) (by positivity) hXv.le
  have hRlt : sval r < P := by
    rw [hrv]; exact Int.emod_lt_of_pos _ (by omega)
  have hR0 : 0 ≤ sval r := by
    rw [hrv]; exact Int.emod_nonneg _ (by omega)
  have hout_lt : val out < P := by omega
  by_cases hX : val x = 0
  · have hd0 := hx0 (by rw [hX]; rfl)
    rw [hd0] at hrv
    have : val out = 0 := by
      have : (val out : Int) = 0 := by rw [hout, hrv]; split <;> simp
      omega
    rw [this, hX, zero_pow (by omega), Nat.zero_mod]
  · have hXpos : (0 : Int) < (val x : Nat) := by omega
    have hf1 := final_f P (val x) hP hP3 hXpos hXv ⟨hT.1, hT.2.1⟩
    have hft := sval_top f hlf
    rw [hF] at hft
    have hsign : 0 ≤ i1.val ↔ (traj P (val x) 590).f = 1 := by
      rw [hi1]; constructor <;> intro h <;> omega
    have hXz : ((val x : Nat) : ZMod P) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff _ _).mp h
      have := Nat.le_of_dvd (by omega) this
      omega
    have hRX : ((sval r : Int) : ZMod P) * ((val x : Nat) : ZMod P) = 1 := by
      rw [hrv, ZMod.intCast_mod]
      push_cast at hdx ⊢
      by_cases hs : 0 ≤ i1.val
      · rw [hsign.mp hs] at hdx
        simp only [hs, ite_true]
        push_cast at hdx
        exact hdx
      · have hfm : (traj P (val x) 590).f = -1 := by
          rcases hf1 with h | h
          · exact absurd (hsign.mpr h) hs
          · exact h
        rw [hfm] at hdx
        simp only [hs, ite_false]
        push_cast at hdx ⊢
        linear_combination -hdx
    have hferm := ZMod.pow_card_sub_one_eq_one hXz
    have hP1 : P - 1 = (P - 2) + 1 := by omega
    rw [hP1, pow_succ] at hferm
    have hZ : ((val out : Nat) : ZMod P) = ((val x ^ (P - 2) : Nat) : ZMod P) := by
      have e : ((val out : Nat) : ZMod P) = ((sval r : Int) : ZMod P) := by
        rw [← hout]; push_cast; rfl
      rw [e]
      push_cast
      linear_combination (((val x : Nat) : ZMod P) ^ (P - 2)) * hRX - ((sval r : Int) : ZMod P) * hferm
    have := (ZMod.natCast_eq_natCast_iff' _ _ P).mp hZ
    rw [Nat.mod_eq_of_lt hout_lt] at this
    exact this

end ecc_field
