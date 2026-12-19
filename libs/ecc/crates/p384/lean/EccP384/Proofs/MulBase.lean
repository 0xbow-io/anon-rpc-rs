/-
`src/mul.rs`'s fixed-base multiplication against the specification's `smul`.

`signed_digits` writes the canonical scalar `k` as 97 signed base-16 digits `d_w ∈ [−8, 8]` with
`Σ d_w 16^w = k`. `mul_base` is a comb over the table's seven rows, spaced 14 digits apart:
offset `o` adds `Σ_i d_{14 i + o} 16^{14 i} G` from row `i`, and Horner's rule over the 14 offsets
gives `Σ_w d_w 16^w G = k G`. The sums are taken in Mathlib's group of points (`Curve.ι`), where
they are integer multiples of `G`.
-/
import EccP384.Proofs.Table

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384

/-! ## Masks as selections -/

theorem mask_and (c x : Std.U64) (hc : _root_.ecc_field.IsMask c) :
    (c &&& x).val = if c.val = 0 then 0 else x.val := by
  rw [UScalar.val_and]
  rcases hc with h | h
  · rw [h]; simp
  · have hx := _root_.ecc_field.u64_lt x
    rw [h, if_neg (by norm_num), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem complement_spec (c : _root_.ct_choice.choice.Choice) (hc : _root_.ecc_field.IsMask c) :
    _root_.ct_choice.choice.Choice.complement c
      ⦃ d => _root_.ecc_field.IsMask d ∧ (d.val = 0 ↔ c.val ≠ 0) ⦄ := by
  unfold _root_.ct_choice.choice.Choice.complement
  simp only [lift, bind_ok, WP.spec_ok]
  have hn : (~~~c).val = 2^64 - 1 - c.val := by
    show (~~~c.bv).toNat = 2^64 - 1 - c.bv.toNat
    rw [BitVec.toNat_not]
  unfold _root_.ecc_field.IsMask
  rcases hc with h | h
  · rw [hn, h]; exact ⟨Or.inr rfl, by norm_num⟩
  · rw [hn, h]; exact ⟨Or.inl (by norm_num), by norm_num⟩

/-! ## Signed digits -/

/-- A digit's signed value. -/
def sdv (d : mul.SignedDigit) : Int :=
  if d.negative.val = 0 then (d.magnitude.val : Int) else -(d.magnitude.val : Int)

/-- A digit `mul.rs` can produce: magnitude at most 8, and a mask for the sign. -/
def DigitOk (d : mul.SignedDigit) : Prop :=
  d.magnitude.val ≤ 8 ∧ _root_.ecc_field.IsMask d.negative

/-- The zero digit, as a default for reading the array. -/
def zd : mul.SignedDigit := { magnitude := 0#u64, negative := 0#u64 }

/-- Digit `w` of an array of digits. -/
def dAt (digits : Array mul.SignedDigit 97#usize) (w : Nat) : mul.SignedDigit :=
  digits.val.getD w zd

/-- `Σ_{w < n} d_w 16^w`. -/
def digitSum (digits : Array mul.SignedDigit 97#usize) (n : Nat) : Int :=
  ∑ w ∈ Finset.range n, sdv (dAt digits w) * 16^w

theorem window_digit16 (E q r : Nat) (hr : r + 4 ≤ 64) :
    (E / 2^(64*q) % 2^64) / 2^r % 2^4 = E / 2^(64*q + r) % 2^4 := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
      (by rw [show 2^64 = 2^r * 2^4 * 2^(64 - r - 4) by
            rw [← pow_add, ← pow_add]; congr 1; omega]
          exact Dvd.intro _ rfl),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

theorem windows_per_limb_eq : mul.WINDOWS_PER_LIMB = ok 16#usize := by
  unfold mul.WINDOWS_PER_LIMB mul.WINDOW_BITS; rfl

theorem windows_eq : mul.WINDOWS = ok 96#usize := by
  have h : mul.WINDOWS ⦃ r => r = 96#usize ⦄ := by
    unfold mul.WINDOWS
    rw [windows_per_limb_eq, bind_ok]
    unfold field.LIMBS
    step as ⟨r, hr⟩
    exact UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

theorem signed_digits_eq : mul.SIGNED_DIGITS = ok 97#usize := by
  have h : mul.SIGNED_DIGITS ⦃ r => r = 97#usize ⦄ := by
    unfold mul.SIGNED_DIGITS
    rw [windows_eq, bind_ok]
    step as ⟨r, hr⟩
    exact UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

theorem window_of_spec (value : Array Std.U64 6#usize) (w : Std.Usize) (hw : w.val < 96) :
    mul.window_of value w ⦃ r => r.val = _root_.ecc_field.val value / 16^w.val % 16 ⦄ := by
  unfold mul.window_of
  rw [windows_per_limb_eq, show mul.WINDOW_BITS = 4#usize by unfold mul.WINDOW_BITS; rfl]
  simp only [bind_ok]
  step as ⟨q, hq⟩
  have hq6 : q.val < 6 := by scalar_tac
  step as ⟨l, hl⟩
  step as ⟨r, hr⟩
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  have hl' : l.val = _root_.ecc_field.val value / 2^(64*q.val) % 2^64 := by
    rw [hl, _root_.ecc_field.getElem_eq_getD]
    exact (_root_.ecc_field.limbSum_limb _ _ _ hq6).symm
  rw [UScalar.val_and, show (15#u64).val = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ht,
    Nat.shiftRight_eq_div_pow, hl', window_digit16 _ _ _ (by scalar_tac),
    show (16 : Nat) = 2^4 from rfl, ← pow_mul, show 64 * q.val + s.val = 4 * w.val by omega]

theorem digitSum_succ (digits : Array mul.SignedDigit 97#usize) (n : Nat) :
    digitSum digits (n + 1) = digitSum digits n + sdv (dAt digits n) * 16^n := by
  unfold digitSum; rw [Finset.sum_range_succ]

theorem dAt_set (digits : Array mul.SignedDigit 97#usize) (w : Std.Usize) (d : mul.SignedDigit)
    (j : Nat) (hw : w.val < 97) :
    (digits.val.set w.val d).getD j zd = if j = w.val then d else dAt digits j := by
  unfold dAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · rename_i h; subst h; simp [hw]
  · rename_i h; rw [if_neg (Ne.symm h)]

theorem digitSum_set (digits : Array mul.SignedDigit 97#usize) (w : Std.Usize) (d : mul.SignedDigit)
    (n : Nat) (hn : n ≤ w.val) (hw : w.val < 97) :
    ∑ j ∈ Finset.range n, sdv ((digits.val.set w.val d).getD j zd) * 16^j = digitSum digits n := by
  unfold digitSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [dAt_set _ _ _ _ hw, if_neg (by omega)]

theorem signed_digits_loop_spec (value : Array Std.U64 6#usize)
    (digits : Array mul.SignedDigit 97#usize) (carry : Std.U64) (w : Std.Usize)
    (hw : w.val ≤ 96) (hc : carry.val ≤ 1) (hok : ∀ j < w.val, DigitOk (dAt digits j))
    (hsum : digitSum digits w.val + carry.val * 16^w.val
      = (_root_.ecc_field.val value % 16^w.val : Nat)) :
    mul.signed_digits_loop value digits carry w ⦃ r => r.2.val ≤ 1 ∧
      (∀ j < 96, DigitOk (dAt r.1 j)) ∧
      digitSum r.1 96 + r.2.val * 16^96 = (_root_.ecc_field.val value % 16^96 : Nat) ⦄ := by
  unfold mul.signed_digits_loop
  apply loop.spec_decr_nat
    (fun (x : Array mul.SignedDigit 97#usize × Std.U64 × Std.Usize) => 96 - x.2.2.val)
    (fun x => x.2.2.val ≤ 96 ∧ x.2.1.val ≤ 1 ∧ (∀ j < x.2.2.val, DigitOk (dAt x.1 j)) ∧
      digitSum x.1 x.2.2.val + x.2.1.val * 16^x.2.2.val
        = (_root_.ecc_field.val value % 16^x.2.2.val : Nat))
  · rintro ⟨digits, carry, w⟩ ⟨hw, hc, hok, hsum⟩
    simp only at hw hc hok hsum ⊢
    unfold mul.signed_digits_loop.body
    rw [windows_eq, show mul.WINDOW_BITS = 4#usize by unfold mul.WINDOW_BITS; rfl]
    simp only [bind_ok]
    split
    · rename_i hlt
      have hw96 : w.val < 96 := by scalar_tac
      step with window_of_spec value w hw96 as ⟨win, hwin⟩
      have hwin16 : win.val < 16 := by rw [hwin]; exact Nat.mod_lt _ (by norm_num)
      step as ⟨u, hu⟩
      step as ⟨u8, hu8⟩
      step as ⟨c1, hc1⟩
      have hc1v : c1.val = (u.val + 8) / 16 := by
        rw [hc1, Nat.shiftRight_eq_div_pow, hu8]
      step with from_eq_spec c1 1#u64 as ⟨neg, hneg, hnegi⟩
      unfold _root_.ct_choice.choice.Choice.mask
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step with complement_spec neg hneg as ⟨cn, hcn, hcni⟩
      step as ⟨i7, hi7⟩
      step as ⟨mag, hmagv⟩
      have hmageq : mag = (neg &&& i4) ||| (cn &&& u) :=
        UScalar.eq_of_val_eq (by rw [hmagv, UScalar.val_or, UScalar.val_or, hi5, hi7])
      subst hmageq
      step as ⟨a, ha⟩
      step as ⟨w1, hw1⟩
      have hu16 : u.val ≤ 16 := by omega
      have hc1le : c1.val ≤ 1 := by rw [hc1v]; omega
      have hnegc : neg.val ≠ 0 ↔ 8 ≤ u.val := by
        rw [hnegi]
        constructor
        · intro h; have := congrArg UScalar.val h; simp at this; omega
        · intro h; exact UScalar.eq_of_val_eq (by simp; omega)
      have hmag : ((neg &&& i4) ||| (cn &&& u)).val = if neg.val = 0 then u.val else 16 - u.val := by
        rw [UScalar.val_or, mask_and _ _ hneg, mask_and _ _ hcn]
        by_cases h0 : neg.val = 0
        · have : cn.val ≠ 0 := fun h => (hcni.mp h) h0
          rw [if_pos h0, if_pos h0, if_neg this, Nat.zero_or]
        · have : cn.val = 0 := hcni.mpr h0
          rw [if_neg h0, if_neg h0, if_pos this, Nat.or_zero, hi4]
      have hdok : DigitOk { magnitude := (neg &&& i4) ||| (cn &&& u), negative := neg } := by
        refine ⟨?_, hneg⟩
        simp only
        rw [hmag]
        split
        · rename_i h0
          have : u.val < 8 := by by_contra hc'; exact (hnegc.mpr (by omega)) h0
          omega
        · rename_i h0
          have := hnegc.mp h0
          omega
      have hsdv : sdv { magnitude := (neg &&& i4) ||| (cn &&& u), negative := neg }
          = (u.val : Int) - 16 * c1.val := by
        unfold sdv
        simp only
        rw [hmag]
        by_cases h0 : neg.val = 0
        · have : u.val < 8 := by by_contra hc'; exact (hnegc.mpr (by omega)) h0
          have : c1.val = 0 := by rw [hc1v]; omega
          rw [if_pos h0, if_pos h0, this]; simp
        · have h8 := hnegc.mp h0
          have : c1.val = 1 := by rw [hc1v]; omega
          rw [if_neg h0, if_neg h0, this]; push_cast [show u.val ≤ 16 from hu16]; ring
      have hav : a.val = digits.val.set w.val
          { magnitude := (neg &&& i4) ||| (cn &&& u), negative := neg } := by
        rw [ha, Array.set_val_eq]
      have hda : ∀ j, dAt a j = if j = w.val then
          { magnitude := (neg &&& i4) ||| (cn &&& u), negative := neg } else dAt digits j := by
        intro j; unfold dAt; rw [hav]; exact dAt_set _ _ _ _ (by omega)
      have hw1v : w1.val = w.val + 1 := by omega
      refine ⟨by omega, hc1le, fun j hj => ?_, ?_, by omega⟩
      · rw [hda]
        split
        · exact hdok
        · exact hok j (by omega)
      · rw [hw1v, digitSum_succ]
        have hlow : digitSum a w.val = digitSum digits w.val := by
          unfold digitSum
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hda, if_neg (by omega)]
        have hmod : _root_.ecc_field.val value % 16^(w.val + 1)
            = _root_.ecc_field.val value % 16^w.val + 16^w.val * win.val := by
          rw [pow_succ, Nat.mod_mul, hwin]
        have huz : (u.val : Int) = win.val + carry.val := by exact_mod_cast hu
        rw [hlow, hda, if_pos rfl, hsdv, hmod, Nat.cast_add, ← hsum, Nat.cast_mul, huz]
        push_cast
        ring
    · rename_i hge
      rw [WP.spec_ok]
      have : w.val = 96 := by scalar_tac
      rw [this] at hok hsum
      exact ⟨hc, hok, hsum⟩
  · exact ⟨hw, hc, hok, hsum⟩

/-! ## One row of the comb -/

/-- The entry `row_lookup` reads for magnitude `m`: `m - 1`, and `0` for `m = 0`. -/
theorem row_lookup_loop_spec (row : Array (Array FeB 2#usize) 8#usize) (i : Nat)
    (hrow : RowRepr row i 8) (mg : Std.U64) (hm : mg.val ≤ 8) (x y : FeB) (e : Std.Usize)
    (he1 : 1 ≤ e.val) (he : e.val ≤ 8)
    (hx : ReprB x (entryX i (if mg.val ≤ e.val then mg.val - 1 else 0)))
    (hy : ReprB y (entryY i (if mg.val ≤ e.val then mg.val - 1 else 0))) :
    mul.row_lookup_loop row mg x y e
      ⦃ r => ReprB r.1 (entryX i (mg.val - 1)) ∧ ReprB r.2 (entryY i (mg.val - 1)) ⦄ := by
  unfold mul.row_lookup_loop
  apply loop.spec_decr_nat (fun (s : FeB × FeB × Std.Usize) => 8 - s.2.2.val)
    (fun s => 1 ≤ s.2.2.val ∧ s.2.2.val ≤ 8 ∧
      ReprB s.1 (entryX i (if mg.val ≤ s.2.2.val then mg.val - 1 else 0)) ∧
      ReprB s.2.1 (entryY i (if mg.val ≤ s.2.2.val then mg.val - 1 else 0)))
  · rintro ⟨x, y, e⟩ ⟨he1, he, hx, hy⟩
    simp only at he1 he hx hy ⊢
    unfold mul.row_lookup_loop.body
    rw [show base_table.ROW_ENTRIES = 8#usize by unfold base_table.ROW_ENTRIES; rfl]
    split
    · rename_i hlt
      have he8 : e.val < 8 := by scalar_tac
      step as ⟨c, hc⟩
      step as ⟨c1, hc1⟩
      step with from_eq_spec c1 mg as ⟨hit, hhit, hhiti⟩
      step as ⟨a, ha⟩
      obtain ⟨ent, hent, ex, ey, hev, hex, hey⟩ := hrow e.val he8
      have hae : a = ent := by
        rw [List.getElem?_eq_getElem (by scalar_tac)] at hent
        rw [ha]; exact Option.some.inj hent
      subst hae
      step as ⟨f, hf⟩
      have hf' : f = ex := by rw [hf]; simp only [hev, List.getElem_cons_zero]
      subst hf'
      step with selectB _ _ _ _ hx hex hit hhit as ⟨x1, hx1⟩
      step as ⟨f1, hf1⟩
      have hf1' : f1 = ey := by rw [hf1]; simp only [hev, List.getElem_cons_succ, List.getElem_cons_zero]
      subst hf1'
      step with selectB _ _ _ _ hy hey hit hhit as ⟨y1, hy1⟩
      step as ⟨e1, he1'⟩
      have hcv : c.val = e.val := by
        rw [hc]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      have hc1v : c1.val = e.val + 1 := by omega
      have hsel : (if hit.val = 0 then (if mg.val ≤ e.val then mg.val - 1 else 0) else e.val)
          = (if mg.val ≤ e1.val then mg.val - 1 else 0) := by
        by_cases hh : hit.val = 0
        · have hne : c1 ≠ mg := fun h => (hhiti.mpr h) hh
          have hne' : mg.val ≠ e.val + 1 := fun h => hne (UScalar.eq_of_val_eq (by omega))
          rw [if_pos hh]
          by_cases hm : mg.val ≤ e.val
          · rw [if_pos hm, if_pos (by omega)]
          · rw [if_neg hm, if_neg (by omega)]
        · have heq := hhiti.mp hh
          have : mg.val = e.val + 1 := by rw [← heq, hc1v]
          rw [if_neg hh, if_pos (by omega)]
          omega
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · rw [← hsel, apply_ite (entryX i)]; exact hx1
      · rw [← hsel, apply_ite (entryY i)]; exact hy1
    · have he8 : e.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      rw [he8, if_pos (by omega)] at hx hy
      exact ⟨hx, hy⟩
  · exact ⟨he1, he, hx, hy⟩

theorem row_lookup_spec (row : Array (Array FeB 2#usize) 8#usize) (i : Nat)
    (hrow : RowRepr row i 8) (mg : Std.U64) (hm : mg.val ≤ 8) :
    mul.row_lookup row mg
      ⦃ r => ReprB r.1 (entryX i (mg.val - 1)) ∧ ReprB r.2 (entryY i (mg.val - 1)) ⦄ := by
  have h1 : (1#usize).val = 1 := by scalar_tac
  unfold mul.row_lookup
  obtain ⟨ent, hent, ex, ey, hev, hex, hey⟩ := hrow 0 (by norm_num)
  step as ⟨a, ha⟩
  have hae : a = ent := by
    rw [List.getElem?_eq_getElem (by scalar_tac)] at hent
    rw [ha]; exact Option.some.inj hent
  subst hae
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hx' : x = ex := by rw [hx]; simp only [hev, List.getElem_cons_zero]
  have hy' : y = ey := by rw [hy]; simp only [hev, List.getElem_cons_succ, List.getElem_cons_zero]
  subst hx' hy'
  apply row_lookup_loop_spec row i hrow mg hm _ _ 1#usize (by omega) (by omega)
  · split <;> (rename_i h; first | (rw [show mg.val - 1 = 0 by omega]; exact hex) | exact hex)
  · split <;> (rename_i h; first | (rw [show mg.val - 1 = 0 by omega]; exact hey) | exact hey)

/-- The comb's step: a point standing for `P + d 2^(56 i) G` for digit `d` and row `i`. -/
abbrev Comb (r : point.ProjectivePoint) (z : Int) : Prop :=
  ∃ R, PointRepr r R ∧ OnC R ∧ ι R = z • ι P384.curve.g

/-- `add_row_entry` adds `d · 2^(56 i) G` for the digit `d`, from row `i` of the table. -/
theorem add_row_entry_spec {acc : point.ProjectivePoint} {P : Point P384.curve.F}
    (hp : PointRepr acc P) (hP : OnC P) (row : Array (Array FeB 2#usize) 8#usize) {i : Nat}
    (hi : i < 7) (hrow : RowRepr row i 8) (d : mul.SignedDigit) (hd : DigitOk d) :
    mul.add_row_entry acc row d ⦃ r => ∃ R, PointRepr r R ∧ OnC R ∧
      ι R = ι P + (sdv d * 2^(56*i)) • ι P384.curve.g ⦄ := by
  obtain ⟨hm, hneg⟩ := hd
  unfold mul.add_row_entry
  step with row_lookup_spec row i hrow d.magnitude hm as ⟨x, y, hx, hy⟩
  step with negB _ _ hy as ⟨f, hf⟩
  step with selectB _ _ _ _ hy hf d.negative hneg as ⟨y1, hy1⟩
  have hA0 := entry_onC hi (show d.magnitude.val - 1 < 8 by omega)
  have hA : OnC (.affine (entryX i (d.magnitude.val - 1))
      (if d.negative.val = 0 then entryY i (d.magnitude.val - 1)
        else -entryY i (d.magnitude.val - 1))) := by
    by_cases hn : d.negative.val = 0
    · rw [if_pos hn]; exact hA0
    · rw [if_neg hn]; exact onCurve_neg hA0
  step with add_affine_spec hp hx hy1 hP hA as ⟨sum, hsum⟩
  step with from_eq_spec d.magnitude 0#u64 as ⟨c, hc, hci⟩
  apply spec_mono (select_spec hsum hp c hc)
  intro r hr
  by_cases h0 : c.val = 0
  · rw [if_pos h0] at hr
    have hm0 : d.magnitude.val ≠ 0 := fun h =>
      (hci.mpr (UScalar.eq_of_val_eq (by rw [h]; rfl))) h0
    refine ⟨_, hr, onCurve_add hP hA, (ι_add hP hA).trans ?_⟩
    congr 1
    have he := (base_entry hi (show d.magnitude.val - 1 < 8 by omega)).2
    unfold sdv
    split
    · rename_i hn
      erw [he, ← natCast_zsmul]
      congr 1
      push_cast [show d.magnitude.val - 1 + 1 = d.magnitude.val by omega]
      ring
    · rename_i hn
      rw [show (Point.affine (entryX i (d.magnitude.val - 1)) (-entryY i (d.magnitude.val - 1))
          : Point P384.curve.F) = P384.curve.neg (.affine (entryX i (d.magnitude.val - 1))
            (entryY i (d.magnitude.val - 1))) from rfl, ι_neg hA0]
      erw [he, ← natCast_zsmul, ← neg_zsmul]
      congr 1
      push_cast [show d.magnitude.val - 1 + 1 = d.magnitude.val by omega]
      ring
  · rw [if_neg h0] at hr
    have hm0 : d.magnitude = 0#u64 := hci.mp h0
    refine ⟨_, hr, hP, ?_⟩
    have : sdv d = 0 := by unfold sdv; rw [hm0]; split <;> simp
    rw [this, zero_mul, zero_zsmul, add_zero]

/-! ## The comb -/

/-- Row `r`'s term at offset `o`: `d_{14 r + o} 2^(56 r)`, where that digit exists. -/
def rowTerm (digits : Array mul.SignedDigit 97#usize) (o r : Nat) : Int :=
  if 14 * r + o < 97 then sdv (dAt digits (14 * r + o)) * 2^(56 * r) else 0

/-- What `add_rows` adds at offset `o` from its first `n` rows. -/
def rowSum (digits : Array mul.SignedDigit 97#usize) (o n : Nat) : Int :=
  ∑ r ∈ Finset.range n, rowTerm digits o r

theorem rowSum_stable (digits : Array mul.SignedDigit 97#usize) (o n : Nat)
    (hn : 97 ≤ 14 * n + o) : ∀ k, n ≤ k → rowSum digits o k = rowSum digits o n := by
  intro k hk
  induction k with
  | zero => rw [show n = 0 by omega]
  | succ k ih =>
    by_cases h : n ≤ k
    · unfold rowSum at ih ⊢
      rw [Finset.sum_range_succ, ih h, rowTerm, if_neg (by omega), add_zero]
    · rw [show n = k + 1 by omega]

theorem table_spec_rows : base_table.BASE_ROWS = 7#usize := by
  unfold base_table.BASE_ROWS; rfl

theorem row_spacing_eq : base_table.ROW_SPACING = 14#usize := by
  unfold base_table.ROW_SPACING; rfl

theorem add_rows_spec (acc : point.ProjectivePoint) (z : Int) (hacc : Comb acc z)
    (digits : Array mul.SignedDigit 97#usize) (hok : ∀ j < 97, DigitOk (dAt digits j))
    (offset : Std.Usize) (ho : offset.val < 14) :
    mul.add_rows acc digits offset ⦃ r => Comb r (z + rowSum digits offset.val 7) ⦄ := by
  unfold mul.add_rows mul.add_rows_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 7 - s.2.val)
    (fun s => s.2.val ≤ 7 ∧ Comb s.1 (z + rowSum digits offset.val s.2.val))
  · rintro ⟨out, row⟩ ⟨hrow, R, hR, hRc, hRι⟩
    simp only at hrow hR hRc hRι ⊢
    unfold mul.add_rows_loop.body
    rw [table_spec_rows, row_spacing_eq, signed_digits_eq]
    simp only [bind_ok]
    split
    · rename_i hlt
      have hr7 : row.val < 7 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      split
      · rename_i hlt2
        have h97 : 14 * row.val + offset.val < 97 := by scalar_tac
        step with base_table_spec as ⟨t, ht⟩
        obtain ⟨rw', hrw, hrr⟩ := ht row.val hr7
        step as ⟨a1, ha1⟩
        have ha1' : a1 = rw' := by
          rw [List.getElem?_eq_getElem (by scalar_tac)] at hrw
          rw [ha1]; exact Option.some.inj hrw
        subst ha1'
        step as ⟨i3, hi3⟩
        step as ⟨sd, hsd⟩
        have hsd' : sd = dAt digits (14 * row.val + offset.val) := by
          rw [hsd]; unfold dAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]
          simp only [Option.getD_some]
          congr 1; scalar_tac
        step with add_row_entry_spec hR hRc a1 hr7 hrr sd (hsd' ▸ hok _ h97) as ⟨out1, R1, hR1, hR1c, hR1ι⟩
        step as ⟨row1, hrow1⟩
        refine ⟨by scalar_tac, ⟨R1, hR1, hR1c, ?_⟩, by scalar_tac⟩
        rw [hR1ι, hRι, ← add_zsmul, show row1.val = row.val + 1 by scalar_tac]
        congr 1
        unfold rowSum
        rw [Finset.sum_range_succ, rowTerm, if_pos h97, hsd']
        ring
      · rename_i hge
        rw [WP.spec_ok]
        have h97 : 97 ≤ 14 * row.val + offset.val := by scalar_tac
        rw [rowSum_stable digits _ _ h97 7 hrow]
        exact ⟨R, hR, hRc, hRι⟩
    · rw [WP.spec_ok]
      have : row.val = 7 := by scalar_tac
      rw [← this]
      exact ⟨R, hR, hRc, hRι⟩
  · refine ⟨by simp, ?_⟩
    obtain ⟨R, hR, hRc, hRι⟩ := hacc
    exact ⟨R, hR, hRc, by simp [rowSum, hRι]⟩

theorem double_window_spec (acc : point.ProjectivePoint) (z : Int) (hacc : Comb acc z) :
    mul.double_window acc ⦃ r => Comb r (16 * z) ⦄ := by
  unfold mul.double_window mul.double_window_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 4 - s.2.val)
    (fun s => s.2.val ≤ 4 ∧ Comb s.1 (2^s.2.val * z))
  · rintro ⟨out, k⟩ ⟨hk, R, hR, hRc, hRι⟩
    simp only at hk hR hRc hRι ⊢
    unfold mul.double_window_loop.body
    rw [show mul.WINDOW_BITS = 4#usize by unfold mul.WINDOW_BITS; rfl]
    split
    · step with double_spec hR hRc as ⟨o1, ho1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ⟨_, ho1, onCurve_add hRc hRc, ?_⟩, by scalar_tac⟩
      rw [ι_add hRc hRc, hRι, ← add_zsmul, show k1.val = k.val + 1 by scalar_tac, pow_succ]
      congr 1; ring
    · rw [WP.spec_ok]
      have : k.val = 4 := by scalar_tac
      rw [this] at hRι
      exact ⟨R, hR, hRc, by rw [hRι]; norm_num⟩
  · obtain ⟨R, hR, hRc, hRι⟩ := hacc
    exact ⟨by simp, R, hR, hRc, by simp [hRι]⟩

/-- Horner's rule over offsets `o` to 13: `Σ_{t < 14 - o} 16^t rowSum (o + t)`. -/
def hornerSum (digits : Array mul.SignedDigit 97#usize) (o : Nat) : Int :=
  ∑ t ∈ Finset.range (14 - o), 16^t * rowSum digits (o + t) 7

theorem hornerSum_step (digits : Array mul.SignedDigit 97#usize) (o : Nat) (ho : 1 ≤ o)
    (ho14 : o ≤ 14) :
    hornerSum digits (o - 1) = 16 * hornerSum digits o + rowSum digits (o - 1) 7 := by
  unfold hornerSum
  rw [show 14 - (o - 1) = (14 - o) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [pow_succ, show o - 1 + (t + 1) = o + t by omega]
  ring

set_option exponentiation.threshold 512 in
theorem hornerSum_zero (digits : Array mul.SignedDigit 97#usize) :
    hornerSum digits 0 = digitSum digits 97 := by
  simp only [hornerSum, rowSum, rowTerm, digitSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem to_canonicalS (x : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn)
    (hx : ReprS x a) :
    ecc_field.element.Fe.to_canonical field.ScalarField.Insts.Ecc_fieldElementFieldParams6 x
      ⦃ v => _root_.ecc_field.val v = a.val ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact to_canonical_q _ m hm hv hp x a hx

theorem n_lt : P384.n < 16^96 := by decide +kernel

/-- **`signed_digits`**: 97 digits of magnitude at most 8 whose value is the scalar. -/
theorem false_eq : ct_choice.choice.Choice.FALSE = ok (0#u64) := by
  unfold ct_choice.choice.Choice.FALSE _root_.ct_choice.choice.Choice.FALSE; rfl

theorem zero_digit_eq : mul.ZERO_DIGIT = ok zd := by
  unfold mul.ZERO_DIGIT; rw [false_eq, bind_ok]; rfl

theorem signed_digits_spec (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize)
    (a : P384.Fn) (hk : ReprS k a) :
    mul.signed_digits k ⦃ d => (∀ j < 97, DigitOk (dAt d j)) ∧ digitSum d 97 = (a.val : Int) ⦄ := by
  unfold mul.signed_digits
  step with to_canonicalS k a hk as ⟨v, hv⟩
  rw [zero_digit_eq, bind_ok]
  step with signed_digits_loop_spec v (Array.repeat 97#usize zd) 0#u64 0#usize (by simp) (by simp)
    (by simp) (by simp [digitSum]) as ⟨digits, carry, hc, hok, hsum⟩
  rw [false_eq, bind_ok, windows_eq, bind_ok]
  step as ⟨d, hd⟩
  have hdat : ∀ j, dAt d j = if j = 96 then { magnitude := carry, negative := 0#u64 }
      else dAt digits j := by
    intro j; unfold dAt; rw [hd, Array.set_val_eq]; exact dAt_set digits 96#usize _ j (by simp)
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hdat]
    split
    · exact ⟨show carry.val ≤ 8 by omega, Or.inl rfl⟩
    · exact hok j (by omega)
  · rw [digitSum_succ, digitSum, hdat, if_pos rfl]
    have hv' : (_root_.ecc_field.val v % 16^96 : Nat) = a.val := by
      rw [hv, Nat.mod_eq_of_lt (lt_trans a.isLt n_lt)]
    have h96 : ∑ w ∈ Finset.range 96, sdv (dAt d w) * 16^w = digitSum digits 96 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_range] at hw
      rw [hdat, if_neg (by omega)]
    rw [h96]
    unfold sdv
    simp only [show (0#u64 : Std.U64).val = 0 from rfl, ite_true]
    rw [hsum, hv']

/-- **`mul_base` is the specification's `k G`.** -/
theorem mul_base_spec (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn)
    (hk : ReprS k a) :
    mul.mul_base k ⦃ r => PointRepr r (P384.curve.smul a.val P384.curve.g) ⦄ := by
  unfold mul.mul_base
  step with signed_digits_spec k a hk as ⟨digits, hok, hsum⟩
  rw [row_spacing_eq]
  step as ⟨o, ho⟩
  step with identity_spec as ⟨pp, hpp⟩
  step with add_rows_spec pp 0 ⟨_, hpp, onC_inf, by rw [ι_inf]; exact (zero_zsmul _).symm⟩ digits hok o
    (by scalar_tac) as ⟨acc, R0, hR0, hR0c, hR0ι⟩
  have hacc : Comb acc (0 + rowSum digits o.val 7) := ⟨R0, hR0, hR0c, hR0ι⟩
  have hfin : ∀ r, Comb r (hornerSum digits 0) →
      PointRepr r (P384.curve.smul a.val P384.curve.g) := by
    rintro r ⟨R, hR, hRc, hRι⟩
    have : R = P384.curve.smul a.val P384.curve.g := by
      apply ι_inj hRc (onC_smul onC_g _)
      rw [hRι, ι_smul onC_g, hornerSum_zero, hsum, natCast_zsmul]
    rwa [← this]
  unfold mul.mul_base_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize × point.ProjectivePoint) => s.1.val)
    (fun s => s.1.val ≤ 13 ∧ Comb s.2 (hornerSum digits s.1.val))
  · rintro ⟨o, acc⟩ ⟨ho, hacc⟩
    simp only at ho hacc ⊢
    unfold mul.mul_base_loop.body
    split
    · step as ⟨o1, ho1⟩
      step with double_window_spec acc _ hacc as ⟨pp, R1, hR1, hR1c, hR1ι⟩
      step with add_rows_spec pp _ ⟨R1, hR1, hR1c, hR1ι⟩ digits hok o1 (by scalar_tac)
        as ⟨acc1, R2, hR2, hR2c, hR2ι⟩
      have hacc1 : Comb acc1 (16 * hornerSum digits o.val + rowSum digits o1.val 7) :=
        ⟨R2, hR2, hR2c, hR2ι⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [show o1.val = o.val - 1 by scalar_tac] at hacc1
      rw [show o1.val = o.val - 1 by scalar_tac, hornerSum_step digits o.val (by scalar_tac)
        (by omega)]
      exact hacc1
    · rw [WP.spec_ok]
      have : o.val = 0 := by scalar_tac
      rw [this] at hacc
      exact hfin _ hacc
  · refine ⟨by scalar_tac, ?_⟩
    have : o.val = 13 := by scalar_tac
    rw [this]
    have h13 : hornerSum digits 13 = rowSum digits 13 7 := by
      simp [hornerSum]
    rw [h13]
    simpa [this] using hacc

end ecc_p384
