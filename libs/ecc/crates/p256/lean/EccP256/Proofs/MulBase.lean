/-
`src/mul.rs`'s fixed-base multiplication against the specification's `smul`.

`signed_digits` writes the canonical scalar `k` as 65 signed base-16 digits `d_w ∈ [−8, 8]` with
`Σ d_w 16^w = k`. `mul_base` is a comb over the table's 33 rows: the odd digits' sum
`Σ_i d_{2 i + 1} 256^i G`, four doublings, then the even digits' sum `Σ_i d_{2 i} 256^i G`, which
together are `Σ_w d_w 16^w G = k G`. The sums are taken in Mathlib's group of points (`Curve.ι`),
where they are integer multiples of `G`.
-/
import EccP256.Proofs.Table

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP256.Curve

namespace ecc_p256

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
def dAt (digits : Array mul.SignedDigit 65#usize) (w : Nat) : mul.SignedDigit :=
  digits.val.getD w zd

/-- `Σ_{w < n} d_w 16^w`. -/
def digitSum (digits : Array mul.SignedDigit 65#usize) (n : Nat) : Int :=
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

theorem windows_eq : mul.WINDOWS = ok 64#usize := by
  have h : mul.WINDOWS ⦃ r => r = 64#usize ⦄ := by
    unfold mul.WINDOWS
    rw [windows_per_limb_eq, bind_ok]
    unfold field.LIMBS
    step as ⟨r, hr⟩
    exact UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

theorem signed_digits_eq : mul.SIGNED_DIGITS = ok 65#usize := by
  have h : mul.SIGNED_DIGITS ⦃ r => r = 65#usize ⦄ := by
    unfold mul.SIGNED_DIGITS
    rw [windows_eq, bind_ok]
    step as ⟨r, hr⟩
    exact UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

theorem window_of_spec (value : Array Std.U64 4#usize) (w : Std.Usize) (hw : w.val < 64) :
    mul.window_of value w ⦃ r => r.val = _root_.ecc_field.val value / 16^w.val % 16 ⦄ := by
  unfold mul.window_of
  rw [windows_per_limb_eq, show mul.WINDOW_BITS = 4#usize by unfold mul.WINDOW_BITS; rfl]
  simp only [bind_ok]
  step as ⟨q, hq⟩
  have hq6 : q.val < 4 := by scalar_tac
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

theorem digitSum_succ (digits : Array mul.SignedDigit 65#usize) (n : Nat) :
    digitSum digits (n + 1) = digitSum digits n + sdv (dAt digits n) * 16^n := by
  unfold digitSum; rw [Finset.sum_range_succ]

theorem dAt_set (digits : Array mul.SignedDigit 65#usize) (w : Std.Usize) (d : mul.SignedDigit)
    (j : Nat) (hw : w.val < 65) :
    (digits.val.set w.val d).getD j zd = if j = w.val then d else dAt digits j := by
  unfold dAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · rename_i h; subst h; simp [hw]
  · rename_i h; rw [ite_eq_right (Ne.symm h)]

theorem digitSum_set (digits : Array mul.SignedDigit 65#usize) (w : Std.Usize) (d : mul.SignedDigit)
    (n : Nat) (hn : n ≤ w.val) (hw : w.val < 65) :
    ∑ j ∈ Finset.range n, sdv ((digits.val.set w.val d).getD j zd) * 16^j = digitSum digits n := by
  unfold digitSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [dAt_set _ _ _ _ hw, ite_eq_right (by omega)]

theorem signed_digits_loop_spec (value : Array Std.U64 4#usize)
    (digits : Array mul.SignedDigit 65#usize) (carry : Std.U64) (w : Std.Usize)
    (hw : w.val ≤ 64) (hc : carry.val ≤ 1) (hok : ∀ j < w.val, DigitOk (dAt digits j))
    (hsum : digitSum digits w.val + carry.val * 16^w.val
      = (_root_.ecc_field.val value % 16^w.val : Nat)) :
    mul.signed_digits_loop value digits carry w ⦃ r => r.2.val ≤ 1 ∧
      (∀ j < 64, DigitOk (dAt r.1 j)) ∧
      digitSum r.1 64 + r.2.val * 16^64 = (_root_.ecc_field.val value % 16^64 : Nat) ⦄ := by
  unfold mul.signed_digits_loop
  apply loop.spec_decr_nat
    (fun (x : Array mul.SignedDigit 65#usize × Std.U64 × Std.Usize) => 64 - x.2.2.val)
    (fun x => x.2.2.val ≤ 64 ∧ x.2.1.val ≤ 1 ∧ (∀ j < x.2.2.val, DigitOk (dAt x.1 j)) ∧
      digitSum x.1 x.2.2.val + x.2.1.val * 16^x.2.2.val
        = (_root_.ecc_field.val value % 16^x.2.2.val : Nat))
  · rintro ⟨digits, carry, w⟩ ⟨hw, hc, hok, hsum⟩
    simp only at hw hc hok hsum ⊢
    unfold mul.signed_digits_loop.body
    rw [windows_eq, show mul.WINDOW_BITS = 4#usize by unfold mul.WINDOW_BITS; rfl]
    simp only [bind_ok]
    split
    · rename_i hlt
      have hw64 : w.val < 64 := by scalar_tac
      step with window_of_spec value w hw64 as ⟨win, hwin⟩
      have hwin16 : win.val < 16 := by rw [hwin]; exact Nat.mod_lt _ (by norm_num)
      step as ⟨u, hu⟩
      step as ⟨u8, hu8⟩
      step as ⟨c1, hc1⟩
      have hc1v : c1.val = (u.val + 8) / 16 := by
        rw [hc1, Nat.shiftRight_eq_div_pow, hu8]
      step with _root_.ecc_field.choice_from_eq_spec c1 1#u64 as ⟨neg, hneg, hnegi⟩
      unfold _root_.ct_choice.choice.Choice.mask
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step with _root_.ecc_field.choice_complement_spec neg hneg as ⟨cn, hcn, hcni⟩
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
        rw [UScalar.val_or, _root_.ecc_field.mask_and _ _ hneg, _root_.ecc_field.mask_and _ _ hcn]
        by_cases h0 : neg.val = 0
        · have : cn.val ≠ 0 := fun h => (hcni.mp h) h0
          rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right this, Nat.zero_or]
        · have : cn.val = 0 := hcni.mpr h0
          rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left this, Nat.or_zero, hi4]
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
          rw [ite_eq_left h0, ite_eq_left h0, this]; simp
        · have h8 := hnegc.mp h0
          have : c1.val = 1 := by rw [hc1v]; omega
          rw [ite_eq_right h0, ite_eq_right h0, this]; push_cast [show u.val ≤ 16 from hu16]; ring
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
          rw [hda, ite_eq_right (by omega)]
        have hmod : _root_.ecc_field.val value % 16^(w.val + 1)
            = _root_.ecc_field.val value % 16^w.val + 16^w.val * win.val := by
          rw [pow_succ, Nat.mod_mul, hwin]
        have huz : (u.val : Int) = win.val + carry.val := by exact_mod_cast hu
        rw [hlow, hda, ite_eq_left rfl, hsdv, hmod, Nat.cast_add, ← hsum, Nat.cast_mul, huz]
        push_cast
        ring
    · rename_i hge
      rw [WP.spec_ok]
      have : w.val = 64 := by scalar_tac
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
      step with _root_.ecc_field.choice_from_eq_spec c1 mg as ⟨hit, hhit, hhiti⟩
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
          rw [ite_eq_left hh]
          by_cases hm : mg.val ≤ e.val
          · rw [ite_eq_left hm, ite_eq_left (by omega)]
          · rw [ite_eq_right hm, ite_eq_right (by omega)]
        · have heq := hhiti.mp hh
          have : mg.val = e.val + 1 := by rw [← heq, hc1v]
          rw [ite_eq_right hh, ite_eq_left (by omega)]
          omega
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · rw [← hsel, apply_ite (entryX i)]; exact hx1
      · rw [← hsel, apply_ite (entryY i)]; exact hy1
    · have he8 : e.val = 8 := by scalar_tac
      rw [WP.spec_ok]
      rw [he8, ite_eq_left (by omega)] at hx hy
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

/-- `r` stands for a point on the curve that is `z P` in the group. -/
abbrev MultP (P : Point P256.curve.F) (r : point.ProjectivePoint) (z : Int) : Prop :=
  ∃ R, PointRepr r R ∧ OnC R ∧ ι R = z • ι P

/-- The comb's accumulator: a multiple of `G`. -/
abbrev Comb (r : point.ProjectivePoint) (z : Int) : Prop := MultP P256.curve.g r z

/-- `add_row_entry` adds `d · 256^i G` for the digit `d`, from row `i` of the table. -/
theorem add_row_entry_spec {acc : point.ProjectivePoint} {P : Point P256.curve.F}
    (hp : PointRepr acc P) (hP : OnC P) (row : Array (Array FeB 2#usize) 8#usize) {i : Nat}
    (hi : i < 33) (hrow : RowRepr row i 8) (d : mul.SignedDigit) (hd : DigitOk d) :
    mul.add_row_entry acc row d ⦃ r => ∃ R, PointRepr r R ∧ OnC R ∧
      ι R = ι P + (sdv d * 256^i) • ι P256.curve.g ⦄ := by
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
    · rw [ite_eq_left hn]; exact hA0
    · rw [ite_eq_right hn]; exact onCurve_neg hA0
  step with add_affine_spec hp hx hy1 hP hA as ⟨sum, hsum⟩
  step with _root_.ecc_field.choice_from_eq_spec d.magnitude 0#u64 as ⟨c, hc, hci⟩
  apply spec_mono (select_spec hsum hp c hc)
  intro r hr
  by_cases h0 : c.val = 0
  · rw [ite_eq_left h0] at hr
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
          : Point P256.curve.F) = P256.curve.neg (.affine (entryX i (d.magnitude.val - 1))
            (entryY i (d.magnitude.val - 1))) from rfl, ι_neg hA0]
      erw [he, ← natCast_zsmul, ← neg_zsmul]
      congr 1
      push_cast [show d.magnitude.val - 1 + 1 = d.magnitude.val by omega]
      ring
  · rw [ite_eq_right h0] at hr
    have hm0 : d.magnitude = 0#u64 := hci.mp h0
    refine ⟨_, hr, hP, ?_⟩
    have : sdv d = 0 := by unfold sdv; rw [hm0]; split <;> simp
    rw [this, zero_mul, zero_zsmul, add_zero]

/-! ## The comb -/

/-- Row `r`'s term at parity `o`: `d_{2 r + o} 256^r`, where that digit exists. -/
def rowTerm (digits : Array mul.SignedDigit 65#usize) (o r : Nat) : Int :=
  if 2 * r + o < 65 then sdv (dAt digits (2 * r + o)) * 256^r else 0

/-- What `add_rows` adds at parity `o` from its first `n` rows. -/
def rowSum (digits : Array mul.SignedDigit 65#usize) (o n : Nat) : Int :=
  ∑ r ∈ Finset.range n, rowTerm digits o r

theorem rowSum_stable (digits : Array mul.SignedDigit 65#usize) (o n : Nat)
    (hn : 65 ≤ 2 * n + o) : ∀ k, n ≤ k → rowSum digits o k = rowSum digits o n := by
  intro k hk
  induction k with
  | zero => rw [show n = 0 by omega]
  | succ k ih =>
    by_cases h : n ≤ k
    · unfold rowSum at ih ⊢
      rw [Finset.sum_range_succ, ih h, rowTerm, ite_eq_right (by omega), add_zero]
    · rw [show n = k + 1 by omega]

theorem table_spec_rows : base_table.BASE_ROWS = 33#usize := by
  unfold base_table.BASE_ROWS; rfl

theorem add_rows_spec (acc : point.ProjectivePoint) (z : Int) (hacc : Comb acc z)
    (digits : Array mul.SignedDigit 65#usize) (hok : ∀ j < 65, DigitOk (dAt digits j))
    (parity : Std.Usize) (ho : parity.val < 2) :
    mul.add_rows acc digits parity ⦃ r => Comb r (z + rowSum digits parity.val 33) ⦄ := by
  unfold mul.add_rows mul.add_rows_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 33 - s.2.val)
    (fun s => s.2.val ≤ 33 ∧ Comb s.1 (z + rowSum digits parity.val s.2.val))
  · rintro ⟨out, row⟩ ⟨hrow, R, hR, hRc, hRι⟩
    simp only at hrow hR hRc hRι ⊢
    unfold mul.add_rows_loop.body
    rw [table_spec_rows, signed_digits_eq]
    simp only [bind_ok]
    split
    · rename_i hlt
      have hr33 : row.val < 33 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      split
      · rename_i hlt2
        have h65 : 2 * row.val + parity.val < 65 := by scalar_tac
        step with base_table_spec as ⟨t, ht⟩
        obtain ⟨rw', hrw, hrr⟩ := ht row.val hr33
        step as ⟨a1, ha1⟩
        have ha1' : a1 = rw' := by
          rw [List.getElem?_eq_getElem (by scalar_tac)] at hrw
          rw [ha1]; exact Option.some.inj hrw
        subst ha1'
        step as ⟨i3, hi3⟩
        step as ⟨sd, hsd⟩
        have hsd' : sd = dAt digits (2 * row.val + parity.val) := by
          rw [hsd]; unfold dAt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by scalar_tac)]
          simp only [Option.getD_some]
          congr 1; scalar_tac
        step with add_row_entry_spec hR hRc a1 hr33 hrr sd (hsd' ▸ hok _ h65) as ⟨out1, R1, hR1, hR1c, hR1ι⟩
        step as ⟨row1, hrow1⟩
        refine ⟨by scalar_tac, ⟨R1, hR1, hR1c, ?_⟩, by scalar_tac⟩
        rw [hR1ι, hRι, ← add_zsmul, show row1.val = row.val + 1 by scalar_tac]
        congr 1
        unfold rowSum
        rw [Finset.sum_range_succ, rowTerm, ite_eq_left h65, hsd']
        ring
      · rename_i hge
        rw [WP.spec_ok]
        have h65 : 65 ≤ 2 * row.val + parity.val := by scalar_tac
        rw [rowSum_stable digits _ _ h65 33 hrow]
        exact ⟨R, hR, hRc, hRι⟩
    · rw [WP.spec_ok]
      have : row.val = 33 := by scalar_tac
      rw [← this]
      exact ⟨R, hR, hRc, hRι⟩
  · refine ⟨by simp, ?_⟩
    obtain ⟨R, hR, hRc, hRι⟩ := hacc
    exact ⟨R, hR, hRc, by simp [rowSum, hRι]⟩

theorem double_window_spec {P : Point P256.curve.F} (acc : point.ProjectivePoint) (z : Int)
    (hacc : MultP P acc z) : mul.double_window acc ⦃ r => MultP P r (16 * z) ⦄ := by
  unfold mul.double_window mul.double_window_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 4 - s.2.val)
    (fun s => s.2.val ≤ 4 ∧ MultP P s.1 (2^s.2.val * z))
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

set_option exponentiation.threshold 512 in
/-- The odd digits' sum times 16 and the even digits' sum are all the digits. -/
theorem rowSums_eq (digits : Array mul.SignedDigit 65#usize) :
    16 * rowSum digits 1 33 + rowSum digits 0 33 = digitSum digits 65 := by
  simp only [rowSum, rowTerm, digitSum, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem to_canonicalS (x : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : P256.Fn)
    (hx : ReprS x a) :
    ecc_field.element.Fe.to_canonical field.ScalarField.Insts.Ecc_fieldElementFieldParams4 x
      ⦃ v => _root_.ecc_field.val v = a.val ⦄ := by
  obtain ⟨m, hm, hv, hp⟩ := scalar_modulus
  exact to_canonical_q _ m hm hv hp x a hx

theorem n_lt : P256.n < 16^64 := by decide +kernel

theorem false_eq : ct_choice.choice.Choice.FALSE = ok (0#u64) := by
  unfold ct_choice.choice.Choice.FALSE _root_.ct_choice.choice.Choice.FALSE; rfl

theorem zero_digit_eq : mul.ZERO_DIGIT = ok zd := by
  unfold mul.ZERO_DIGIT; rw [false_eq, bind_ok]; rfl

/-- **`signed_digits`**: 65 digits of magnitude at most 8 whose value is the scalar. -/
theorem signed_digits_spec (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize)
    (a : P256.Fn) (hk : ReprS k a) :
    mul.signed_digits k ⦃ d => (∀ j < 65, DigitOk (dAt d j)) ∧ digitSum d 65 = (a.val : Int) ⦄ := by
  unfold mul.signed_digits
  step with to_canonicalS k a hk as ⟨v, hv⟩
  rw [zero_digit_eq, bind_ok]
  step with signed_digits_loop_spec v (Array.repeat 65#usize zd) 0#u64 0#usize (by simp) (by simp)
    (by simp) (by simp [digitSum]) as ⟨digits, carry, hc, hok, hsum⟩
  rw [false_eq, bind_ok, windows_eq, bind_ok]
  step as ⟨d, hd⟩
  have hdat : ∀ j, dAt d j = if j = 64 then { magnitude := carry, negative := 0#u64 }
      else dAt digits j := by
    intro j; unfold dAt; rw [hd, Array.set_val_eq]; exact dAt_set digits 64#usize _ j (by simp)
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hdat]
    split
    · exact ⟨show carry.val ≤ 8 by omega, Or.inl rfl⟩
    · exact hok j (by omega)
  · rw [digitSum_succ, digitSum, hdat, ite_eq_left rfl]
    have hv' : (_root_.ecc_field.val v % 16^64 : Nat) = a.val := by
      rw [hv, Nat.mod_eq_of_lt (lt_trans a.isLt n_lt)]
    have h64 : ∑ w ∈ Finset.range 64, sdv (dAt d w) * 16^w = digitSum digits 64 := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.mem_range] at hw
      rw [hdat, ite_eq_right (by omega)]
    rw [h64]
    unfold sdv
    simp only [show (0#u64 : Std.U64).val = 0 from rfl, ite_true]
    rw [hsum, hv']

/-- **`mul_base` is the specification's `k G`.** -/
theorem mul_base_spec (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : P256.Fn)
    (hk : ReprS k a) :
    mul.mul_base k ⦃ r => PointRepr r (P256.curve.smul a.val P256.curve.g) ⦄ := by
  unfold mul.mul_base
  step with signed_digits_spec k a hk as ⟨digits, hok, hsum⟩
  step with identity_spec as ⟨pp, hpp⟩
  step with add_rows_spec pp 0 ⟨_, hpp, onC_inf, by rw [ι_inf]; exact (zero_zsmul _).symm⟩ digits
    hok 1#usize (by simp) as ⟨odd, R0, hR0, hR0c, hR0ι⟩
  step with double_window_spec odd _ ⟨R0, hR0, hR0c, hR0ι⟩ as ⟨pp1, R1, hR1, hR1c, hR1ι⟩
  apply spec_mono (add_rows_spec pp1 _ ⟨R1, hR1, hR1c, hR1ι⟩ digits hok 0#usize (by simp))
  rintro r ⟨R, hR, hRc, hRι⟩
  have : R = P256.curve.smul a.val P256.curve.g := by
    apply ι_inj hRc (onC_smul onC_g _)
    rw [hRι, ι_smul onC_g, ← natCast_zsmul, ← hsum, ← rowSums_eq]
    congr 1
    simp
  rwa [← this]

end ecc_p256
