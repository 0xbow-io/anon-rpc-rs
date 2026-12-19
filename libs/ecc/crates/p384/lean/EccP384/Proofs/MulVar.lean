/-
`src/mul.rs`'s variable-base multiplication against the specification's `smul`.

`variable_digits` writes the canonical scalar `k` as 77 signed base-32 digits `d_w ∈ [−16, 16]`
with `Σ d_w 32^w = k`. `multiples` holds `P, 2P, …, 16P`, and `mul_variable` runs Horner's rule
from the top digit: five doublings, then the table entry for the next digit. The sums are taken
in Mathlib's group of points (`Curve.ι`), where they are integer multiples of `P`, so nothing here
depends on the order of `P`.
-/
import EccP384.Proofs.MulBase

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP384.Curve

namespace ecc_p384

/-! ## Lists -/

theorem getD_set_eq {α : Type} (l : List α) (w j : Nat) (d b : α) (hw : w < l.length) :
    (l.set w d).getD j b = if j = w then d else l.getD j b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · rename_i h; subst h; simp [hw]
  · rename_i h; rw [if_neg (Ne.symm h)]

theorem getElem?_set_if {α : Type} (l : List α) (w j : Nat) (d : α) (hw : w < l.length) :
    (l.set w d)[j]? = if j = w then some d else l[j]? := by
  by_cases h : j = w
  · subst h; rw [if_pos rfl, List.getElem?_set_self hw]
  · rw [if_neg h, List.getElem?_set_ne (Ne.symm h)]

theorem list_getElem_getD {α : Type} (l : List α) (i : Nat) (h : i < l.length) (b : α) :
    l[i] = l.getD i b := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem get_of_some {α : Type} {l : List α} {i : Nat} {h : i < l.length} {e : α}
    (he : l[i]? = some e) : l[i] = e := by
  rw [List.getElem?_eq_getElem h] at he; exact Option.some.inj he

/-! ## Constants -/

theorem variable_bits_eq : mul.VARIABLE_BITS = 5#usize := by unfold mul.VARIABLE_BITS; rfl

theorem variable_entries_eq : mul.VARIABLE_ENTRIES = ok 16#usize := by
  have h : mul.VARIABLE_ENTRIES ⦃ r => r = 16#usize ⦄ := by
    unfold mul.VARIABLE_ENTRIES
    rw [variable_bits_eq]
    step as ⟨i, hi⟩
    step as ⟨r, hr, _⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> omega
    apply UScalar.eq_of_val_eq
    have h16 : (16#usize : Std.Usize).val = 16 := by simp
    rw [h16, hr, hi, Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

theorem variable_windows_eq : mul.VARIABLE_WINDOWS = ok 77#usize := by
  have h : mul.VARIABLE_WINDOWS ⦃ r => r = 77#usize ⦄ := by
    unfold mul.VARIABLE_WINDOWS field.LIMBS
    rw [variable_bits_eq]
    step as ⟨i, hi⟩
    unfold core.num.Usize.div_ceil
    apply spec_mono (UScalar.div_ceil.spec_bounds i 5#usize (by simp))
    rintro z ⟨h1, h2⟩
    apply UScalar.eq_of_val_eq
    have hi' : i.val = 384 := by scalar_tac
    have h5 : (5#usize : Std.Usize).val = 5 := by simp
    rw [hi', h5] at h1 h2
    have : z.val = 77 := by omega
    rw [this]; simp
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

/-! ## Five-bit windows -/

theorem window_digit (E q r k : Nat) (hr : r + k ≤ 64) :
    (E / 2^(64*q) % 2^64) / 2^r % 2^k = E / 2^(64*q + r) % 2^k := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
      (by rw [show 2^64 = 2^r * 2^k * 2^(64 - r - k) by
            rw [← pow_add, ← pow_add]; congr 1; omega]
          exact Dvd.intro _ rfl),
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

/-- A window that straddles two limbs: the low limb's top bits, then the next limb's low bits. -/
theorem window_cross (E' s : Nat) (hs1 : 59 < s) (hs2 : s < 64) :
    ((E' % 2^64) / 2^s ||| (E' / 2^64 % 2^64 * 2^(64 - s)) % 2^64) % 2^5 = E' / 2^s % 2^5 := by
  have hA : (E' % 2^64) / 2^s < 2^(64 - s) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 64 - s + s = 64 by omega]
    exact Nat.mod_lt _ (by positivity)
  have key : ∀ C, (E' % 2^64) / 2^s ||| C * 2^(64 - s) = 2^(64 - s) * C + (E' % 2^64) / 2^s := by
    intro C; rw [Nat.or_comm, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hA]
  rw [Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega))),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by norm_num : 5 ≤ 64)),
    show (2:Nat)^5 = 2^(5 - (64 - s)) * 2^(64 - s) by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right, key]
  interval_cases s <;> simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] <;> omega

theorem variable_window_of_spec (value : Array Std.U64 6#usize)
    (hv : _root_.ecc_field.val value < 2^384) (w : Std.Usize) (hw : w.val < 77) :
    mul.variable_window_of value w
      ⦃ r => r.val = _root_.ecc_field.val value / 32^w.val % 32 ⦄ := by
  unfold mul.variable_window_of
  rw [variable_bits_eq]
  step as ⟨bit, hbit⟩
  step as ⟨q, hq⟩
  step as ⟨s, hs⟩
  have hq6 : q.val < 6 := by scalar_tac
  have hs64 : s.val < 64 := by scalar_tac
  have hqs : 64 * q.val + s.val = 5 * w.val := by scalar_tac
  step as ⟨l, hl⟩
  step as ⟨t, ht⟩
  step as ⟨i1, hi1⟩
  have hl' : l.val = _root_.ecc_field.val value / 2^(64*q.val) % 2^64 := by
    rw [hl, _root_.ecc_field.getElem_eq_getD]
    exact (_root_.ecc_field.limbSum_limb _ _ _ hq6).symm
  have htarget : _root_.ecc_field.val value / 32^w.val
      = _root_.ecc_field.val value / 2^(64*q.val) / 2^s.val := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, hqs, pow_mul]; norm_num
  rw [htarget]
  apply spec_bind (Pₘ := fun b : Std.U64 =>
    b.val % 32 = _root_.ecc_field.val value / 2^(64*q.val) / 2^s.val % 32)
  · split
    · rename_i hgt
      step as ⟨q1, hq1⟩
      unfold field.LIMBS
      split
      · rename_i hlt
        step as ⟨n, hn⟩
        step as ⟨u, hu⟩
        step as ⟨v, hv1, _⟩
        have hn' : n.val = _root_.ecc_field.val value / 2^(64*q.val) / 2^64 % 2^64 := by
          rw [hn, _root_.ecc_field.getElem_eq_getD, Nat.div_div_eq_div_mul, ← pow_add,
            show 64 * q.val + 64 = 64 * q1.val by scalar_tac]
          exact (_root_.ecc_field.limbSum_limb _ _ _ (by scalar_tac)).symm
        have hU : U64.size = 2^64 := by rw [U64.size_def, U64.numBits_def]; rfl
        rw [UScalar.val_or, ht, hv1, hU, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, hl', hn', hu,
          show (32 : Nat) = 2^5 from rfl]
        exact window_cross _ _ (by scalar_tac) hs64
      · rename_i hge
        rw [WP.spec_ok]
        have hq5 : q.val = 5 := by scalar_tac
        have hlt : _root_.ecc_field.val value / 2^(64*q.val) < 2^64 := by
          rw [hq5, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          have : (2:Nat)^(64 + 64*5) = 2^384 := by norm_num
          rw [this]; exact hv
        rw [ht, Nat.shiftRight_eq_div_pow, hl', Nat.mod_eq_of_lt hlt]
    · rename_i hle
      rw [WP.spec_ok, ht, Nat.shiftRight_eq_div_pow, hl', show (32 : Nat) = 2^5 from rfl,
        window_digit _ _ _ _ (by scalar_tac), Nat.div_div_eq_div_mul, ← pow_add]
  · intro b hb
    rw [variable_entries_eq, bind_ok]
    step as ⟨c, hc⟩
    have hcv : c.val = 16 := by
      rw [hc]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp)
    step as ⟨c2, hc2⟩
    step as ⟨c3, hc3⟩
    rw [UScalar.val_and, show c3.val = 2^5 - 1 by scalar_tac,
      Nat.and_two_pow_sub_one_eq_mod]
    exact hb

/-! ## Signed base-32 digits -/

/-- A digit `variable_digits` can produce: magnitude at most 16, and a mask for the sign. -/
def DigitOkV (d : mul.SignedDigit) : Prop :=
  d.magnitude.val ≤ 16 ∧ _root_.ecc_field.IsMask d.negative

/-- Digit `w` of an array of 77 digits. -/
def dAtV (digits : Array mul.SignedDigit 77#usize) (w : Nat) : mul.SignedDigit :=
  digits.val.getD w zd

/-- `Σ_{w < n} d_w 32^w`. -/
def digitSumV (digits : Array mul.SignedDigit 77#usize) (n : Nat) : Int :=
  ∑ w ∈ Finset.range n, sdv (dAtV digits w) * 32^w

theorem digitSumV_succ (digits : Array mul.SignedDigit 77#usize) (n : Nat) :
    digitSumV digits (n + 1) = digitSumV digits n + sdv (dAtV digits n) * 32^n := by
  unfold digitSumV; rw [Finset.sum_range_succ]

theorem variable_digits_loop_spec (value : Array Std.U64 6#usize)
    (hv : _root_.ecc_field.val value < 2^384)
    (digits : Array mul.SignedDigit 77#usize) (carry : Std.U64) (w : Std.Usize)
    (hw : w.val ≤ 76) (hc : carry.val ≤ 1) (hok : ∀ j < w.val, DigitOkV (dAtV digits j))
    (hsum : digitSumV digits w.val + carry.val * 32^w.val
      = (_root_.ecc_field.val value % 32^w.val : Nat)) :
    mul.variable_digits_loop value digits carry w ⦃ r => r.2.val ≤ 1 ∧
      (∀ j < 76, DigitOkV (dAtV r.1 j)) ∧
      digitSumV r.1 76 + r.2.val * 32^76 = (_root_.ecc_field.val value % 32^76 : Nat) ⦄ := by
  unfold mul.variable_digits_loop
  apply loop.spec_decr_nat
    (fun (x : Array mul.SignedDigit 77#usize × Std.U64 × Std.Usize) => 76 - x.2.2.val)
    (fun x => x.2.2.val ≤ 76 ∧ x.2.1.val ≤ 1 ∧ (∀ j < x.2.2.val, DigitOkV (dAtV x.1 j)) ∧
      digitSumV x.1 x.2.2.val + x.2.1.val * 32^x.2.2.val
        = (_root_.ecc_field.val value % 32^x.2.2.val : Nat))
  · rintro ⟨digits, carry, w⟩ ⟨hw, hc, hok, hsum⟩
    simp only at hw hc hok hsum ⊢
    unfold mul.variable_digits_loop.body
    step as ⟨w1, hw1⟩
    rw [variable_windows_eq, variable_bits_eq]
    simp only [bind_ok]
    split
    · rename_i hlt
      step with variable_window_of_spec value hv w (by omega) as ⟨win, hwin⟩
      have hwin32 : win.val < 32 := by rw [hwin]; exact Nat.mod_lt _ (by norm_num)
      step as ⟨u, hu⟩
      step as ⟨u16, hu16⟩
      step as ⟨c1, hc1⟩
      have hc1v : c1.val = (u.val + 16) / 32 := by
        rw [hc1, Nat.shiftRight_eq_div_pow, hu16]
      step with from_eq_spec c1 1#u64 as ⟨neg, hneg, hnegi⟩
      unfold _root_.ct_choice.choice.Choice.mask
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step with complement_spec neg hneg as ⟨cn, hcn, hcni⟩
      step as ⟨i8, hi8⟩
      step as ⟨mag, hmagv⟩
      have hmageq : mag = (neg &&& i5) ||| (cn &&& u) :=
        UScalar.eq_of_val_eq (by rw [hmagv, UScalar.val_or, UScalar.val_or, hi6, hi8])
      subst hmageq
      step as ⟨a, ha⟩
      have hu32 : u.val ≤ 32 := by omega
      have hc1le : c1.val ≤ 1 := by rw [hc1v]; omega
      have hnegc : neg.val ≠ 0 ↔ 16 ≤ u.val := by
        rw [hnegi]
        constructor
        · intro h; have := congrArg UScalar.val h; simp at this; omega
        · intro h; exact UScalar.eq_of_val_eq (by simp; omega)
      have hmag : ((neg &&& i5) ||| (cn &&& u)).val
          = if neg.val = 0 then u.val else 32 - u.val := by
        rw [UScalar.val_or, mask_and _ _ hneg, mask_and _ _ hcn]
        by_cases h0 : neg.val = 0
        · have : cn.val ≠ 0 := fun h => (hcni.mp h) h0
          rw [if_pos h0, if_pos h0, if_neg this, Nat.zero_or]
        · have : cn.val = 0 := hcni.mpr h0
          rw [if_neg h0, if_neg h0, if_pos this, Nat.or_zero, hi5]
      have hdok : DigitOkV { magnitude := (neg &&& i5) ||| (cn &&& u), negative := neg } := by
        refine ⟨?_, hneg⟩
        simp only
        rw [hmag]
        split
        · rename_i h0
          have : u.val < 16 := by by_contra hc'; exact (hnegc.mpr (by omega)) h0
          omega
        · rename_i h0
          have := hnegc.mp h0
          omega
      have hsdv : sdv { magnitude := (neg &&& i5) ||| (cn &&& u), negative := neg }
          = (u.val : Int) - 32 * c1.val := by
        unfold sdv
        simp only
        rw [hmag]
        by_cases h0 : neg.val = 0
        · have : u.val < 16 := by by_contra hc'; exact (hnegc.mpr (by omega)) h0
          have : c1.val = 0 := by rw [hc1v]; omega
          rw [if_pos h0, if_pos h0, this]; simp
        · have h16 := hnegc.mp h0
          have : c1.val = 1 := by rw [hc1v]; omega
          rw [if_neg h0, if_neg h0, this]; push_cast [show u.val ≤ 32 from hu32]; ring
      have hav : a.val = digits.val.set w.val
          { magnitude := (neg &&& i5) ||| (cn &&& u), negative := neg } := by
        rw [ha, Array.set_val_eq]
      have hda : ∀ j, dAtV a j = if j = w.val then
          { magnitude := (neg &&& i5) ||| (cn &&& u), negative := neg } else dAtV digits j := by
        intro j; unfold dAtV; rw [hav]
        exact getD_set_eq _ _ _ _ _ (by rw [Array.length_eq]; scalar_tac)
      have hw1v : w1.val = w.val + 1 := by omega
      refine ⟨by scalar_tac, hc1le, fun j hj => ?_, ?_, by scalar_tac⟩
      · rw [hda]
        split
        · exact hdok
        · exact hok j (by omega)
      · rw [hw1v, digitSumV_succ]
        have hlow : digitSumV a w.val = digitSumV digits w.val := by
          unfold digitSumV
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hda, if_neg (by omega)]
        have hmod : _root_.ecc_field.val value % 32^(w.val + 1)
            = _root_.ecc_field.val value % 32^w.val + 32^w.val * win.val := by
          rw [pow_succ, Nat.mod_mul, hwin]
        have huz : (u.val : Int) = win.val + carry.val := by exact_mod_cast hu
        rw [hlow, hda, if_pos rfl, hsdv, hmod, Nat.cast_add, ← hsum, Nat.cast_mul, huz]
        push_cast
        ring
    · rename_i hge
      rw [WP.spec_ok]
      have : w.val = 76 := by scalar_tac
      rw [this] at hok hsum
      exact ⟨hc, hok, hsum⟩
  · exact ⟨hw, hc, hok, hsum⟩

theorem n_lt384 : P384.n < 2^384 := by decide +kernel

theorem lt77 : 76 < (77#usize : Std.Usize).val := by simp


set_option exponentiation.threshold 512 in
/-- **`variable_digits`**: 77 digits of magnitude at most 16 whose value is the scalar. -/
theorem variable_digits_spec (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize)
    (a : P384.Fn) (hk : ReprS k a) :
    mul.variable_digits k
      ⦃ d => (∀ j < 77, DigitOkV (dAtV d j)) ∧ digitSumV d 77 = (a.val : Int) ⦄ := by
  unfold mul.variable_digits
  step with to_canonicalS k a hk as ⟨v, hv⟩
  have hv384 : _root_.ecc_field.val v < 2^384 := by rw [hv]; exact lt_trans a.isLt n_lt384
  rw [zero_digit_eq, bind_ok]
  step with variable_digits_loop_spec v hv384 (Array.repeat 77#usize zd) 0#u64 0#usize
    (by simp) (by simp) (by simp) (by simp [digitSumV]) as ⟨digits, carry, hc, hok, hsum⟩
  rw [variable_windows_eq, bind_ok]
  step as ⟨i1, hi1⟩
  step with variable_window_of_spec v hv384 i1 (by scalar_tac) as ⟨top, htop⟩
  have hE : _root_.ecc_field.val v / 32^76 < 16 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have h384 : (2:Nat)^384 = 16 * 32^76 := by
      rw [show (32:Nat) = 2^5 from rfl, ← pow_mul, show (16:Nat) = 2^4 from rfl, ← pow_add]
    rw [← h384]; exact hv384
  have htop' : top.val = _root_.ecc_field.val v / 32^76 := by
    rw [htop, show i1.val = 76 by scalar_tac]; exact Nat.mod_eq_of_lt (by omega)
  step as ⟨m, hm⟩
  rw [false_eq, bind_ok]
  step as ⟨i4, hi4⟩
  step as ⟨d, hd⟩
  have hdat : ∀ j, dAtV d j = if j = 76 then { magnitude := m, negative := 0#u64 }
      else dAtV digits j := by
    intro j; unfold dAtV; rw [hd, Array.set_val_eq, show i4.val = 76 by rw [hi4]]
    exact getD_set_eq _ _ _ _ _ (by rw [Array.length_eq]; exact lt77)
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hdat]
    split
    · exact ⟨show m.val ≤ 16 by omega, Or.inl rfl⟩
    · exact hok j (by omega)
  · rw [digitSumV_succ, hdat, if_pos rfl]
    have h76 : digitSumV d 76 = digitSumV digits 76 := by
      unfold digitSumV
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hdat, if_neg (by omega)]
    rw [h76]
    unfold sdv
    simp only [show (0#u64 : Std.U64).val = 0 from rfl, ite_true]
    rw [hm, htop', ← hv]
    have h1 := congrArg (Nat.cast (R := Int)) (Nat.mod_add_div (_root_.ecc_field.val v) (32^76))
    push_cast at h1 hsum ⊢
    linarith

/-! ## Multiples of the base -/

/-- `r` stands for a point on the curve that is `z P` in the group. -/
abbrev MultP (P : Point P384.curve.F) (r : point.ProjectivePoint) (z : Int) : Prop :=
  ∃ R, PointRepr r R ∧ OnC R ∧ ι R = z • ι P

/-- Entry `j` of the table stands for `(j + 1) P`. -/
def TabOk (P : Point P384.curve.F) (t : Array point.ProjectivePoint 16#usize) : Prop :=
  ∀ j < 16, ∃ e, t.val[j]? = some e ∧ MultP P e ((j + 1 : Nat) : Int)

theorem multiples_loop_spec (base : point.ProjectivePoint) (P : Point P384.curve.F)
    (hb : PointRepr base P) (hP : OnC P) (t : Array point.ProjectivePoint 16#usize)
    (m : Std.Usize) (hm2 : 2 ≤ m.val) (hm : m.val ≤ 17)
    (ht : ∀ j < 16, ∃ e, t.val[j]? = some e ∧
      MultP P e ((if j + 1 < m.val then j + 1 else 1 : Nat) : Int)) :
    mul.multiples_loop base t m ⦃ r => TabOk P r ⦄ := by
  unfold mul.multiples_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.ProjectivePoint 16#usize × Std.Usize) => 17 - s.2.val)
    (fun s => 2 ≤ s.2.val ∧ s.2.val ≤ 17 ∧ ∀ j < 16, ∃ e, s.1.val[j]? = some e ∧
      MultP P e ((if j + 1 < s.2.val then j + 1 else 1 : Nat) : Int))
  · rintro ⟨t, m⟩ ⟨hm2, hm, ht⟩
    simp only at hm2 hm ht ⊢
    unfold mul.multiples_loop.body
    rw [variable_entries_eq, bind_ok]
    split
    · rename_i hle
      step as ⟨i1, hi1⟩
      apply spec_bind (Pₘ := fun pp => MultP P pp (m.val : Int))
      · split
        · rename_i heven
          have hev : m.val % 2 = 0 := by
            have := congrArg UScalar.val heven; simp at this; omega
          step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          step as ⟨pp1, hpp1⟩
          obtain ⟨e, he, R, hR, hRc, hRι⟩ := ht i3.val (by scalar_tac)
          have hpe : pp1 = e := by rw [hpp1]; exact get_of_some he
          subst hpe
          apply spec_mono (double_spec hR hRc)
          intro r hr
          refine ⟨_, hr, onCurve_add hRc hRc, ?_⟩
          have hi3v : i3.val + 1 = m.val / 2 := by scalar_tac
          rw [ι_add hRc hRc, hRι, if_pos (by omega), ← add_zsmul]
          congr 1; push_cast; omega
        · rename_i hodd
          have hod : m.val % 2 = 1 := by
            have : i1.val ≠ 0 := fun h => hodd (UScalar.eq_of_val_eq (by simp [h]))
            omega
          step as ⟨i2, hi2⟩
          step as ⟨pp1, hpp1⟩
          obtain ⟨e, he, R, hR, hRc, hRι⟩ := ht i2.val (by scalar_tac)
          have hpe : pp1 = e := by rw [hpp1]; exact get_of_some he
          subst hpe
          apply spec_mono (add_spec hR hb hRc hP)
          intro r hr
          refine ⟨_, hr, onCurve_add hRc hP, ?_⟩
          have h := add_zsmul (ι P) ((if i2.val + 1 < m.val then i2.val + 1 else 1 : Nat) : Int) 1
          rw [one_zsmul] at h
          rw [ι_add hRc hP, hRι, ← h, if_pos (by omega)]
          congr 1; push_cast; omega
      · intro pp hpp
        step as ⟨i2, hi2⟩
        step as ⟨a, ha⟩
        step as ⟨m1, hm1⟩
        have hav : a.val = t.val.set i2.val pp := by rw [ha, Array.set_val_eq]
        refine ⟨by scalar_tac, by scalar_tac, fun j hj => ?_, by scalar_tac⟩
        rw [hav, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac)]
        by_cases hj2 : j = i2.val
        · rw [if_pos hj2]
          refine ⟨pp, rfl, ?_⟩
          have : (if j + 1 < m1.val then j + 1 else 1 : Nat) = m.val := by
            split_ifs <;> omega
          rw [this]; exact hpp
        · rw [if_neg hj2]
          obtain ⟨e, he, hme⟩ := ht j hj
          refine ⟨e, he, ?_⟩
          have : (if j + 1 < m1.val then j + 1 else 1 : Nat)
              = (if j + 1 < m.val then j + 1 else 1 : Nat) := by
            split_ifs <;> omega
          rw [this]; exact hme
    · rename_i hgt
      rw [WP.spec_ok]
      have h17 : m.val = 17 := by scalar_tac
      intro j hj
      obtain ⟨e, he, hme⟩ := ht j hj
      refine ⟨e, he, ?_⟩
      rwa [if_pos (by omega)] at hme
  · exact ⟨hm2, hm, ht⟩

/-- **`multiples`**: entry `j` stands for `(j + 1) P`. -/
theorem multiples_spec (base : point.ProjectivePoint) (P : Point P384.curve.F)
    (hb : PointRepr base P) (hP : OnC P) :
    mul.multiples base ⦃ t => TabOk P t ⦄ := by
  unfold mul.multiples
  have h2 : (2#usize : Std.Usize).val = 2 := by simp
  apply multiples_loop_spec base P hb hP _ 2#usize (by omega) (by omega)
  intro j hj
  refine ⟨base, ?_, P, hb, hP, ?_⟩
  · rw [Array.repeat_val, List.getElem?_replicate, if_pos (by simpa using hj)]
  · have : (if j + 1 < (2#usize : Std.Usize).val then j + 1 else 1 : Nat) = 1 := by
      rw [h2]; split <;> omega
    rw [this]; simp

/-! ## Table lookup -/

theorem lookup_loop_spec (P : Point P384.curve.F) (table : Array point.ProjectivePoint 16#usize)
    (ht : TabOk P table) (digit : mul.SignedDigit) (hm : digit.magnitude.val ≤ 16)
    (out : point.ProjectivePoint) (idx : Std.Usize) (hidx : idx.val ≤ 16)
    (hout : MultP P out
      ((if digit.magnitude.val ≤ idx.val then digit.magnitude.val else 0 : Nat) : Int)) :
    mul.lookup_loop table digit out idx
      ⦃ r => r.1 = digit ∧ MultP P r.2 (digit.magnitude.val : Int) ⦄ := by
  unfold mul.lookup_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 16 - s.2.val)
    (fun s => s.2.val ≤ 16 ∧ MultP P s.1
      ((if digit.magnitude.val ≤ s.2.val then digit.magnitude.val else 0 : Nat) : Int))
  · rintro ⟨out, idx⟩ ⟨hidx, R, hR, hRc, hRι⟩
    simp only at hidx hR hRc hRι ⊢
    unfold mul.lookup_loop.body
    rw [variable_entries_eq, bind_ok]
    split
    · rename_i hlt
      step as ⟨c, hc⟩
      have hcv : c.val = idx.val := by
        rw [hc]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; scalar_tac)
      step as ⟨c1, hc1⟩
      step with from_eq_spec c1 digit.magnitude as ⟨hit, hhit, hhiti⟩
      step as ⟨pp, hpp⟩
      obtain ⟨e, he, Q, hQ, hQc, hQι⟩ := ht idx.val (by scalar_tac)
      have hpe : pp = e := by rw [hpp]; exact get_of_some he
      subst hpe
      step with select_spec hR hQ hit hhit as ⟨o1, ho1⟩
      step as ⟨idx1, hidx1⟩
      have hiff : hit.val ≠ 0 ↔ idx.val + 1 = digit.magnitude.val := by
        rw [hhiti]; constructor
        · intro h; have := congrArg UScalar.val h; omega
        · intro h; exact UScalar.eq_of_val_eq (by omega)
      refine ⟨by scalar_tac, ⟨_, ho1, ?_, ?_⟩, by scalar_tac⟩
      · split
        · exact hRc
        · exact hQc
      · by_cases h0 : hit.val = 0
        · have hne : idx.val + 1 ≠ digit.magnitude.val := fun h => (hiff.mpr h) h0
          have hv : (if digit.magnitude.val ≤ idx1.val then digit.magnitude.val else 0 : Nat)
              = (if digit.magnitude.val ≤ idx.val then digit.magnitude.val else 0 : Nat) := by
            split_ifs <;> omega
          rw [if_pos h0, hRι, hv]
        · have heq := hiff.mp h0
          have hv : (if digit.magnitude.val ≤ idx1.val then digit.magnitude.val else 0 : Nat)
              = idx.val + 1 := by
            split_ifs <;> omega
          rw [if_neg h0, hQι, hv]
    · rw [WP.spec_ok]
      have : idx.val = 16 := by scalar_tac
      refine ⟨rfl, R, hR, hRc, ?_⟩
      rw [hRι, if_pos (by omega)]
  · exact ⟨hidx, hout⟩

/-- **`lookup`** stands for `d P` for a digit `d` of magnitude at most 16. -/
theorem lookup_spec (P : Point P384.curve.F) (table : Array point.ProjectivePoint 16#usize)
    (ht : TabOk P table) (d : mul.SignedDigit) (hd : DigitOkV d) :
    mul.lookup table d ⦃ r => MultP P r (sdv d) ⦄ := by
  unfold mul.lookup
  step with identity_spec as ⟨o, ho⟩
  have h0 : MultP P o
      ((if d.magnitude.val ≤ (0#usize : Std.Usize).val then d.magnitude.val else 0 : Nat) : Int) := by
    refine ⟨_, ho, onC_inf, ?_⟩
    rw [ι_inf]
    have : (if d.magnitude.val ≤ (0#usize : Std.Usize).val then d.magnitude.val else 0 : Nat)
        = 0 := by
      have hz : (0#usize : Std.Usize).val = 0 := by simp
      rw [hz]; split <;> omega
    rw [this]; simp
  step with lookup_loop_spec P table ht d hd.1 o 0#usize (by simp) h0
    as ⟨d1, o1, hd1, R, hR, hRc, hRι⟩
  rw [hd1]
  apply spec_mono (negate_if_spec hR d.negative hd.2)
  intro r hr
  refine ⟨_, hr, ?_, ?_⟩
  · split
    · exact hRc
    · exact onCurve_neg hRc
  · unfold sdv
    by_cases h0 : d.negative.val = 0
    · rw [if_pos h0, if_pos h0, hRι]
    · rw [if_neg h0, if_neg h0, ι_neg hRc, hRι, neg_zsmul]

/-! ## The ladder -/

theorem double_variable_window_spec (P : Point P384.curve.F) (acc : point.ProjectivePoint)
    (z : Int) (hacc : MultP P acc z) :
    mul.double_variable_window acc ⦃ r => MultP P r (32 * z) ⦄ := by
  unfold mul.double_variable_window mul.double_variable_window_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 5 - s.2.val)
    (fun s => s.2.val ≤ 5 ∧ MultP P s.1 (2^s.2.val * z))
  · rintro ⟨out, k⟩ ⟨hk, R, hR, hRc, hRι⟩
    simp only at hk hR hRc hRι ⊢
    unfold mul.double_variable_window_loop.body
    rw [variable_bits_eq]
    split
    · step with double_spec hR hRc as ⟨o1, ho1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by scalar_tac, ⟨_, ho1, onCurve_add hRc hRc, ?_⟩, by scalar_tac⟩
      rw [ι_add hRc hRc, hRι, ← add_zsmul, show k1.val = k.val + 1 by scalar_tac, pow_succ]
      congr 1; ring
    · rw [WP.spec_ok]
      have : k.val = 5 := by scalar_tac
      rw [this] at hRι
      exact ⟨R, hR, hRc, by rw [hRι]; norm_num⟩
  · obtain ⟨R, hR, hRc, hRι⟩ := hacc
    exact ⟨by simp, R, hR, hRc, by simp [hRι]⟩

/-- Horner's rule from digit `w` up: `Σ_{t < 77 - w} d_{w + t} 32^t`. -/
def hornerV (digits : Array mul.SignedDigit 77#usize) (w : Nat) : Int :=
  ∑ t ∈ Finset.range (77 - w), sdv (dAtV digits (w + t)) * 32^t

theorem hornerV_step (digits : Array mul.SignedDigit 77#usize) (w : Nat) (hw : 1 ≤ w)
    (hw' : w ≤ 76) :
    hornerV digits (w - 1) = 32 * hornerV digits w + sdv (dAtV digits (w - 1)) := by
  unfold hornerV
  rw [show 77 - (w - 1) = (77 - w) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  simp only [show w - 1 + 0 = w - 1 by omega, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [show w - 1 + (t + 1) = w + t by omega, pow_succ]
  ring

theorem hornerV_zero (digits : Array mul.SignedDigit 77#usize) :
    hornerV digits 0 = digitSumV digits 77 := by
  unfold hornerV digitSumV; simp

theorem hornerV_top (digits : Array mul.SignedDigit 77#usize) :
    hornerV digits 76 = sdv (dAtV digits 76) := by
  simp [hornerV]

/-- **`mul_variable` is the specification's `k P`** for any point `P` on the curve. -/
theorem mul_variable_spec (base : point.ProjectivePoint) (P : Point P384.curve.F)
    (hb : PointRepr base P) (hP : OnC P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 6#usize) (a : P384.Fn) (hk : ReprS k a) :
    mul.mul_variable base k ⦃ r => PointRepr r (P384.curve.smul a.val P) ⦄ := by
  unfold mul.mul_variable
  step with multiples_spec base P hb hP as ⟨table, ht⟩
  step with variable_digits_spec k a hk as ⟨digits, hok, hsum⟩
  rw [variable_windows_eq, bind_ok]
  step as ⟨i1, hi1⟩
  step as ⟨sd, hsd⟩
  have hsd' : sd = dAtV digits 76 := by
    rw [hsd]; unfold dAtV
    rw [list_getElem_getD _ _ _ zd, show i1.val = 76 by scalar_tac]
  step with lookup_spec P table ht sd (by rw [hsd']; exact hok 76 (by norm_num))
    as ⟨acc, R0, hR0, hR0c, hR0ι⟩
  step as ⟨w, hw⟩
  have hfin : ∀ r, MultP P r (hornerV digits 0) → PointRepr r (P384.curve.smul a.val P) := by
    rintro r ⟨R, hR, hRc, hRι⟩
    have : R = P384.curve.smul a.val P := by
      apply ι_inj hRc (onC_smul hP _)
      rw [hRι, ι_smul hP, hornerV_zero, hsum, natCast_zsmul]
    rwa [← this]
  unfold mul.mul_variable_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => s.2.val)
    (fun s => s.2.val ≤ 76 ∧ MultP P s.1 (hornerV digits s.2.val))
  · rintro ⟨acc, w⟩ ⟨hw, hacc⟩
    simp only at hw hacc ⊢
    unfold mul.mul_variable_loop.body
    split
    · step as ⟨w1, hw1⟩
      step with double_variable_window_spec P acc _ hacc as ⟨acc1, R1, hR1, hR1c, hR1ι⟩
      step as ⟨sd, hsd⟩
      have hsd' : sd = dAtV digits w1.val := by
        rw [hsd]; unfold dAtV; exact list_getElem_getD _ _ _ zd
      step with lookup_spec P table ht sd (by rw [hsd']; exact hok _ (by scalar_tac))
        as ⟨pp, Q, hQ, hQc, hQι⟩
      step with add_spec hR1 hQ hR1c hQc as ⟨acc2, hacc2⟩
      refine ⟨by scalar_tac, ⟨_, hacc2, onCurve_add hR1c hQc, ?_⟩, by scalar_tac⟩
      rw [ι_add hR1c hQc, hR1ι, hQι, ← add_zsmul, hsd', show w1.val = w.val - 1 by scalar_tac,
        hornerV_step digits w.val (by scalar_tac) hw]
    · rw [WP.spec_ok]
      have : w.val = 0 := by scalar_tac
      rw [this] at hacc
      exact hfin _ hacc
  · refine ⟨by scalar_tac, ?_⟩
    rw [show w.val = 76 by scalar_tac, hornerV_top, ← hsd']
    exact ⟨R0, hR0, hR0c, hR0ι⟩

end ecc_p384
