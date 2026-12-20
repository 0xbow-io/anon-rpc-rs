/-
The signed base-32 digits of `src/mul.rs`'s variable-base multiplication: `glv_digits` writes a
half below `2^128` as 26 digits of magnitude at most 16 whose weighted sum is the half.
-/
import EccK256.Proofs.Split
import EccK256.Proofs.MulBase

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Curve

set_option exponentiation.threshold 600

namespace ecc_k256

theorem getElem?_set_if {α : Type} (l : List α) (w j : Nat) (d : α) (hw : w < l.length) :
    (l.set w d)[j]? = if j = w then some d else l[j]? := by
  by_cases h : j = w
  · subst h; rw [ite_eq_left rfl, List.getElem?_set_self hw]
  · rw [ite_eq_right h, List.getElem?_set_ne (Ne.symm h)]

theorem get_of_some {α : Type} {l : List α} {i : Nat} {h : i < l.length} {e : α}
    (he : l[i]? = some e) : l[i] = e := by
  rw [List.getElem?_eq_getElem h] at he; exact Option.some.inj he

theorem glv_window_bits_eq : mul.GLV_WINDOW_BITS = 5#usize := by
  unfold mul.GLV_WINDOW_BITS; rfl

theorem glv_digits_eq : mul.GLV_DIGITS = 26#usize := by unfold mul.GLV_DIGITS; rfl

/-- The magnitude a signed digit in base 32 can have. -/
def DigitOk32 (d : mul.SignedDigit) : Prop :=
  d.magnitude.val ≤ 16 ∧ _root_.ecc_field.IsMask d.negative

/-- Digit `w`. -/
def gAt (digits : Array mul.SignedDigit 26#usize) (w : Nat) : mul.SignedDigit :=
  digits.val.getD w zd

/-- `Σ_{w < n} d_w 32^w`. -/
def gSum (digits : Array mul.SignedDigit 26#usize) (n : Nat) : Int :=
  ∑ w ∈ Finset.range n, sdv (gAt digits w) * 32^w

theorem gSum_succ (digits : Array mul.SignedDigit 26#usize) (n : Nat) :
    gSum digits (n + 1) = gSum digits n + sdv (gAt digits n) * 32^n := by
  unfold gSum; rw [Finset.sum_range_succ]

theorem sdv_bound {d : mul.SignedDigit} (h : DigitOk32 d) : -16 ≤ sdv d ∧ sdv d ≤ 16 := by
  have := h.1
  unfold sdv
  split <;> omega

theorem gSum_lower (digits : Array mul.SignedDigit 26#usize) (n : Nat)
    (hok : ∀ j < n, DigitOk32 (gAt digits j)) : -16 * (32^n - 1) ≤ 31 * gSum digits n := by
  induction n with
  | zero => simp [gSum]
  | succ n ih =>
    have h1 := ih (fun j hj => hok j (by omega))
    have h2 := (sdv_bound (hok n (by omega))).1
    have h3 : (0 : Int) < 32^n := by positivity
    rw [gSum_succ, pow_succ]
    nlinarith

/-- Five bits that start at bit `s` of one limb and may run into the next. -/
theorem window_bits (E s : Nat) (hs : s < 64) :
    ((E % 2^64) / 2^s ||| (if 64 < s + 5 then (E / 2^64 % 2^64) * 2^(64 - s) % 2^64 else 0)) % 2^5 =
      E / 2^s % 32 := by
  split
  · have h : s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 := by omega
    have key (k : Nat) (hk : k ≤ 64) (lo : Nat) (hlo : lo < 2^k) :
        lo ||| (E / 2^64 % 2^64) * 2^k % 2^64 = 2^k * (E / 2^64 % 2^64 % 2^(64 - k)) + lo := by
      rw [show (2:Nat)^64 = 2^(64-k) * 2^k by rw [← pow_add]; congr 1; omega,
        Nat.mul_mod_mul_right, Nat.or_comm, mul_comm _ (2^k),
        Nat.two_pow_add_eq_or_of_lt hlo]
    rcases h with rfl | rfl | rfl | rfl <;>
      rw [key _ (by norm_num) _ (by omega)] <;> norm_num <;> omega
  · rw [Nat.or_zero]
    rw [show (E % 2^64) / 2^s % 2^5 = E / 2^s % 2^5 by
      have h1 := Nat.mod_mul_right_div_self (E % 2^64) (2^s) (2^5)
      have h2 := Nat.mod_mul_right_div_self E (2^s) (2^5)
      rw [← h1, ← h2, Nat.mod_mod_of_dvd _ (by
        rw [show (2:Nat)^64 = 2^s * 2^5 * 2^(64 - s - 5) by
          rw [← pow_add, ← pow_add]; congr 1; omega]
        exact Dvd.intro _ rfl)]]
    rfl

/-- `glv_window_of` reads the five bits from bit `5 w`. -/
theorem glv_window_of_spec (value : Array Std.U64 4#usize) (bit : Std.Usize)
    (hb : bit.val ≤ 125) :
    mul.glv_window_of value bit ⦃ r => r.val = _root_.ecc_field.val value / 2^bit.val % 32 ⦄ := by
  unfold mul.glv_window_of
  rw [glv_window_bits_eq]
  step as ⟨q, hq⟩
  step as ⟨s, hs⟩
  have hq2 : q.val < 2 := by scalar_tac
  have hs64 : s.val < 64 := by scalar_tac
  have hbs : bit.val = 64 * q.val + s.val := by scalar_tac
  step as ⟨l, hl⟩
  have hl' : l.val = _root_.ecc_field.val value / 2^(64*q.val) % 2^64 := by
    rw [hl, _root_.ecc_field.getElem_eq_getD]
    exact (_root_.ecc_field.limbSum_limb _ _ _ (show q.val < 4 by omega)).symm
  step as ⟨lo, hlo⟩
  step as ⟨i1, hi1⟩
  have hhigh : (if i1 > 64#usize then do
      let i2 ← q + 1#usize
      let i3 ← Array.index_usize value i2
      let i4 ← 64#usize - s
      i3 <<< i4
    else ok 0#u64) ⦃ h => h.val = if 64 < s.val + 5 then
      (_root_.ecc_field.val value / 2^(64*(q.val+1)) % 2^64) * 2^(64 - s.val) % 2^64 else 0 ⦄ := by
    have h64 : (64#usize : Std.Usize).val = 64 := by simp
    split
    · rename_i h
      rw [gt_iff_lt, UScalar.lt_equiv, h64] at h
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨r, hr⟩
      have h3 : i3.val = _root_.ecc_field.val value / 2^(64*(q.val+1)) % 2^64 := by
        rw [hi3, _root_.ecc_field.getElem_eq_getD, hi2]
        exact (_root_.ecc_field.limbSum_limb _ _ _ (show q.val + 1 < 4 by omega)).symm
      have h4 : i4.val = 64 - s.val := by omega
      rw [ite_eq_left (by omega), hr, h3, h4, Nat.shiftLeft_eq, Arith.u64_size]
    · rename_i h
      rw [gt_iff_lt, UScalar.lt_equiv, h64] at h
      rw [WP.spec_ok, ite_eq_right (by omega)]
      rfl
  step with hhigh as ⟨hi, hhi⟩
  step as ⟨om, hom⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have h31 : i4.val = 2^5 - 1 := by
    rw [hi4, hi3, Arith.u64_size]; rfl
  rw [UScalar.val_and, hom, UScalar.val_or, h31, Nat.and_two_pow_sub_one_eq_mod, hlo,
    Nat.shiftRight_eq_div_pow, hl', hhi, hbs, show 64 * (q.val + 1) = 64 * q.val + 64 by ring,
    pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact window_bits _ _ hs64

/-- One digit: the bits plus the carry in, less 32 for a carry out. -/
theorem glv_digits_loop_spec (value : Array Std.U64 4#usize)
    (digits : Array mul.SignedDigit 26#usize) :
    mul.glv_digits_loop value digits 0#u64 0#usize ⦃ r => (∀ j < 26, DigitOk32 (gAt r j)) ∧
      ∃ carry : Nat, gSum r 26 + carry * 32^26 = (_root_.ecc_field.val value % 32^26 : Nat) ⦄ := by
  unfold mul.glv_digits_loop
  apply loop.spec_decr_nat
    (fun (x : Array mul.SignedDigit 26#usize × Std.U64 × Std.Usize) => 26 - x.2.2.val)
    (fun x => x.2.2.val ≤ 26 ∧ x.2.1.val ≤ 1 ∧ (∀ j < x.2.2.val, DigitOk32 (gAt x.1 j)) ∧
      gSum x.1 x.2.2.val + x.2.1.val * 32^x.2.2.val
        = (_root_.ecc_field.val value % 32^x.2.2.val : Nat))
  · rintro ⟨digits, carry, w⟩ ⟨hw, hc, hok, hsum⟩
    simp only at hw hc hok hsum ⊢
    unfold mul.glv_digits_loop.body
    rw [glv_window_bits_eq, glv_digits_eq]
    split
    · have hw26 : w.val < 26 := by scalar_tac
      step as ⟨bit, hbit⟩
      step with glv_window_of_spec value bit (by scalar_tac) as ⟨win, hwin⟩
      have hwin32 : win.val < 32 := by rw [hwin]; exact Nat.mod_lt _ (by norm_num)
      have hwin' : win.val = _root_.ecc_field.val value / 32^w.val % 32 := by
        rw [hwin, show (32:Nat) = 2^5 from rfl, ← pow_mul,
          hbit]
      step as ⟨u, hu⟩
      step as ⟨u8, hu8⟩
      step as ⟨c1, hc1⟩
      have hc1v : c1.val = (u.val + 16) / 32 := by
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
      have hu32 : u.val ≤ 32 := by omega
      have hc1le : c1.val ≤ 1 := by rw [hc1v]; omega
      have hnegc : neg.val ≠ 0 ↔ 16 ≤ u.val := by
        rw [hnegi]
        constructor
        · intro h; have := congrArg UScalar.val h; simp at this; omega
        · intro h; exact UScalar.eq_of_val_eq (by simp; omega)
      have hmag : ((neg &&& i4) ||| (cn &&& u)).val = if neg.val = 0 then u.val else 32 - u.val := by
        rw [UScalar.val_or, _root_.ecc_field.mask_and _ _ hneg, _root_.ecc_field.mask_and _ _ hcn]
        by_cases h0 : neg.val = 0
        · have : cn.val ≠ 0 := fun h => (hcni.mp h) h0
          rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right this, Nat.zero_or]
        · have : cn.val = 0 := hcni.mpr h0
          rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left this, Nat.or_zero, hi4]
      have hdok : DigitOk32 { magnitude := (neg &&& i4) ||| (cn &&& u), negative := neg } := by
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
      have hsdv : sdv { magnitude := (neg &&& i4) ||| (cn &&& u), negative := neg }
          = (u.val : Int) - 32 * c1.val := by
        unfold sdv
        simp only
        rw [hmag]
        by_cases h0 : neg.val = 0
        · have : u.val < 16 := by by_contra hc'; exact (hnegc.mpr (by omega)) h0
          have : c1.val = 0 := by rw [hc1v]; omega
          rw [ite_eq_left h0, ite_eq_left h0, this]; simp
        · have h8 := hnegc.mp h0
          have : c1.val = 1 := by rw [hc1v]; omega
          rw [ite_eq_right h0, ite_eq_right h0, this]; push_cast [show u.val ≤ 32 from hu32]; ring
      have hda : ∀ j, gAt a j = if j = w.val then
          { magnitude := (neg &&& i4) ||| (cn &&& u), negative := neg } else gAt digits j := by
        intro j
        unfold gAt
        rw [ha, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          getElem?_set_if _ _ _ _ (by simp; omega)]
        split <;> rfl
      have hw1v : w1.val = w.val + 1 := by omega
      refine ⟨by omega, hc1le, fun j hj => ?_, ?_, by omega⟩
      · rw [hda]
        split
        · exact hdok
        · exact hok j (by omega)
      · rw [hw1v, gSum_succ]
        have hlow : gSum a w.val = gSum digits w.val := by
          unfold gSum
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [hda, ite_eq_right (by omega)]
        have hmod : _root_.ecc_field.val value % 32^(w.val + 1)
            = _root_.ecc_field.val value % 32^w.val + 32^w.val * win.val := by
          rw [pow_succ, Nat.mod_mul, hwin']
        have huz : (u.val : Int) = win.val + carry.val := by exact_mod_cast hu
        rw [hlow, hda, ite_eq_left rfl, hsdv, hmod, Nat.cast_add, ← hsum, Nat.cast_mul, huz]
        push_cast
        ring
    · rw [WP.spec_ok]
      have : w.val = 26 := by scalar_tac
      rw [this] at hok hsum
      exact ⟨hok, carry.val, hsum⟩
  · exact ⟨by simp, by simp, by simp, by simp [gSum]⟩

/-- **`glv_digits`**: 26 digits of magnitude at most 16 whose value is the half. -/
theorem glv_digits_spec (value : Array Std.U64 4#usize)
    (hv : _root_.ecc_field.val value < 2^128) :
    mul.glv_digits value ⦃ d => (∀ j < 26, DigitOk32 (gAt d j)) ∧
      gSum d 26 = (_root_.ecc_field.val value : Int) ⦄ := by
  unfold mul.glv_digits
  rw [zero_digit_eq, bind_ok]
  apply spec_mono (glv_digits_loop_spec value _)
  rintro d ⟨hok, carry, hsum⟩
  refine ⟨hok, ?_⟩
  have hl := gSum_lower d 26 hok
  rw [Nat.mod_eq_of_lt (lt_trans hv (by norm_num))] at hsum
  have h0 : carry = 0 := by
    by_contra h
    have h1 : (1 : Int) ≤ carry := by omega
    norm_num at hl hsum
    omega
  rw [h0] at hsum
  simpa using hsum

end ecc_k256
