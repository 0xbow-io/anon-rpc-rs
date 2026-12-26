/-
`src/vartime/mul.rs`'s windows and width-`w` non-adjacent forms: the digits of a scalar below
`2^384`, odd and below `2^(w − 1)` in magnitude, sum to it with weights `2^i`.
-/
import EccP384.Proofs.Vartime.Table

open Aeneas Aeneas.Std Result WP

namespace ecc_p384.vartime

open ecc_p384.vartime.base

set_option exponentiation.threshold 1024

/-! ## Windows -/

/-- A window of `w ≤ 64` bits at `s < 64` of `N = A + 2^64 B + 2^128 C`, from limbs `A` and `B`. -/
theorem window_eq (A B C s w : Nat) (hA : A < 2 ^ 64) (hB : B < 2 ^ 64) (hs : s < 64)
    (hw : w ≤ 64) :
    (A >>> s ||| (B <<< (64 - s)) % 2 ^ 64) % 2 ^ w =
      ((A + 2 ^ 64 * B + 2 ^ 128 * C) / 2 ^ s) % 2 ^ w := by
  have hN : A + 2 ^ 64 * B + 2 ^ 128 * C = 2 ^ 64 * (2 ^ 64 * C + B) + A := by ring
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hN,
    Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_mul_add _ hA]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and]
    by_cases h1 : i + s < 64
    · rw [ite_eq_left h1]
      have : ¬ (i ≥ 64 - s) := by omega
      simp [this, Nat.add_comm s i]
    · rw [ite_eq_right h1, Nat.testBit_two_pow_mul_add _ hB, ite_eq_left (by omega),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hA (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp only [Bool.false_or]
      rw [show i - (64 - s) = i + s - 64 by omega]
      simp [show i < 64 by omega, show i ≥ 64 - s by omega]
  · simp [hi]

/-- The integer of six limbs above limb `l`: limb `l`, limb `l + 1` (zero past the top) and the
rest. -/
theorem limbs_above (value : Array Std.U64 6#usize) (l : Nat) (hl : l < 6) :
    ∃ C, _root_.ecc_field.val value / 2 ^ (64 * l) =
      (value.val.getD l 0#u64).val + 2 ^ 64 * (value.val.getD (l + 1) 0#u64).val + 2 ^ 128 * C := by
  have hv := _root_.ecc_field.val_six value
  have h0 := _root_.ecc_field.u64_lt (value.val.getD 0 0#u64)
  have h1 := _root_.ecc_field.u64_lt (value.val.getD 1 0#u64)
  have h2 := _root_.ecc_field.u64_lt (value.val.getD 2 0#u64)
  have h3 := _root_.ecc_field.u64_lt (value.val.getD 3 0#u64)
  have h4 := _root_.ecc_field.u64_lt (value.val.getD 4 0#u64)
  have h6 : value.val.getD 6 0#u64 = 0#u64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]; rfl
  have hz : (0#u64 : Std.U64).val = 0 := rfl
  interval_cases l
  · exact ⟨(value.val.getD 2 0#u64).val + 2 ^ 64 * (value.val.getD 3 0#u64).val
        + 2 ^ 128 * (value.val.getD 4 0#u64).val + 2 ^ 192 * (value.val.getD 5 0#u64).val,
      by simp only [Nat.mul_zero, pow_zero, Nat.div_one, hv]; ring⟩
  · refine ⟨(value.val.getD 3 0#u64).val + 2 ^ 64 * (value.val.getD 4 0#u64).val
        + 2 ^ 128 * (value.val.getD 5 0#u64).val, ?_⟩
    rw [hv]
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h0 ⊢
    omega
  · refine ⟨(value.val.getD 4 0#u64).val + 2 ^ 64 * (value.val.getD 5 0#u64).val, ?_⟩
    rw [hv]
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h0 h1 ⊢
    omega
  · refine ⟨(value.val.getD 5 0#u64).val, ?_⟩
    rw [hv]
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 ⊢
    omega
  · refine ⟨0, ?_⟩
    rw [hv]
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 ⊢
    omega
  · refine ⟨0, ?_⟩
    rw [hv, h6, hz]
    simp only [Nat.reducePow, Nat.reduceMul] at h0 h1 h2 h3 h4 ⊢
    omega

theorem bits_at_spec (value : Array Std.U64 6#usize) (pos : Std.Usize) (width : Std.U32)
    (hw : width.val ≤ 8) :
    mul.bits_at value pos width ⦃ r =>
      r.val = (_root_.ecc_field.val value / 2 ^ pos.val) % 2 ^ width.val ⦄ := by
  unfold mul.bits_at
  step as ⟨limb, hl⟩
  step as ⟨shift, hs⟩
  rw [_root_.ecc_p384.limbs_eq]
  split
  · rename_i hge
    rw [WP.spec_ok]
    have h384 : 384 ≤ pos.val := by scalar_tac
    have hlt := _root_.ecc_field.val_lt value
    have : _root_.ecc_field.val value / 2 ^ pos.val = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by simpa using h384)))
    rw [this]; simp
  · rename_i hlt
    have hl4 : limb.val < 6 := by scalar_tac
    have hs64 : shift.val < 64 := by rw [hs]; omega
    have hpos : pos.val = 64 * limb.val + shift.val := by rw [hl, hs]; omega
    step as ⟨A, hA⟩
    step as ⟨window, hwin, _⟩
    have hAd : A.val = (value.val.getD limb.val 0#u64).val := by
      rw [hA, _root_.ecc_field.getElem_eq_getD]
    obtain ⟨C, hC⟩ := limbs_above value limb.val hl4
    have hAlt := _root_.ecc_field.u64_lt (value.val.getD limb.val 0#u64)
    have hBlt := _root_.ecc_field.u64_lt (value.val.getD (limb.val + 1) 0#u64)
    apply spec_bind (Pₘ := fun w1 : Std.U64 => w1.val =
      ((value.val.getD limb.val 0#u64).val >>> shift.val |||
        ((value.val.getD (limb.val + 1) 0#u64).val <<< (64 - shift.val)) % 2 ^ 64))
    · split
      · rename_i hs0
        have hs0' : shift.val ≠ 0 := by
          intro h; apply absurd hs0; simp [bne_iff_ne, ne_eq, UScalar.eq_equiv, h]
        step as ⟨l1, hl1⟩
        split
        · step as ⟨B, hB⟩
          step as ⟨t, ht⟩
          step as ⟨B', hB', _⟩
          rw [UScalar.val_or, hwin, hB', hAd, hB, ht, _root_.ecc_field.getElem_eq_getD,
            _root_.ecc_field.u64_size_eq, hl1]
        · rename_i hl1'
          have hl3 : limb.val + 1 = 6 := by
            have : ¬ l1.val < 6 := by
              intro h; apply hl1'; exact (UScalar.lt_equiv _ _).mpr (by simpa using h)
            rw [hl1] at this; omega
          have h4 : value.val.getD (limb.val + 1) 0#u64 = 0#u64 := by
            rw [hl3, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]; rfl
          rw [WP.spec_ok, hwin, hAd, h4]
          have : (0#u64 : Std.U64).val = 0 := rfl
          rw [this, Nat.zero_shiftLeft, Nat.zero_mod, Nat.or_zero]
      · rename_i hs0
        have hs0' : shift.val = 0 := by
          by_contra h; apply hs0; simpa [bne_iff_ne, ne_eq, UScalar.eq_equiv] using h
        rw [WP.spec_ok, hwin, hAd, hs0']
        simp only [Nat.shiftRight_zero, Nat.sub_zero, Nat.shiftLeft_eq, Nat.mul_mod_left,
          Nat.or_zero]
    · intro w1 hw1
      step as ⟨i1, hi1, _⟩
      have hi1' : i1.val = 2 ^ width.val := by
        have : 2 ^ width.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hw
        rw [hi1, Nat.shiftLeft_eq, Nat.one_mul, _root_.ecc_field.u64_size_eq]
        exact Nat.mod_eq_of_lt (by omega)
      have : 1 ≤ i1.val := by rw [hi1']; exact Nat.one_le_two_pow
      step as ⟨i2, hi2⟩
      rw [UScalar.val_and, hi2, hi1', Nat.and_two_pow_sub_one_eq_mod, hw1,
        window_eq _ _ C _ _ hAlt hBlt hs64 (by omega), ← hC, Nat.div_div_eq_div_mul, ← pow_add,
        ← hpos]

/-! ## Digits -/

/-- Digit `i` of a digit array, zero past its end. -/
def dig (d : Array Std.I8 385#usize) (i : Nat) : Int := (d.val.getD i 0#i8).val

/-- The integer the digits stand for: `Σ dᵢ 2^i`. -/
def digSum (d : Array Std.I8 385#usize) : Int := ∑ i ∈ Finset.range 385, dig d i * 2 ^ i

/-- Width-`w` digits: each nonzero digit is odd and below `2^(w − 1)` in magnitude. -/
def DigOk (d : Array Std.I8 385#usize) (w : Nat) : Prop :=
  ∀ i, dig d i ≠ 0 → dig d i % 2 = 1 ∧ -(2 ^ (w - 1) : Int) < dig d i ∧ dig d i < 2 ^ (w - 1)

theorem dig_set (d : Array Std.I8 385#usize) (at' : Std.Usize) (x : Std.I8) (h : at'.val < 385)
    (i : Nat) : dig (d.set at' x) i = if i = at'.val then x.val else dig d i := by
  unfold dig
  rw [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hi : i = at'.val
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left (by simpa using h), ite_eq_left rfl]
    rfl
  · rw [ite_eq_right (Ne.symm hi), ite_eq_right hi]

theorem digSum_set (d : Array Std.I8 385#usize) (at' : Std.Usize) (x : Std.I8) (h : at'.val < 385)
    (h0 : dig d at'.val = 0) : digSum (d.set at' x) = digSum d + x.val * 2 ^ at'.val := by
  unfold digSum
  have hpt : ∀ i ∈ Finset.range 385, dig (d.set at' x) i * 2 ^ i =
      dig d i * 2 ^ i + (if at'.val = i then x.val * 2 ^ i else 0) := by
    intro i _
    rw [dig_set d at' x h]
    by_cases hi : i = at'.val
    · subst hi; simp [h0]
    · simp [hi, Ne.symm hi]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp [h]

theorem digSum_repeat : digSum (Array.repeat 385#usize 0#i8) = 0 := by
  unfold digSum dig
  apply Finset.sum_eq_zero
  intro i hi
  simp only [Array.repeat, List.getD_eq_getElem?_getD, Array.from_val, List.getElem?_replicate]
  split <;> simp

theorem dig_repeat (i : Nat) : dig (Array.repeat 385#usize 0#i8) i = 0 := by
  unfold dig
  simp only [Array.repeat, List.getD_eq_getElem?_getD, Array.from_val, List.getElem?_replicate]
  split <;> simp

/-- `x mod 2^(a + w)` from `x mod 2^a` and the window of `w` bits at `a`. -/
theorem mod_split (x a w : Nat) : x % 2 ^ (a + w) = x % 2 ^ a + 2 ^ a * ((x / 2 ^ a) % 2 ^ w) := by
  rw [pow_add, Nat.mod_mul]

/-- A set bit of a value below `2^384` is below bit 384. -/
theorem bit_below {x a : Nat} (hx : x < 2 ^ 384) (h : (x / 2 ^ a) % 2 = 1) : a < 384 := by
  by_contra hc
  have : x / 2 ^ a = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [this] at h
  simp at h

/-- A window reaching past bit 384 of a value below `2^384` is below `2^(w − 1)`. -/
theorem window_top {x a w : Nat} (hx : x < 2 ^ 384) (hw : 1 ≤ w) (h : 385 ≤ a + w) :
    (x / 2 ^ a) % 2 ^ w < 2 ^ (w - 1) := by
  apply lt_of_le_of_lt (Nat.mod_le _ _)
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))

theorem window_bit (x a w : Nat) (hw : 1 ≤ w) : ((x / 2 ^ a) % 2 ^ w) % 2 = (x / 2 ^ a) % 2 := by
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self 2 (by omega)

theorem digits_eq : mul.DIGITS = ok 385#usize := by
  have h : mul.DIGITS ⦃ r => r = 385#usize ⦄ := by
    unfold mul.DIGITS mul.SCALAR_BITS
    simp only [_root_.ecc_p384.limbs_eq]
    step as ⟨i, hi⟩
    step as ⟨r, hr⟩
    apply UScalar.eq_of_val_eq
    rw [hr, hi]; rfl
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

/-- The loop's invariant: the digits so far and the carry stand for the bits below `at`. -/
def NafInv (v : Nat) (w : Nat) (s : Array Std.I8 385#usize × Std.U64 × Std.Usize) : Prop :=
  s.2.2.val ≤ 385 + 8 ∧ s.2.1.val ≤ 1 ∧ (s.2.1.val = 1 → s.2.2.val ≤ 384) ∧
  digSum s.1 + s.2.1.val * 2 ^ s.2.2.val = ((v % 2 ^ s.2.2.val : Nat) : Int) ∧
  (∀ i, s.2.2.val ≤ i → dig s.1 i = 0) ∧ DigOk s.1 w

theorem naf_loop_spec (value : Array Std.U64 6#usize) (width : Std.U32) (full half : Std.U64)
    (hw2 : 2 ≤ width.val) (hw8 : width.val ≤ 8) (hfull : full.val = 2 ^ width.val)
    (hhalf : half.val = 2 ^ (width.val - 1)) (s : Array Std.I8 385#usize × Std.U64 × Std.Usize)
    (hs : NafInv (_root_.ecc_field.val value) width.val s) :
    mul.naf_loop value width full half s.1 s.2.1 s.2.2 ⦃ r => r.2.val = 0 ∧
      digSum r.1 = _root_.ecc_field.val value ∧ DigOk r.1 width.val ⦄ := by
  have hv := _root_.ecc_field.val_lt value
  simp only [show (64 * (6#usize : Std.Usize).val) = 384 by rfl] at hv
  set v := _root_.ecc_field.val value with hvdef
  unfold mul.naf_loop
  apply loop.spec_decr_nat
    (fun (s : Array Std.I8 385#usize × Std.U64 × Std.Usize) => 385 - s.2.2.val)
    (NafInv v width.val)
  · rintro ⟨d, c, pos⟩ ⟨hp, hc, hc1, hsum, hzero, hok⟩
    simp only at hp hc hc1 hsum hzero hok ⊢
    unfold mul.naf_loop.body
    rw [digits_eq, bind_ok]
    split
    · rename_i hlt
      have hp385 : pos.val < 385 := by scalar_tac
      have hmod1 := mod_split v pos.val 1
      step with bits_at_spec value pos 1#u32 (by simp) as ⟨b, hb⟩
      simp only [pow_one] at hb
      split
      · rename_i hbc
        have hbc' : b.val = c.val := by rw [hbc]
        step as ⟨p1, hp1⟩
        have hp1' : p1.val = pos.val + 1 := by scalar_tac
        simp only [NafInv]
        refine ⟨⟨by omega, hc, fun h => ?_, ?_, fun i hi => hzero i (by omega), hok⟩, by omega⟩
        · have : (v / 2 ^ pos.val) % 2 = 1 := by rw [← hb, hbc', h]
          have := bit_below hv this
          omega
        · rw [hp1', mod_split v pos.val 1, pow_one, ← hb, hbc']
          rw [Nat.cast_add, hsum.symm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
          ring
      · rename_i hbc
        have hbc' : b.val ≠ c.val := fun h => hbc (UScalar.eq_of_val_eq h)
        step with bits_at_spec value pos width hw8 as ⟨b2, hb2⟩
        -- the window's arithmetic, over `H = 2^(w − 1)`
        obtain ⟨H, hHdef⟩ : ∃ H, H = 2 ^ (width.val - 1) := ⟨_, rfl⟩
        have hF : 2 ^ width.val = 2 * H := by
          rw [hHdef, ← pow_succ']; congr 1; omega
        have hFi : (2 : Int) ^ width.val = 2 * (H : Int) := by exact_mod_cast hF
        have hH2 : 2 ≤ H := by
          rw [hHdef]
          exact (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ width.val - 1)).trans' (by norm_num)
        have hH128 : H ≤ 128 := by
          rw [hHdef]
          exact (Nat.pow_le_pow_right (by omega) (by omega : width.val - 1 ≤ 7)).trans (by norm_num)
        have hHe : H % 2 = 0 := by
          rw [hHdef, show width.val - 1 = (width.val - 2) + 1 by omega, pow_succ]; simp
        rw [← hHdef] at hhalf
        rw [hF] at hfull
        have hB : b2.val < 2 * H := by rw [hb2, ← hF]; exact Nat.mod_lt _ (by positivity)
        have hBbit : b2.val % 2 = b.val := by rw [hb2, hb, window_bit _ _ _ (by omega)]
        have hb1 : b.val ≤ 1 := by rw [hb]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
        step as ⟨win, hwin⟩
        have hodd : win.val % 2 = 1 := by omega
        apply spec_bind (Pₘ := fun r : Array Std.I8 385#usize × Std.U64 => ∃ x : Std.I8,
          r.1 = d.set pos x ∧ x.val + (r.2.val : Int) * 2 ^ width.val = win.val ∧
          ((r.2.val = 0 ∧ win.val < H) ∨ (r.2.val = 1 ∧ H ≤ win.val)))
        · split
          · rename_i hwh
            have hwh' : win.val < H := by rw [← hhalf]; scalar_tac
            step with UScalar.hcast_inBounds_spec .I8 win
              (by simp only [IScalar.max, IScalarTy.I8_numBits_eq]; omega) as ⟨x, hx⟩
            step as ⟨a, ha⟩
            exact ⟨x, ha, by rw [hx]; simp, Or.inl ⟨rfl, hwh'⟩⟩
          · rename_i hwh
            have hwh' : H ≤ win.val := by rw [← hhalf]; scalar_tac
            have hw2H : win.val ≤ 2 * H := by omega
            step with UScalar.hcast_inBounds_spec .I64 win
              (by simp only [IScalar.max, IScalarTy.I64_numBits_eq]; omega) as ⟨x3, hx3⟩
            step with UScalar.hcast_inBounds_spec .I64 full
              (by simp only [IScalar.max, IScalarTy.I64_numBits_eq]; omega) as ⟨x4, hx4⟩
            step as ⟨x5, hx5⟩
            have hx5' : x5.val = (win.val : Int) - 2 * (H : Int) := by
              rw [hx5, hx3, hx4, hfull]; push_cast; ring
            step with IScalar.cast_inBounds_spec .I8 x5
              (by simp only [IScalar.min, IScalar.max, IScalarTy.I8_numBits_eq, hx5']; omega)
              as ⟨x6, hx6⟩
            step as ⟨a, ha⟩
            refine ⟨x6, ha, ?_, Or.inr ⟨rfl, hwh'⟩⟩
            rw [hx6, hx5', hFi]
            simp
        · rintro ⟨d1, c1⟩ ⟨x, hd1, hx, hcase⟩
          simp only at hd1 hx hcase ⊢
          rw [hFi] at hx
          step with UScalar.cast_inBounds_spec .Usize width (by scalar_tac) as ⟨wu, hwu⟩
          step as ⟨p1, hp1⟩
          have hp1' : p1.val = pos.val + width.val := by scalar_tac
          have hc1v : c1.val ≤ 1 := by omega
          have hW : win.val ≤ 2 * H := by omega
          have hxl : (x.val : Int) = win.val - c1.val * (2 * H) := by linarith
          have hxodd : x.val % 2 = 1 := by
            rcases hcase with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] at hxl <;> push_cast at hxl <;> omega
          have hxb : -(2 ^ (width.val - 1) : Int) < x.val ∧ x.val < 2 ^ (width.val - 1) := by
            have : ((2 : Int) ^ (width.val - 1)) = (H : Int) := by rw [hHdef]; push_cast; rfl
            rw [this]
            rcases hcase with ⟨h0, hl⟩ | ⟨h0, hl⟩ <;> rw [h0] at hxl <;> push_cast at hxl <;> omega
          simp only [NafInv]
          refine ⟨⟨by omega, hc1v, fun h => ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩, by omega⟩
          · have hhw : H ≤ win.val := by
              rcases hcase with ⟨h0, _⟩ | ⟨_, h1⟩
              · omega
              · exact h1
            by_contra hc
            have ht := window_top hv (by omega : 1 ≤ width.val) (by omega : 385 ≤ pos.val + width.val)
            rw [← hb2, ← hHdef] at ht
            omega
          · rw [hd1, digSum_set d pos x hp385 (hzero pos.val le_rfl), hp1', mod_split, Nat.cast_add,
              ← hsum, ← hb2, pow_add, hFi, hxl]
            have : (win.val : Int) = c.val + b2.val := by rw [hwin]; push_cast; ring
            rw [this]
            push_cast
            ring
          · rw [hd1, dig_set d pos x hp385, ite_eq_right (by omega)]
            exact hzero i (by omega)
          · rw [hd1, dig_set d pos x hp385] at hi ⊢
            by_cases hip : i = pos.val
            · rw [ite_eq_left hip] at hi ⊢
              exact ⟨hxodd, hxb⟩
            · rw [ite_eq_right hip] at hi ⊢
              exact hok i hi
    · rw [WP.spec_ok]
      have hp385 : 385 ≤ pos.val := by scalar_tac
      have hc0 : c.val = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
        · exact h
        · have := hc1 h; omega
      refine ⟨hc0, ?_, hok⟩
      rw [hc0, Nat.mod_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))]
        at hsum
      simpa using hsum
  · exact hs

/-- **`naf` is a width-`w` non-adjacent form of the scalar**: digits odd and below `2^(w − 1)` in
magnitude, summing to the scalar. -/
theorem naf_spec (value : Array Std.U64 6#usize) (width : Std.U32) (hw2 : 2 ≤ width.val)
    (hw8 : width.val ≤ 8) :
    mul.naf value width ⦃ d => digSum d = _root_.ecc_field.val value ∧ DigOk d width.val ⦄ := by
  unfold mul.naf
  have h2 : width ≥ 2#u32 := (UScalar.le_equiv _ _).mpr (by simpa using hw2)
  have h8 : width ≤ mul.MAX_WIDTH := by
    rw [show mul.MAX_WIDTH = 8#u32 by unfold mul.MAX_WIDTH; rfl]
    exact (UScalar.le_equiv _ _).mpr (by simpa using hw8)
  simp only [massert, h2, h8, ↓reduceIte, bind_ok]
  step as ⟨full, hfull, _⟩
  have hfull' : full.val = 2 ^ width.val := by
    have : 2 ^ width.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hw8
    rw [hfull, Nat.shiftLeft_eq, Nat.one_mul, _root_.ecc_field.u64_size_eq]
    exact Nat.mod_eq_of_lt (by omega)
  step as ⟨half, hhalf, _⟩
  have hhalf' : half.val = 2 ^ (width.val - 1) := by
    rw [hhalf, hfull', Nat.shiftRight_eq_div_pow, show width.val = (width.val - 1) + 1 by omega,
      pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_sub_cancel]
  step with naf_loop_spec value width full half hw2 hw8 hfull' hhalf'
    (Array.repeat 385#usize 0#i8, 0#u64, 0#usize)
    ⟨by simp, by simp, by simp, by simp [digSum_repeat], fun i _ => dig_repeat i,
      fun i h => absurd (dig_repeat i) h⟩
  split
  · rw [bind_ok, WP.spec_ok]
    exact ⟨digits1_post1, digits1_post2⟩
  · rename_i hne
    exact absurd (UScalar.eq_of_val_eq (by rw [digits1_post]; rfl)) hne

end ecc_p384.vartime