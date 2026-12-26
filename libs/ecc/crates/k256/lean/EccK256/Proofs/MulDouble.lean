/-
`src/mul.rs`'s double-base multiplication `u₁ G + u₂ Q` for public inputs against the
specification's `smul` and `add`: verification and key recovery.

Both scalars are split by the endomorphism, and the four halves' non-adjacent forms run through
one chain of doublings (Straus's interleaving). `non_adjacent_form` gives 129 digits that are zero
or odd with a bounded magnitude and sum to the half; `G`'s digits index a table of its odd
multiples held affine, `Q`'s a table built per call.
-/
import EccK256.Proofs.MulVar

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccK256.Group EccK256.Curve

set_option exponentiation.threshold 600

namespace ecc_k256

theorem getD_setI (l : List Std.I8) (i k : Nat) (x : Std.I8) (hi : i < l.length) :
    (l.set i x).getD k 0#i8 = if k = i then x else l.getD k 0#i8 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, getElem?_set_if _ _ _ _ hi]
  split <;> rfl

/-! ## The non-adjacent form -/

/-- Digit `j` of a non-adjacent form. -/
def nafD (naf : Array Std.I8 129#usize) (j : Nat) : ℤ := (naf.val.getD j 0#i8).val

/-- The value of a non-adjacent form. -/
def nsum (naf : Array Std.I8 129#usize) : ℤ := ∑ j ∈ Finset.range 129, nafD naf j * 2 ^ j

/-- Each digit is zero or odd and below `2^(w-1)` in magnitude. -/
def NafDigits (w : Nat) (naf : Array Std.I8 129#usize) : Prop :=
  ∀ j < 129, nafD naf j = 0 ∨ ((nafD naf j).natAbs % 2 = 1 ∧ (nafD naf j).natAbs < 2 ^ (w - 1))

/-- The state of `non_adjacent_form`'s loop at `pos`: the digits below `pos` plus the
carry and the bits from `pos` up make `K`. -/
def NafInv (K w : Nat) (naf : Array Std.I8 129#usize) (carry pos : Nat) : Prop :=
  carry ≤ 1 ∧ (carry = 1 → pos ≤ 128) ∧ pos ≤ 128 + w ∧
    nsum naf + 2 ^ pos * (((K / 2 ^ pos : Nat) : ℤ) + carry) = K ∧
    (∀ j < 129, pos ≤ j → nafD naf j = 0) ∧ NafDigits w naf

theorem nsum_set (naf naf' : Array Std.I8 129#usize) (pos : Nat) (hp : pos < 129) (x : Std.I8)
    (h0 : nafD naf pos = 0) (h' : naf'.val = naf.val.set pos x) :
    nsum naf' = nsum naf + x.val * 2 ^ pos := by
  unfold nsum nafD
  rw [h']
  have hl : pos < naf.val.length := by rw [naf.property]; exact hp
  have e : ∀ j ∈ Finset.range 129,
      ((naf.val.set pos x).getD j 0#i8).val * (2 : ℤ) ^ j =
        (naf.val.getD j 0#i8).val * 2 ^ j + if j = pos then x.val * 2 ^ pos else 0 := by
    intro j _
    rw [getD_setI _ _ _ _ hl]
    by_cases hj : j = pos
    · subst hj; unfold nafD at h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), h0]
      ring
    · simp [hj]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hp]

theorem window_testBits (K pos w x : Nat) (hx : ∀ n < w, x.testBit n = K.testBit (pos + n)) :
    x &&& (2 ^ w - 1) = K / 2 ^ pos % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hn : n < w
  · simp [hn, hx n hn, Nat.add_comm]
  · simp [hn]

theorem pos_bound (K pos m : Nat) (hK : K < 2 ^ 128) (h : 2 ^ m ≤ K / 2 ^ pos) : pos + m < 128 := by
  have : 2 ^ (pos + m) ≤ K := by
    rw [pow_add]
    calc 2 ^ pos * 2 ^ m ≤ 2 ^ pos * (K / 2 ^ pos) := Nat.mul_le_mul_left _ h
      _ ≤ K := Nat.mul_div_le K _
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt this hK)

theorem naf_loop_spec (K : Nat) (hK : K < 2 ^ 128) (width : Std.U32) (hw2 : 2 ≤ width.val)
    (hw8 : width.val ≤ 8) (limbs : Array Std.U64 4#usize)
    (hl : ∀ j < 4, (limbs.val.getD j 0#u64).val = K / 2 ^ (64 * j) % 2 ^ 64)
    (mask half : Std.U64) (hm : mask.val = 2 ^ width.val - 1) (hh : half.val = 2 ^ (width.val - 1))
    (naf : Array Std.I8 129#usize) (carry : Std.U64) (pos : Std.Usize)
    (h : NafInv K width.val naf carry.val pos.val) :
    mul.non_adjacent_form_loop limbs width mask half naf carry pos ⦃ r =>
      nsum r = K ∧ NafDigits width.val r ⦄ := by
  unfold mul.non_adjacent_form_loop
  apply loop.spec_decr_nat
    (fun (x : Array Std.I8 129#usize × Std.U64 × Std.Usize) => 137 - x.2.2.val)
    (fun x => NafInv K width.val x.1 x.2.1.val x.2.2.val)
  · rintro ⟨naf, carry, pos⟩ ⟨hc1, hc255, hpw, hsum, hzero, hdig⟩
    simp only at hc1 hc255 hpw hsum hzero hdig ⊢
    unfold mul.non_adjacent_form_loop.body
    split
    · have hp : pos.val < 129 := by unfold mul.NAF_DIGITS at *; scalar_tac
      step as ⟨limb, hlimb⟩
      step as ⟨bit, hbit⟩
      step as ⟨i1, hi1⟩
      have hwv : i1.val = width.val := by
        rw [hi1, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
      have hlim : limb.val < 3 := by omega
      have hpos : pos.val = 64 * limb.val + bit.val := by omega
      have hL : ∀ (j : Std.Usize) (hj : j.val < 4), ∀ n,
          (limbs.val[j.val]'(by rw [limbs.property]; exact hj)).val.testBit n =
            (decide (n < 64) && K.testBit (64 * j.val + n)) := by
        intro j hj n
        rw [← List.getD_eq_getElem (d := 0#u64), hl j.val hj, Nat.testBit_mod_two_pow,
          Nat.testBit_div_two_pow, Nat.add_comm n]
      step as ⟨i1', hi1'⟩
      apply WP.spec_bind (Pₘ := fun bits : Std.U64 =>
        bits.val &&& (2 ^ width.val - 1) = K / 2 ^ pos.val % 2 ^ width.val)
      · split
        · rename_i hle
          have h64 : i1'.val ≤ 64 := hle
          step as ⟨i2, hi2⟩
          step as ⟨r, hr⟩
          apply window_testBits
          intro n hn
          rw [hr, Nat.testBit_shiftRight, hi2, hL limb (by omega), hpos]
          have : bit.val + n < 64 := by omega
          simp only [this, decide_true, Bool.true_and]
          congr 1; ring
        · rename_i hle
          have h64 : 64 < i1'.val := Nat.lt_of_not_le hle
          step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          step as ⟨i6, hi6⟩
          step as ⟨i7, hi7⟩
          apply window_testBits
          intro n hn
          rw [UScalar.val_or, Nat.testBit_or, hi3, Nat.testBit_shiftRight, hi2, hL limb (by omega),
            hi7, Arith.u64_size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hi5, hL i4 (by omega),
            hi6, hi4]
          have hbw : 64 < bit.val + width.val := by omega
          rw [Bool.eq_iff_iff]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          by_cases hb : bit.val + n < 64
          · rw [show 64 * limb.val + (bit.val + n) = pos.val + n by omega]
            generalize K.testBit (pos.val + n) = T
            cases T <;> simp <;> omega
          · rw [show 64 * (limb.val + 1) + (n - (64 - bit.val)) = pos.val + n by omega]
            generalize K.testBit (pos.val + n) = T
            cases T <;> simp <;> omega
      intro bits hbits
      have hwin : (bits &&& mask).val = K / 2 ^ pos.val % 2 ^ width.val := by
        rw [UScalar.val_and, hm, hbits]
      have hwl : K / 2 ^ pos.val % 2 ^ width.val < 2 ^ width.val := Nat.mod_lt _ (by positivity)
      have hw256 : 2 ^ width.val ≤ 256 := by
        calc 2 ^ width.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hw8
          _ = 256 := by norm_num
      step as ⟨wm, hwm⟩
      step as ⟨window, hwindow⟩
      step as ⟨odd, hodd⟩
      rw [hwm, hwin] at hwindow
      have hq := Nat.div_add_mod (K / 2 ^ pos.val) (2 ^ width.val)
      have hdiv : K / 2 ^ (pos.val + width.val) = K / 2 ^ pos.val / 2 ^ width.val := by
        rw [pow_add, Nat.div_div_eq_div_mul]
      generalize hQ : K / 2 ^ pos.val = q at hsum hwindow hwl hq hdiv
      have hodd' : odd.val = window.val % 2 := by
        rw [hodd, UScalar.val_and, show (1#u64).val = 2 ^ 1 - 1 by rfl,
          Nat.and_two_pow_sub_one_eq_mod, pow_one]
      have hm2 : (q % 2 ^ width.val) % 2 = q % 2 :=
        Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
      have hq2 := Nat.div_add_mod q 2
      split
      · rename_i heven
        have he : window.val % 2 = 0 := by rw [← hodd', heven]; rfl
        have hqc : q % 2 = carry.val := by omega
        step as ⟨p1, hp1⟩
        refine ⟨⟨hc1, ?_, by omega, ?_, fun j hj hpj => hzero j hj (by omega), hdig⟩, by omega⟩
        · intro hc
          have := pos_bound K pos.val 0 hK (by rw [hQ]; omega)
          omega
        · have hd2 : K / 2 ^ (pos.val + 1) = q / 2 := by
            rw [pow_succ, ← Nat.div_div_eq_div_mul, hQ]
          rw [hp1, hd2]
          have e : (q : ℤ) = 2 * ((q / 2 : Nat) : ℤ) + carry.val := by
            rw [← hqc]; exact_mod_cast hq2.symm
          linear_combination hsum - 2 ^ pos.val * e
      · rename_i hodd0
        have ho : window.val % 2 = 1 := by
          have : odd.val ≠ 0 := fun h0 => hodd0 (UScalar.eq_of_val_eq (by rw [h0]; rfl))
          omega
        have hc0 : nafD naf pos.val = 0 := hzero pos.val hp (le_refl _)
        have hhalf2 : 2 ^ width.val = 2 * 2 ^ (width.val - 1) := by
          rw [← pow_succ']; congr 1; omega
        have he2 : 2 ^ (width.val - 1) % 2 = 0 := by
          rw [show width.val - 1 = (width.val - 2) + 1 by omega, pow_succ]; simp
        have hqZ : (2 : ℤ) ^ width.val * ((q / 2 ^ width.val : Nat) : ℤ) +
            ((q % 2 ^ width.val : Nat) : ℤ) = q := by exact_mod_cast hq
        have hwZ : (window.val : ℤ) = carry.val + ((q % 2 ^ width.val : Nat) : ℤ) := by
          exact_mod_cast hwindow
        have hdig' : ∀ (a : Array Std.I8 129#usize) (v : Std.I8),
            a.val = naf.val.set pos.val v → ((v.val).natAbs % 2 = 1 ∧ (v.val).natAbs < 2 ^ (width.val - 1)) →
            NafDigits width.val a ∧ (∀ j < 129, pos.val + width.val ≤ j → nafD a j = 0) := by
          intro a v hav hv
          have hget : ∀ j, nafD a j = if j = pos.val then v.val else nafD naf j := by
            intro j
            unfold nafD
            rw [hav, getD_setI _ _ _ _ (by rw [naf.property]; exact hp)]
            split <;> rfl
          refine ⟨fun j hj => ?_, fun j hj hpj => ?_⟩
          · rw [hget j]; split
            · exact Or.inr hv
            · exact hdig j hj
          · rw [hget j, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
            exact hzero j hj (by omega)
        split
        · rename_i hlt
          have hlt' : window.val < 2 ^ (width.val - 1) := by rw [← hh]; exact hlt
          simp only [lift, bind_ok]
          step as ⟨a, ha⟩
          step as ⟨p1, hp1⟩
          have hv : (IScalar.cast IScalarTy.I8 (UScalar.hcast IScalarTy.I64 window)).val = window.val := by
            have h64 : (UScalar.hcast IScalarTy.I64 window).val = window.val := by
              rw [UScalar.hcast_val_eq]
              apply Int.bmod_eq_of_le
              · simp
              · have : (window.val : ℤ) < 256 := by exact_mod_cast (show window.val < 256 by omega)
                simp; omega
            rw [IScalar.cast_val_eq, h64]
            apply Int.bmod_eq_of_le
            · simp
            · have : (window.val : ℤ) < 128 := by
                have : 2 ^ (width.val - 1) ≤ 128 := by omega
                exact_mod_cast (show window.val < 128 by omega)
              simpa using this
          have hav : a.val = naf.val.set pos.val (IScalar.cast IScalarTy.I8 (UScalar.hcast IScalarTy.I64 window)) := by
            rw [ha, Array.set_val_eq]
          obtain ⟨hd1, hd2⟩ := hdig' a _ hav (by rw [hv]; constructor <;> simp <;> omega)
          have hp1' : p1.val = pos.val + width.val := by rw [hp1, ← hi1, hwv]
          refine ⟨⟨by simp, by simp, by omega, ?_, fun j hj hpj => hd2 j hj (by omega), hd1⟩,
            by omega⟩
          rw [nsum_set naf a pos.val hp _ hc0 hav, hv, hp1', hdiv, hwZ,
            show (0#u64).val = 0 from rfl]
          generalize q % 2 ^ width.val = r at hqZ ⊢
          generalize q / 2 ^ width.val = Q at hqZ ⊢
          push_cast
          linear_combination hsum + 2 ^ pos.val * hqZ
        · rename_i hge
          have hge' : 2 ^ (width.val - 1) ≤ window.val := by
            rw [← hh]; exact Nat.le_of_not_lt hge
          have hwlt : window.val < 2 ^ width.val := by omega
          simp only [lift, bind_ok]
          step as ⟨i5, hi5⟩
          have hi5' : i5.val = 2 ^ width.val := by
            rw [hi5, Int.shiftLeft_eq, one_mul]
            apply Int.bmod_eq_of_le
            · have : (0 : ℤ) ≤ 2 ^ width.val := by positivity
              have : (0 : ℤ) ≤ ((I64.size / 2 : Nat) : ℤ) := by positivity
              omega
            · have : (2 : ℤ) ^ width.val ≤ 256 := by exact_mod_cast hw256
              simp [I64.size, I64.numBits]; omega
          have hcv : (UScalar.hcast IScalarTy.I64 window).val = window.val := by
            rw [UScalar.hcast_val_eq]
            apply Int.bmod_eq_of_le
            · simp
            · have : (window.val : ℤ) < 256 := by exact_mod_cast (show window.val < 256 by omega)
              simp; omega
          step as ⟨i6, hi6⟩
          rw [hcv, hi5'] at hi6
          step as ⟨a, ha⟩
          step as ⟨p1, hp1⟩
          have hd : (IScalar.cast IScalarTy.I8 i6).val = (window.val : ℤ) - 2 ^ width.val := by
            rw [IScalar.cast_val_eq, hi6]
            apply Int.bmod_eq_of_le
            · have : (2 : ℤ) ^ width.val = 2 * 2 ^ (width.val - 1) := by exact_mod_cast hhalf2
              have : (2 : ℤ) ^ (width.val - 1) ≤ window.val := by exact_mod_cast hge'
              have : (2 : ℤ) ^ (width.val - 1) ≤ 128 := by
                exact_mod_cast (show 2 ^ (width.val - 1) ≤ 128 by omega)
              simp; omega
            · have : (window.val : ℤ) < 2 ^ width.val := by exact_mod_cast hwlt
              simp; omega
          have hav : a.val = naf.val.set pos.val (IScalar.cast IScalarTy.I8 i6) := by
            rw [ha, Array.set_val_eq]
          have hodd2 : window.val ≠ 2 ^ (width.val - 1) := by omega
          have habs : ((window.val : ℤ) - 2 ^ width.val).natAbs = 2 ^ width.val - window.val := by
            rw [show (window.val : ℤ) - 2 ^ width.val = -((2 ^ width.val - window.val : ℕ) : ℤ) by
              push_cast [Nat.cast_sub hwlt.le]; ring, Int.natAbs_neg, Int.natAbs_natCast]
          obtain ⟨hd1, hd2⟩ := hdig' a _ hav (by rw [hd, habs]; constructor <;> omega)
          have hp1' : p1.val = pos.val + width.val := by rw [hp1, ← hi1, hwv]
          have hr : 2 ^ (width.val - 1) ≤ q := by
            have := Nat.mod_le q (2 ^ width.val); omega
          have hpb := pos_bound K pos.val (width.val - 1) hK (by rw [hQ]; exact hr)
          refine ⟨⟨by simp, fun _ => by omega, by omega, ?_, fun j hj hpj => hd2 j hj (by omega),
            hd1⟩, by omega⟩
          rw [nsum_set naf a pos.val hp _ hc0 hav, hd, hp1', hdiv, hwZ,
            show (1#u64).val = 1 from rfl]
          generalize q % 2 ^ width.val = r at hqZ ⊢
          generalize q / 2 ^ width.val = Q at hqZ ⊢
          push_cast
          linear_combination hsum + 2 ^ pos.val * hqZ
    · simp only [WP.spec_ok]
      have hp : 129 ≤ pos.val := by unfold mul.NAF_DIGITS at *; scalar_tac
      have hc0 : carry.val = 0 := by omega
      have hq : K / 2 ^ pos.val = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hc0, hq] at hsum
      simp at hsum
      exact ⟨hsum, hdig⟩
  · exact h

theorem getD_replicate' {α : Type} (n j : Nat) (x : α) : (List.replicate n x).getD j x = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem nafD_repeat (j : Nat) : nafD (Array.repeat 129#usize 0#i8) j = 0 := by
  unfold nafD
  rw [Array.repeat_val, getD_replicate']; rfl

/-- **`non_adjacent_form`**: digits zero or odd and bounded, whose value is the half. -/
theorem naf_spec (value : Array Std.U64 4#usize) (hK : _root_.ecc_field.val value < 2 ^ 128)
    (width : Std.U32) (hw2 : 2 ≤ width.val) (hw8 : width.val ≤ 8) :
    mul.non_adjacent_form value width
      ⦃ r => nsum r = _root_.ecc_field.val value ∧ NafDigits width.val r ⦄ := by
  unfold mul.non_adjacent_form
  have hl : ∀ j < 4, (value.val.getD j 0#u64).val =
      _root_.ecc_field.val value / 2 ^ (64 * j) % 2 ^ 64 := fun j hj =>
    (_root_.ecc_field.limbSum_limb _ _ _ (show j < 4 from hj)).symm
  have hw256 : 2 ^ width.val ≤ 256 := by
    calc 2 ^ width.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hw8
      _ = 256 := by norm_num
  step as ⟨i, hi⟩
  have hiv : i.val = 2 ^ width.val := by
    rw [hi, Nat.shiftLeft_eq, one_mul, Arith.u64_size]; exact Nat.mod_eq_of_lt (by omega)
  have : 1 ≤ i.val := by rw [hiv]; exact Nat.one_le_two_pow
  step as ⟨mask, hmask⟩
  step as ⟨i1, hi1⟩
  step as ⟨half, hhalf⟩
  apply naf_loop_spec _ hK width hw2 hw8 value hl mask half (by rw [hmask, hiv])
  · rw [hhalf, Nat.shiftLeft_eq, one_mul, Arith.u64_size, hi1]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
      (show 2 ^ 8 < 2 ^ 64 by norm_num))
  · refine ⟨by simp, by simp, by simp, ?_, fun j _ _ => nafD_repeat j, fun j _ => Or.inl (nafD_repeat j)⟩
    simp [nsum, nafD_repeat]

/-! ## Horner's rule from the top digit -/

/-- The digits from `t` up, as an integer scaled down by `2^t`. -/
def nafHi (naf : Array Std.I8 129#usize) (t : Nat) : ℤ :=
  ∑ j ∈ Finset.range 129, if t ≤ j then nafD naf j * 2 ^ (j - t) else 0

theorem nafHi_zero (naf : Array Std.I8 129#usize) : nafHi naf 0 = nsum naf := by
  unfold nafHi nsum; simp

theorem nafHi_of_zeros (naf : Array Std.I8 129#usize) (t : Nat)
    (h : ∀ j < 129, t ≤ j → nafD naf j = 0) : nafHi naf t = 0 := by
  unfold nafHi
  apply Finset.sum_eq_zero
  intro j hj
  split
  · rw [h j (Finset.mem_range.mp hj) (by assumption), zero_mul]
  · rfl

theorem nafHi_step (naf : Array Std.I8 129#usize) (t : Nat) (ht : t < 129) :
    nafHi naf t = 2 * nafHi naf (t + 1) + nafD naf t := by
  unfold nafHi
  rw [Finset.mul_sum]
  have e : ∀ j ∈ Finset.range 129, (if t ≤ j then nafD naf j * 2 ^ (j - t) else 0) =
      2 * (if t + 1 ≤ j then nafD naf j * 2 ^ (j - (t + 1)) else 0) +
        if j = t then nafD naf t else 0 := by
    intro j _
    by_cases h1 : t + 1 ≤ j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        show j - t = (j - (t + 1)) + 1 by omega, pow_succ]
      ring
    · by_cases h2 : j = t
      · subst h2; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [ht]

/-! ## The odd multiples -/

theorem unsigned_abs_spec (x : Std.I8) :
    core.num.I8.unsigned_abs x ⦃ r => r.val = x.val.natAbs ⦄ := by
  unfold core.num.I8.unsigned_abs
  rw [WP.spec_ok]
  show (BitVec.ofNat 8 x.val.natAbs).toNat = _
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h1 := x.hmin; have h2 := x.hmax
  simp [IScalarTy.numBits] at h1 h2
  omega

theorem shift_one (w : Std.U32) (k : Nat) (hk : w.val = k) (hk8 : k ≤ 8) (r : Std.Usize)
    (hr : r.val = 2^k) : (1#usize <<< w : Result Std.Usize) = ok r := by
  have h : (1#usize <<< w : Result Std.Usize) ⦃ x => x = r ⦄ := by
    step as ⟨x, hx, _⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h] <;> omega
    apply UScalar.eq_of_val_eq
    rw [hr, hx, Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq, hk,
      Nat.shiftLeft_eq, one_mul]
    apply Nat.mod_eq_of_lt
    apply Nat.pow_lt_pow_right (by norm_num)
    rcases System.Platform.numBits_eq with h | h <;> omega
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

theorem sub_u32 (a b c : Std.U32) (h : c.val + b.val = a.val) : (a - b : Result Std.U32) = ok c := by
  have h1 : (a - b : Result Std.U32) ⦃ x => x = c ⦄ := by
    step as ⟨x, hx⟩
    exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h1
  rw [hv, hv']

theorem base_odd_entries_eq : mul.BASE_ODD_ENTRIES = ok 32#usize := by
  unfold mul.BASE_ODD_ENTRIES
  rw [show mul.BASE_NAF_WIDTH = 7#u32 by unfold mul.BASE_NAF_WIDTH; rfl,
    sub_u32 7#u32 2#u32 5#u32 (by simp), bind_ok]
  exact shift_one _ 5 (by simp) (by norm_num) _ (by simp)

theorem point_odd_entries_eq : mul.POINT_ODD_ENTRIES = ok 8#usize := by
  unfold mul.POINT_ODD_ENTRIES
  rw [show mul.POINT_NAF_WIDTH = 5#u32 by unfold mul.POINT_NAF_WIDTH; rfl,
    sub_u32 5#u32 2#u32 3#u32 (by simp), bind_ok]
  exact shift_one _ 3 (by simp) (by norm_num) _ (by simp)

/-- An affine pair stands for a point of the curve that is `z • G`. -/
def AffMult (e : Array base_field.FieldElement 2#usize) (z : Int) : Prop :=
  ∃ x y : Secp256k1.curve.F, ∃ fx fy, e.val = [fx, fy] ∧ ReprB fx x ∧ ReprB fy y ∧
    OnC (.affine x y) ∧ ι (.affine x y) = z • ι Secp256k1.curve.g

/-- Entry `j` of the base table is `(2 j + 1) G`, affine. -/
def BaseOdd (t : Array (Array base_field.FieldElement 2#usize) 32#usize) : Prop :=
  ∀ j : Nat, j < 32 → ∃ e, t.val[j]? = some e ∧ AffMult e (2 * (j : Int) + 1)

/-- Entry `j` of an odd table is `(2 j + 1) c P`. -/
def TabOdd (P : Point Secp256k1.curve.F) (c : Int) (t : Array point.ProjectivePoint 8#usize) : Prop :=
  ∀ j : Nat, j < 8 → ∃ e, t.val[j]? = some e ∧ IsMult P e (c * (2 * (j : Int) + 1))

/-- **`BASE_ODD_MULTIPLES` holds `G, 3 G, …, 63 G`.** -/
theorem base_odd_spec : mul.BASE_ODD_MULTIPLES ⦃ t => BaseOdd t ⦄ := by
  unfold mul.BASE_ODD_MULTIPLES mul.base_odd_multiples
  step with generator_spec as ⟨g, hg⟩
  have g1 := multP_one hg onC_g
  step with double_multP g1 as ⟨g2, hg2⟩
  unfold mul.base_odd_multiples_loop
  apply loop.spec_decr_nat
    (fun (s : point.ProjectivePoint × Array (Array base_field.FieldElement 2#usize) 32#usize ×
      Std.Usize) => 32 - s.2.2.val)
    (fun s => s.2.2.val ≤ 32 ∧ IsMult Secp256k1.curve.g s.1 (2 * s.2.2.val + 1) ∧
      ∀ j < s.2.2.val, ∃ e, s.2.1.val[j]? = some e ∧ AffMult e (2 * j + 1))
  · rintro ⟨mp, t, m⟩ ⟨hm, hmp, ht⟩
    simp only at hm hmp ht ⊢
    unfold mul.base_odd_multiples_loop.body
    rw [base_odd_entries_eq, bind_ok]
    split
    · have hm32 : m.val < 32 := by scalar_tac
      obtain ⟨R, hR, hRc, hRι⟩ := hmp.ex
      have hne : R ≠ .infinity := by
        rintro rfl
        have h0 : ((2 * m.val + 1 : Nat) : Int) • ι Secp256k1.curve.g = 0 := by
          push_cast; rw [← hRι, ι_inf]
        rw [natCast_zsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, ιg_order] at h0
        have h1 := Nat.le_of_dvd (by omega) h0
        rw [n_val] at h1
        omega
      cases R with
      | infinity => exact absurd rfl hne
      | affine x y =>
        step with to_affine_vartime_spec hR as ⟨fx, fy, hfx, hfy⟩
        step as ⟨a, ha⟩
        step with add_multP hmp hg2 as ⟨mp1, hmp1⟩
        step as ⟨m1, hm1⟩
        refine ⟨by omega, multP_cast hmp1 (by rw [hm1]; push_cast; ring), fun j hj => ?_, by omega⟩
        rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac)]
        by_cases hjm : j = m.val
        · rw [ite_eq_left hjm]
          exact ⟨_, rfl, x, y, fx, fy, rfl, hfx, hfy, hRc, by rw [hjm]; exact hRι⟩
        · rw [ite_eq_right hjm]; exact ht j (by omega)
    · rw [WP.spec_ok]
      have : m.val = 32 := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨by simp, multP_cast g1 (by simp), by simp⟩

/-- `point_odd_multiples` holds `P, 3 P, …, 15 P`. -/
theorem point_odd_spec {base : point.ProjectivePoint} {P : Point Secp256k1.curve.F}
    (hb : PointRepr base P) (hP : OnC P) : mul.point_odd_multiples base ⦃ t => TabOdd P 1 t ⦄ := by
  unfold mul.point_odd_multiples
  have b1 := multP_one hb hP
  step with double_multP b1 as ⟨d, hd⟩
  unfold mul.point_odd_multiples_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.ProjectivePoint 8#usize × Std.Usize) => 8 - s.2.val)
    (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ 8 ∧
      ∀ j < s.2.val, ∃ e, s.1.val[j]? = some e ∧ IsMult P e (1 * (2 * j + 1)))
  · rintro ⟨t, m⟩ ⟨hm1, hm, ht⟩
    simp only at hm1 hm ht ⊢
    unfold mul.point_odd_multiples_loop.body
    rw [point_odd_entries_eq, bind_ok]
    split
    · have hm8 : m.val < 8 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨pp, hpp⟩
      obtain ⟨e, he, hem⟩ := ht i1.val (by omega)
      have hpe : pp = e := by rw [hpp]; exact get_of_some he
      subst hpe
      step with add_multP hem hd as ⟨pp1, hS⟩
      step as ⟨a, ha⟩
      step as ⟨m1, hm1'⟩
      refine ⟨by omega, by omega, fun j hj => ?_, by omega⟩
      rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac)]
      by_cases hjm : j = m.val
      · rw [ite_eq_left hjm]
        exact ⟨pp1, rfl, multP_cast hS (by omega)⟩
      · rw [ite_eq_right hjm]; exact ht j (by omega)
    · rw [WP.spec_ok]
      have : m.val = 8 := by scalar_tac
      rw [this] at ht
      exact ht
  · refine ⟨by simp, by simp, fun j hj => ?_⟩
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact ⟨base, by simp [Array.repeat], multP_cast b1 (by simp)⟩

/-- `endomorphism_odd` multiplies every entry by `λ`. -/
theorem endomorphism_odd_spec {P : Point Secp256k1.curve.F} {c : Int}
    {t : Array point.ProjectivePoint 8#usize} (ht : TabOdd P c t) :
    mul.endomorphism_odd t ⦃ r => TabOdd P (lam * c) r ⦄ := by
  unfold mul.endomorphism_odd mul.endomorphism_odd_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.ProjectivePoint 8#usize × Std.Usize) => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ (∀ j, s.2.val ≤ j → s.1.val[j]? = t.val[j]?) ∧
      ∀ j < s.2.val, ∃ e, s.1.val[j]? = some e ∧ IsMult P e (lam * c * (2 * j + 1)))
  · rintro ⟨out, m⟩ ⟨hm, hsame, hout⟩
    simp only at hm hsame hout ⊢
    unfold mul.endomorphism_odd_loop.body
    rw [point_odd_entries_eq, bind_ok]
    split
    · have hm16 : m.val < 8 := by scalar_tac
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
      have : m.val = 8 := by scalar_tac
      rw [this] at hout
      exact hout
  · exact ⟨by simp, fun _ _ => rfl, by simp⟩

/-! ## One digit -/

/-- `r` stands for `a • G + b • Q`. -/
structure IsTwo (Q : Point Secp256k1.curve.F) (r : point.ProjectivePoint) (a b : Int) : Prop where
  ex : ∃ R, PointRepr r R ∧ OnC R ∧ ι R = a • ι Secp256k1.curve.g + b • ι Q

theorem isTwo_cast {Q : Point Secp256k1.curve.F} {r : point.ProjectivePoint} {a b a' b' : Int}
    (h : IsTwo Q r a b) (ha : a = a') (hb : b = b') : IsTwo Q r a' b' := ha ▸ hb ▸ h

/-- A half's sign, as verification holds it. -/
def sgn (b : Bool) : Int := if b then -1 else 1

/-- `(digit < 0) == negate` picks the entry's sign. -/
theorem digit_sign (d : Std.I8) (b : Bool) :
    ((d < 0#i8) = (b = true) → (d.val.natAbs : Int) = sgn b * d.val) ∧
      (¬ (d < 0#i8) = (b = true) → -(d.val.natAbs : Int) = sgn b * d.val) := by
  have h0 : (d < 0#i8) ↔ d.val < 0 := by rw [IScalar.lt_equiv]; rfl
  rw [eq_iff_iff, h0]
  unfold sgn
  cases b
  · rw [ite_eq_right Bool.false_ne_true, one_mul]
    simp only [Bool.false_eq_true, iff_false]
    constructor <;> intro h <;> omega
  · rw [ite_eq_left rfl]
    simp only [iff_true]
    constructor <;> intro h <;> omega

theorem from_u8_spec (x : Std.U8) :
    lift (core.convert.num.FromUsizeU8.from x) ⦃ r => r.val = x.val ⦄ := by
  unfold lift core.convert.num.FromUsizeU8.from
  rw [WP.spec_ok]
  show (BitVec.setWidth _ x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  show x.val < _
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp [h] at this ⊢ <;> omega

theorem add_point_digit_spec {Q : Point Secp256k1.curve.F} {acc : point.ProjectivePoint}
    {a b c : Int} (hacc : IsTwo Q acc a b) {t : Array point.ProjectivePoint 8#usize}
    (ht : TabOdd Q c t) (d : Std.I8) (hodd : d.val.natAbs % 2 = 1) (hlt : d.val.natAbs < 16)
    (negate : Bool) :
    mul.add_point_digit acc t d negate ⦃ r => IsTwo Q r a (b + c * (sgn negate * d.val)) ⦄ := by
  unfold mul.add_point_digit
  step with unsigned_abs_spec as ⟨u, hu⟩
  step as ⟨i1, hi1⟩
  step with from_u8_spec i1 as ⟨i2, hi2⟩
  have hi2v : i2.val = d.val.natAbs / 2 := by rw [hi2, ← hu, hi1]
  step as ⟨e, he⟩
  obtain ⟨e', he', hm⟩ := ht i2.val (by omega)
  have hee : e = e' := by rw [he]; exact get_of_some he'
  subst hee
  have hm' : IsMult Q e (c * (d.val.natAbs : Int)) := multP_cast hm (by congr 1; omega)
  apply WP.spec_bind (Pₘ := fun r => IsMult Q r (c * (sgn negate * d.val)))
  · split
    · rename_i h
      rw [← (digit_sign d negate).1 h]
      exact (WP.spec_ok _).mpr hm'
    · rename_i h
      rw [← (digit_sign d negate).2 h]
      apply spec_mono (neg_multP hm')
      intro r hr; exact multP_cast hr (by ring)
  intro e1 he1
  obtain ⟨R, hR, hRc, hRι⟩ := hacc.ex
  obtain ⟨S, hS, hSc, hSι⟩ := he1.ex
  apply spec_mono (add_spec hR hS hRc hSc)
  intro r hr
  exact ⟨_, hr, onCurve_add hRc hSc, by rw [ι_add hRc hSc, hRι, hSι, add_zsmul, add_assoc]⟩

theorem add_base_digit_spec {Q : Point Secp256k1.curve.F} {acc : point.ProjectivePoint}
    {a b : Int} (hacc : IsTwo Q acc a b) (d : Std.I8) (hodd : d.val.natAbs % 2 = 1)
    (hlt : d.val.natAbs < 64) (lambda negate : Bool) :
    mul.add_base_digit acc d lambda negate
      ⦃ r => IsTwo Q r (a + (if lambda then (lam : Int) else 1) * (sgn negate * d.val)) b ⦄ := by
  unfold mul.add_base_digit
  step with base_odd_spec as ⟨t, ht⟩
  step with unsigned_abs_spec as ⟨u, hu⟩
  step as ⟨i1, hi1⟩
  step with from_u8_spec i1 as ⟨i2, hi2⟩
  have hi2v : i2.val = d.val.natAbs / 2 := by rw [hi2, ← hu, hi1]
  step as ⟨e, he⟩
  obtain ⟨e', he', x, y, fx, fy, hev, hfx, hfy, hon, hι⟩ := ht i2.val (by omega)
  have hee : e = e' := by rw [he]; exact get_of_some he'
  subst hee
  step as ⟨x0, hx0⟩
  step as ⟨y0, hy0⟩
  have hx0' : x0 = fx := by rw [hx0]; simp [hev]
  have hy0' : y0 = fy := by rw [hy0]; simp [hev]
  subst hx0' hy0'
  have hzn : (2 * (i2.val : Int) + 1) = d.val.natAbs := by omega
  rw [hzn] at hι
  have hselx : (if lambda then (do
        let fe ← mul.BETA
        base_field.FieldElement.mul fe x0) else ok x0)
      ⦃ r => ∃ x', ReprB r x' ∧ OnC (.affine x' y) ∧
        ι (.affine x' y) = ((if lambda then (lam : Int) else 1) * (d.val.natAbs : Int)) •
          ι Secp256k1.curve.g ⦄ := by
    cases lambda
    · simp only [Bool.false_eq_true, ite_false, one_mul]
      exact (WP.spec_ok _).mpr ⟨x, hfx, hon, hι⟩
    · simp only [ite_true]
      step with BETA_spec as ⟨b0, hb0⟩
      apply spec_mono (mul_spec _ _ _ _ hb0 hfx)
      intro r hr
      refine ⟨(Fp.ofNat bet : Secp256k1.curve.F) * x, hr, onC_phi hon, ?_⟩
      refine (ι_phi hon).trans ?_
      rw [hι, ← natCast_zsmul, ← mul_zsmul']
      congr 1; ring
  step with hselx as ⟨x1, x', hx1, hon1, hι1⟩
  apply WP.spec_bind (Pₘ := fun r => ∃ y', ReprB r y' ∧ OnC (.affine x' y') ∧
    ι (.affine x' y') = ((if lambda then (lam : Int) else 1) * (sgn negate * d.val)) •
      ι Secp256k1.curve.g)
  · split
    · rename_i h
      rw [← (digit_sign d negate).1 h]
      exact (WP.spec_ok _).mpr ⟨y, hfy, hon1, hι1⟩
    · rename_i h
      rw [← (digit_sign d negate).2 h]
      apply spec_mono (negB _ _ hfy)
      intro r hr
      refine ⟨-y, hr, onCurve_neg hon1, ?_⟩
      rw [show (Point.affine x' (-y) : Point Secp256k1.curve.F) =
        Secp256k1.curve.neg (.affine x' y) from rfl, ι_neg hon1, hι1, mul_neg, neg_zsmul]
  rintro y1 ⟨y', hy1, hon2, hι2⟩
  obtain ⟨R, hR, hRc, hRι⟩ := hacc.ex
  apply spec_mono (add_affine_spec hR hx1 hy1 hRc hon2)
  intro r hr
  refine ⟨_, hr, onCurve_add hRc hon2, ?_⟩
  rw [ι_add hRc hon2, hRι, hι2, add_zsmul]
  abel

end ecc_k256
