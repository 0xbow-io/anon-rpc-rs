/-
The variable-time double multiplication `mul_base_double_vartime` of `src/edwards.rs` on the
64-bit backend: the width-`w` non-adjacent forms of both scalars, the odd multiples of the point,
and the Horner evaluation from the top digit down, against `[a]P + [b]B`.
-/
import Ecc25519.Proofs.EdwardsBase

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec Ecc25519.BaseData

/-! ## The scalar's limbs -/

theorem testBit_byte (K i n : Nat) :
    (K / 2 ^ (8 * i) % 256).testBit n = (decide (n < 8) && K.testBit (8 * i + n)) := by
  rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.add_comm n]

/-- Limb `j` of `non_adjacent_form`'s first loop holds the bits of bytes `8 j` to `8 j + 7`
below byte `i`. -/
def LimbsInv (K i : Nat) (limbs : Array Std.U64 5#usize) : Prop :=
  ∀ j < 5, ∀ n, (limbs.val.getD j 0#u64).val.testBit n =
    (decide (n < 64) && decide (64 * j + n < 8 * i) && K.testBit (64 * j + n))

theorem naf_limbs_loop_spec (k : Array Std.U8 32#usize) (limbs : Array Std.U64 5#usize)
    (i : Std.Usize) (hi : i.val ≤ 32) (h : LimbsInv (leNat k) i.val limbs) :
    edwards.non_adjacent_form_loop0 k limbs i ⦃ r => LimbsInv (leNat k) 32 r ⦄ := by
  unfold edwards.non_adjacent_form_loop0
  apply loop.spec_decr_nat (fun (x : Array Std.U64 5#usize × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ LimbsInv (leNat k) x.2.val x.1)
  · rintro ⟨limbs, i⟩ ⟨hi, h⟩
    simp only at hi h ⊢
    unfold edwards.non_adjacent_form_loop0.body
    split
    · step as ⟨i1, hi1⟩
      step as ⟨c, hc⟩
      step as ⟨r8, hr8⟩
      step as ⟨sh, hsh⟩
      step as ⟨w, hw⟩
      step as ⟨q, hq⟩
      step as ⟨old, hold⟩
      step as ⟨a, ha⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hbyte : c.val = leNat k / 2 ^ (8 * i.val) % 256 := by
        rw [hc, UScalar.cast_val_eq, show UScalarTy.U64.numBits = 64 from rfl, hi1,
          ← List.getD_eq_getElem (d := 0#u8), ← leNat_byte]
        exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))
      intro j hj n
      rw [hi9, Array.set_val_eq, getD_set _ _ _ _ _ (by rw [limbs.property]; scalar_tac)]
      by_cases hji : j = q.val
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hji), ha, UScalar.val_or, Nat.testBit_or, hw,
          u64_size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hbyte, testBit_byte, hold,
          ← List.getD_eq_getElem (d := 0#u64), ← hji, h j hj n, hsh, hr8, hi10]
        have hj8 : j = i.val / 8 := by rw [hji, hq]
        subst hj8
        have e : 8 * i.val + (n - 8 * (i.val % 8)) = 64 * (i.val / 8) + n ∨
            ¬ (n ≥ 8 * (i.val % 8) ∧ n - 8 * (i.val % 8) < 8) := by omega
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2, h3, h4⟩)
          · exact ⟨⟨h1, by omega⟩, h3⟩
          · refine ⟨⟨h1, by omega⟩, ?_⟩
            rwa [show 8 * i.val + (n - 8 * (i.val % 8)) = 64 * (i.val / 8) + n by omega] at h4
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_cases hlo : 64 * (i.val / 8) + n < 8 * i.val
          · exact Or.inl ⟨⟨h1, hlo⟩, h3⟩
          · refine Or.inr ⟨h1, by omega, by omega, ?_⟩
            rwa [show 8 * i.val + (n - 8 * (i.val % 8)) = 64 * (i.val / 8) + n by omega]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hji), h j hj n]
        have hj8 : j ≠ i.val / 8 := by rw [← hq]; exact hji
        by_cases hn : n < 64
        · have : (64 * j + n < 8 * i.val) = (64 * j + n < 8 * (i.val + 1)) := by
            apply propext; omega
          simp only [hn, this, hi10]
        · simp [hn]
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      convert h using 2; exact this.symm
  · exact ⟨hi, h⟩

theorem limbs_val (K : Nat) (hK : K < 2 ^ 256) (limbs : Array Std.U64 5#usize)
    (h : LimbsInv K 32 limbs) (j : Nat) (hj : j < 5) :
    (limbs.val.getD j 0#u64).val = K / 2 ^ (64 * j) % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [h j hj n, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm n]
  by_cases hn : n < 64
  · by_cases hl : 64 * j + n < 8 * 32
    · simp [hn, hl]
    · simp only [hn, hl, decide_true, decide_false, Bool.true_and, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num)
        (by omega)))).symm
  · simp [hn]

/-! ## The non-adjacent form -/

/-- Digit `j` of a non-adjacent form. -/
def nafD (naf : Array Std.I8 256#usize) (j : Nat) : ℤ := (naf.val.getD j 0#i8).val

/-- The value of a non-adjacent form. -/
def nsum (naf : Array Std.I8 256#usize) : ℤ := ∑ j ∈ Finset.range 256, nafD naf j * 2 ^ j

/-- Each digit is zero or odd and below `2^(w-1)` in magnitude. -/
def NafDigits (w : Nat) (naf : Array Std.I8 256#usize) : Prop :=
  ∀ j < 256, nafD naf j = 0 ∨ ((nafD naf j).natAbs % 2 = 1 ∧ (nafD naf j).natAbs < 2 ^ (w - 1))

/-- The state of `non_adjacent_form`'s second loop at `pos`: the digits below `pos` plus the
carry and the bits from `pos` up make `K`. -/
def NafInv (K w : Nat) (naf : Array Std.I8 256#usize) (carry pos : Nat) : Prop :=
  carry ≤ 1 ∧ (carry = 1 → pos ≤ 255) ∧ pos ≤ 255 + w ∧
    nsum naf + 2 ^ pos * (((K / 2 ^ pos : Nat) : ℤ) + carry) = K ∧
    (∀ j < 256, pos ≤ j → nafD naf j = 0) ∧ NafDigits w naf

theorem nsum_set (naf naf' : Array Std.I8 256#usize) (pos : Nat) (hp : pos < 256) (x : Std.I8)
    (h0 : nafD naf pos = 0) (h' : naf'.val = naf.val.set pos x) :
    nsum naf' = nsum naf + x.val * 2 ^ pos := by
  unfold nsum nafD
  rw [h']
  have hl : pos < naf.val.length := by rw [naf.property]; exact hp
  have e : ∀ j ∈ Finset.range 256,
      ((naf.val.set pos x).getD j 0#i8).val * (2 : ℤ) ^ j =
        (naf.val.getD j 0#i8).val * 2 ^ j + if j = pos then x.val * 2 ^ pos else 0 := by
    intro j _
    rw [getD_set _ _ _ _ _ hl]
    by_cases hj : j = pos
    · subst hj; unfold nafD at h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_left_of_eq_true _ _ (eq_true rfl), h0]
      ring
    · simp [hj]
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [hp]

theorem window_bits (K pos w x : Nat) (hx : ∀ n < w, x.testBit n = K.testBit (pos + n)) :
    x &&& (2 ^ w - 1) = K / 2 ^ pos % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hn : n < w
  · simp [hn, hx n hn, Nat.add_comm]
  · simp [hn]

theorem pos_bound (K pos m : Nat) (hK : K < 2 ^ 255) (h : 2 ^ m ≤ K / 2 ^ pos) : pos + m < 255 := by
  have : 2 ^ (pos + m) ≤ K := by
    rw [pow_add]
    calc 2 ^ pos * 2 ^ m ≤ 2 ^ pos * (K / 2 ^ pos) := Nat.mul_le_mul_left _ h
      _ ≤ K := Nat.mul_div_le K _
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt this hK)

theorem naf_loop_spec (K : Nat) (hK : K < 2 ^ 255) (width : Std.U32) (hw2 : 2 ≤ width.val)
    (hw8 : width.val ≤ 8) (limbs : Array Std.U64 5#usize)
    (hl : ∀ j < 5, (limbs.val.getD j 0#u64).val = K / 2 ^ (64 * j) % 2 ^ 64)
    (mask half : Std.U64) (hm : mask.val = 2 ^ width.val - 1) (hh : half.val = 2 ^ (width.val - 1))
    (naf : Array Std.I8 256#usize) (carry : Std.U64) (pos : Std.Usize)
    (h : NafInv K width.val naf carry.val pos.val) :
    edwards.non_adjacent_form_loop1 width limbs mask half naf carry pos ⦃ r =>
      nsum r = K ∧ NafDigits width.val r ⦄ := by
  unfold edwards.non_adjacent_form_loop1
  apply loop.spec_decr_nat
    (fun (x : Array Std.I8 256#usize × Std.U64 × Std.Usize) => 264 - x.2.2.val)
    (fun x => NafInv K width.val x.1 x.2.1.val x.2.2.val)
  · rintro ⟨naf, carry, pos⟩ ⟨hc1, hc255, hpw, hsum, hzero, hdig⟩
    simp only at hc1 hc255 hpw hsum hzero hdig ⊢
    unfold edwards.non_adjacent_form_loop1.body
    split
    · have hp : pos.val < 256 := by unfold edwards.NAF_DIGITS at *; scalar_tac
      step as ⟨limb, hlimb⟩
      step as ⟨bit, hbit⟩
      step as ⟨i1, hi1⟩
      have hwv : i1.val = width.val := by
        rw [hi1, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
      have hlim : limb.val < 4 := by omega
      have hpos : pos.val = 64 * limb.val + bit.val := by omega
      have hL : ∀ (j : Std.Usize) (hj : j.val < 5), ∀ n,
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
          apply window_bits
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
          apply window_bits
          intro n hn
          rw [UScalar.val_or, Nat.testBit_or, hi3, Nat.testBit_shiftRight, hi2, hL limb (by omega),
            hi7, u64_size, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hi5, hL i4 (by omega),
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
        have hdig' : ∀ (a : Array Std.I8 256#usize) (v : Std.I8),
            a.val = naf.val.set pos.val v → ((v.val).natAbs % 2 = 1 ∧ (v.val).natAbs < 2 ^ (width.val - 1)) →
            NafDigits width.val a ∧ (∀ j < 256, pos.val + width.val ≤ j → nafD a j = 0) := by
          intro a v hav hv
          have hget : ∀ j, nafD a j = if j = pos.val then v.val else nafD naf j := by
            intro j
            unfold nafD
            rw [hav, getD_set _ _ _ _ _ (by rw [naf.property]; exact hp)]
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
          have hv : (UScalar.hcast IScalarTy.I8 window).val = window.val := by
            rw [UScalar.hcast_val_eq]
            apply Int.bmod_eq_of_le
            · simp
            · have : (window.val : ℤ) < 128 := by
                have : 2 ^ (width.val - 1) ≤ 128 := by omega
                exact_mod_cast (show window.val < 128 by omega)
              simpa using this
          have hav : a.val = naf.val.set pos.val (UScalar.hcast IScalarTy.I8 window) := by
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
      have hp : 256 ≤ pos.val := by unfold edwards.NAF_DIGITS at *; scalar_tac
      have hc0 : carry.val = 0 := by omega
      have hq : K / 2 ^ pos.val = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [hc0, hq] at hsum
      simp at hsum
      exact ⟨hsum, hdig⟩
  · exact h

theorem getD_replicate' {α : Type} (n j : Nat) (x : α) : (List.replicate n x).getD j x = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem nafD_repeat (j : Nat) : nafD (Array.repeat 256#usize 0#i8) j = 0 := by
  unfold nafD
  rw [Array.repeat_val, getD_replicate']; rfl

theorem naf_spec (k : Array Std.U8 32#usize) (hK : leNat k < 2 ^ 255) (width : Std.U32)
    (hw2 : 2 ≤ width.val) (hw8 : width.val ≤ 8) :
    edwards.non_adjacent_form k width ⦃ r => nsum r = leNat k ∧ NafDigits width.val r ⦄ := by
  unfold edwards.non_adjacent_form
  step with naf_limbs_loop_spec k (Array.repeat 5#usize 0#u64) 0#usize (by simp) (by
      intro j hj n
      rw [Array.repeat_val, getD_replicate']
      simp) as ⟨limbs, hlimbs⟩
  have hl := limbs_val (leNat k) (leNat_lt32 k) limbs hlimbs
  have hw256 : 2 ^ width.val ≤ 256 := by
    calc 2 ^ width.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hw8
      _ = 256 := by norm_num
  step as ⟨i, hi⟩
  have hiv : i.val = 2 ^ width.val := by
    rw [hi, Nat.shiftLeft_eq, one_mul, u64_size]; exact Nat.mod_eq_of_lt (by omega)
  have : 1 ≤ i.val := by rw [hiv]; exact Nat.one_le_two_pow
  step as ⟨mask, hmask⟩
  step as ⟨i1, hi1⟩
  step as ⟨half, hhalf⟩
  apply naf_loop_spec (leNat k) hK width hw2 hw8 limbs hl mask half (by rw [hmask, hiv])
  · rw [hhalf, Nat.shiftLeft_eq, one_mul, u64_size, hi1]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
      (show 2 ^ 8 < 2 ^ 64 by norm_num))
  · refine ⟨by simp, by simp, by simp, ?_, fun j _ _ => nafD_repeat j, fun j _ => Or.inl (nafD_repeat j)⟩
    simp [nsum, nafD_repeat]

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

/-! ## The odd multiples of the point -/

theorem odd_entries_const : edwards.POINT_ODD_ENTRIES ⦃ n => n.val = 8 ⦄ := by
  unfold edwards.POINT_ODD_ENTRIES edwards.POINT_NAF_WIDTH
  have hb : 3 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  rw [hn, hi]
  have h8 : 8 < 2 ^ System.Platform.numBits :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hb)
  simp only [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by rw [Usize.size]; simpa [Usize.numBits] using h8)

/-- The default entry of the odd-multiples table, never read. -/
def dPN : edwards.ProjectiveNiels := ⟨field.radix51.FieldElement.ZERO,
  field.radix51.FieldElement.ZERO, field.radix51.FieldElement.ZERO,
  field.radix51.FieldElement.ZERO⟩

theorem odd_table_loop_spec (Pc : CPt) (doubled : edwards.ProjectiveNiels)
    (hd : PNRepr doubled (2 • Pc).1) (odd : Array edwards.ProjectiveNiels 8#usize)
    (multiple : edwards.EdwardsPoint) (entry : Std.Usize) (he1 : 1 ≤ entry.val)
    (he8 : entry.val ≤ 8) (hm : PtRepr multiple ((2 * entry.val - 1) • Pc).1)
    (ho : ∀ e < entry.val, PNRepr (odd.val.getD e dPN) ((2 * e + 1) • Pc).1) :
    edwards.EdwardsPoint.mul_base_double_vartime_loop0 doubled odd multiple entry ⦃ t =>
      ∀ e < 8, PNRepr (t.val.getD e dPN) ((2 * e + 1) • Pc).1 ⦄ := by
  unfold edwards.EdwardsPoint.mul_base_double_vartime_loop0
  apply loop.spec_decr_nat
    (fun (x : Array edwards.ProjectiveNiels 8#usize × edwards.EdwardsPoint × Std.Usize) =>
      8 - x.2.2.val)
    (fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ 8 ∧ PtRepr x.2.1 ((2 * x.2.2.val - 1) • Pc).1 ∧
      ∀ e < x.2.2.val, PNRepr (x.1.val.getD e dPN) ((2 * e + 1) • Pc).1)
  · rintro ⟨odd, multiple, entry⟩ ⟨he1, he8, hm, ho⟩
    simp only at he1 he8 hm ho ⊢
    unfold edwards.EdwardsPoint.mul_base_double_vartime_loop0.body
    step with odd_entries_const as ⟨n8, hn8⟩
    split
    · have hlt : entry.val < 8 := by scalar_tac
      step with add_niels_completed_spec hm hd as ⟨c, hc⟩
      step with extended_spec hc as ⟨m1, hm1⟩
      have hsum : addE dE ((2 * entry.val - 1) • Pc).1 (2 • Pc).1 = ((2 * entry.val + 1) • Pc).1 := by
        rw [← CPt.add_val, ← add_nsmul]; congr 2; omega
      rw [hsum] at hm1
      step with pniels_spec hm1 as ⟨pn, hpn⟩
      step as ⟨a, ha⟩
      step as ⟨e1, he1'⟩
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · rw [he1']; convert hm1 using 3; omega
      · intro e he
        rw [ha, Array.set_val_eq, getD_set _ _ _ _ _ (by rw [odd.property]; scalar_tac)]
        by_cases hee : e = entry.val
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hee), hee]; exact hpn
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hee)]; exact ho e (by omega)
    · simp only [WP.spec_ok]
      have : entry.val = 8 := by scalar_tac
      intro e he; exact ho e (by omega)
  · exact ⟨he1, he8, hm, ho⟩

/-! ## Horner's rule from the top digit -/

/-- The digits from `t` up, as an integer scaled down by `2^t`. -/
def hi (naf : Array Std.I8 256#usize) (t : Nat) : ℤ :=
  ∑ j ∈ Finset.range 256, if t ≤ j then nafD naf j * 2 ^ (j - t) else 0

theorem hi_zero (naf : Array Std.I8 256#usize) : hi naf 0 = nsum naf := by
  unfold hi nsum; simp

theorem hi_of_zeros (naf : Array Std.I8 256#usize) (t : Nat)
    (h : ∀ j < 256, t ≤ j → nafD naf j = 0) : hi naf t = 0 := by
  unfold hi
  apply Finset.sum_eq_zero
  intro j hj
  split
  · rw [h j (Finset.mem_range.mp hj) (by assumption), zero_mul]
  · rfl

theorem hi_step (naf : Array Std.I8 256#usize) (t : Nat) (ht : t < 256) :
    hi naf t = 2 * hi naf (t + 1) + nafD naf t := by
  unfold hi
  rw [Finset.mul_sum]
  have e : ∀ j ∈ Finset.range 256, (if t ≤ j then nafD naf j * 2 ^ (j - t) else 0) =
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

theorem top_loop_spec (a b : Array Std.I8 256#usize) (top : Std.Usize) (ht : top.val ≤ 256)
    (h : ∀ j < 256, top.val ≤ j → nafD a j = 0 ∧ nafD b j = 0) :
    edwards.EdwardsPoint.mul_base_double_vartime_loop1 a b top ⦃ t =>
      t.val ≤ 256 ∧ ∀ j < 256, t.val ≤ j → nafD a j = 0 ∧ nafD b j = 0 ⦄ := by
  unfold edwards.EdwardsPoint.mul_base_double_vartime_loop1
  apply loop.spec_decr_nat (fun (x : Std.Usize) => x.val)
    (fun x => x.val ≤ 256 ∧ ∀ j < 256, x.val ≤ j → nafD a j = 0 ∧ nafD b j = 0)
  · intro top ⟨ht, h⟩
    unfold edwards.EdwardsPoint.mul_base_double_vartime_loop1.body
    split
    · step as ⟨i, hi⟩
      step as ⟨x, hx⟩
      split
      · rename_i hx0
        step as ⟨y, hy⟩
        split
        · rename_i hy0
          simp only [WP.spec_ok]
          refine ⟨by omega, fun j hj hij => ?_, by omega⟩
          by_cases hji : j = i.val
          · unfold nafD
            rw [List.getD_eq_getElem _ _ (by rw [a.property]; simpa using hj),
              List.getD_eq_getElem _ _ (by rw [b.property]; simpa using hj)]
            subst hji
            rw [← hx, ← hy, hx0, hy0]
            exact ⟨rfl, rfl⟩
          · exact h j hj (by omega)
        · simp only [WP.spec_ok]; exact ⟨ht, h⟩
      · simp only [WP.spec_ok]; exact ⟨ht, h⟩
    · simp only [WP.spec_ok]; exact ⟨ht, h⟩
  · exact ⟨ht, h⟩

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

/-- A signed digit's point from the entry for its magnitude. -/
theorem signed_pt (X : CPt) (d : ℤ) (Y : Pt) (hY : Y = (d.natAbs • X).1) :
    (if 0 < d then Y else negE Y) = (d • X).1 := by
  split
  · rw [hY, ← natCast_zsmul, Int.natAbs_of_nonneg (by omega)]
  · rw [hY, ← CPt.neg_val, ← natCast_zsmul, ← neg_zsmul]
    congr 2
    omega

/-- The accumulator's point before digit `t - 1`. -/
def V2 (Pc : CPt) (a b : Array Std.I8 256#usize) (t : Nat) : CPt := hi a t • Pc + hi b t • Bc

theorem V2_step (Pc : CPt) (a b : Array Std.I8 256#usize) (t : Nat) (ht : t < 256) :
    V2 Pc a b t = 2 • V2 Pc a b (t + 1) + nafD a t • Pc + nafD b t • Bc := by
  unfold V2
  rw [hi_step a t ht, hi_step b t ht]
  module

theorem odd_index (n : Nat) (hn : n % 2 = 1) : 2 * (n / 2) + 1 = n := by omega

theorem horner_loop_spec (Pc : CPt) (a b : Array Std.I8 256#usize) (hda : NafDigits 5 a)
    (hdb : NafDigits 8 b) (odd : Array edwards.ProjectiveNiels 8#usize)
    (hodd : ∀ e < 8, PNRepr (odd.val.getD e dPN) ((2 * e + 1) • Pc).1) (top : Std.Usize)
    (acc : edwards.EdwardsPoint) (ht : top.val ≤ 256) (hacc : ProjRepr acc (V2 Pc a b top.val).1)
    (hacc0 : top.val = 0 → PtRepr acc (V2 Pc a b top.val).1) :
    edwards.EdwardsPoint.mul_base_double_vartime_loop2 a b odd top acc ⦃ r =>
      PtRepr r (V2 Pc a b 0).1 ⦄ := by
  unfold edwards.EdwardsPoint.mul_base_double_vartime_loop2
  apply loop.spec_decr_nat (fun (x : Std.Usize × edwards.EdwardsPoint) => x.1.val)
    (fun x => x.1.val ≤ 256 ∧ ProjRepr x.2 (V2 Pc a b x.1.val).1 ∧
      (x.1.val = 0 → PtRepr x.2 (V2 Pc a b x.1.val).1))
  · rintro ⟨top, acc⟩ ⟨ht, hacc, hacc0⟩
    simp only at ht hacc hacc0 ⊢
    unfold edwards.EdwardsPoint.mul_base_double_vartime_loop2.body
    split
    · step as ⟨t1, ht1⟩
      have ht1' : t1.val < 256 := by omega
      step with double_completed_spec hacc as ⟨st, hst⟩
      rw [← CPt.add_val, ← two_nsmul] at hst
      rw [show top.val = t1.val + 1 by omega] at hst
      step as ⟨d, hd⟩
      have hdv : d.val = nafD a t1.val := by
        unfold nafD; rw [hd, ← List.getD_eq_getElem (d := 0#i8)]
      apply WP.spec_bind (Pₘ := fun s1 : edwards.Completed =>
        CRepr s1 (2 • V2 Pc a b (t1.val + 1) + nafD a t1.val • Pc).1)
      · split
        · rename_i hne
          have hd0 : nafD a t1.val ≠ 0 := by
            rw [← hdv]; intro h0; apply (bne_iff_ne.mp hne); exact IScalar.eq_of_val_eq (by rw [h0]; rfl)
          obtain ⟨hodd1, hlt⟩ := (hda t1.val ht1').resolve_left hd0
          step with unsigned_abs_spec as ⟨u, hu⟩
          simp only [lift, bind_ok]
          rw [hdv] at hu
          step as ⟨i2, hi2⟩
          have hi2v : i2.val = (nafD a t1.val).natAbs / 2 := by
            rw [hi2, UScalar.cast_val_eq, hu, Nat.mod_eq_of_lt (by scalar_tac)]
          step as ⟨entry, hentry⟩
          have hE : PNRepr entry ((nafD a t1.val).natAbs • Pc).1 := by
            have := hodd i2.val (by omega)
            rw [hi2v, odd_index _ hodd1] at this
            rw [hentry, ← List.getD_eq_getElem (d := dPN), hi2v]
            exact this
          apply WP.spec_bind (Pₘ := fun q : edwards.ProjectiveNiels =>
            PNRepr q (nafD a t1.val • Pc).1)
          · split
            · rename_i hgt
              rw [WP.spec_ok]
              have hpos : 0 < nafD a t1.val := by rw [← hdv]; exact hgt
              rw [← signed_pt Pc _ _ rfl, ite_eq_left_of_eq_true _ _ (eq_true hpos)]
              exact hE
            · rename_i hgt
              have hpos : ¬ 0 < nafD a t1.val := by rw [← hdv]; exact hgt
              apply WP.spec_mono (pn_neg_spec hE)
              intro r hr
              rw [← signed_pt Pc _ _ rfl, ite_eq_right_of_eq_false _ _ (eq_false hpos)]
              exact hr
          · intro q hq
            step with extended_spec hst as ⟨ep, hep⟩
            apply WP.spec_mono (add_niels_completed_spec hep hq)
            intro c hc
            rwa [← CPt.add_val] at hc
        · rename_i heq
          have hd0 : nafD a t1.val = 0 := by
            rw [← hdv]; have := bne_eq_false_iff_eq.mp (Bool.not_eq_true _ ▸ heq); rw [this]; rfl
          rw [WP.spec_ok, hd0, zero_smul, add_zero]
          exact hst
      · intro s1 hs1
        step as ⟨d2, hd2⟩
        have hdv2 : d2.val = nafD b t1.val := by
          unfold nafD; rw [hd2, ← List.getD_eq_getElem (d := 0#i8)]
        apply WP.spec_bind (Pₘ := fun s2 : edwards.Completed =>
          CRepr s2 (2 • V2 Pc a b (t1.val + 1) + nafD a t1.val • Pc + nafD b t1.val • Bc).1)
        · split
          · rename_i hne
            have hd0 : nafD b t1.val ≠ 0 := by
              rw [← hdv2]; intro h0; apply (bne_iff_ne.mp hne)
              exact IScalar.eq_of_val_eq (by rw [h0]; rfl)
            obtain ⟨hodd1, hlt⟩ := (hdb t1.val ht1').resolve_left hd0
            step with odd_multiples_spec as ⟨tb, htb⟩
            step with unsigned_abs_spec as ⟨u, hu⟩
            simp only [lift, bind_ok]
            rw [hdv2] at hu
            step as ⟨i2, hi2⟩
            have hi2v : i2.val = (nafD b t1.val).natAbs / 2 := by
              rw [hi2, UScalar.cast_val_eq, hu, Nat.mod_eq_of_lt (by scalar_tac)]
            step as ⟨entry, hentry⟩
            have hE : NRepr entry ((nafD b t1.val).natAbs • Bc).1 := by
              have := htb i2.val (by omega)
              rw [op_smul _ (by omega), hi2v, odd_index _ hodd1] at this
              rw [hentry, ← List.getD_eq_getElem (d := base_table.AffineNiels.IDENTITY), hi2v,
                CPt.nsmul_val]
              exact this
            apply WP.spec_bind (Pₘ := fun q : base_table.AffineNiels =>
              NRepr q (nafD b t1.val • Bc).1)
            · split
              · rename_i hgt
                rw [WP.spec_ok]
                have hpos : 0 < nafD b t1.val := by rw [← hdv2]; exact hgt
                rw [← signed_pt Bc _ _ rfl, ite_eq_left_of_eq_true _ _ (eq_true hpos)]
                exact hE
              · rename_i hgt
                have hpos : ¬ 0 < nafD b t1.val := by rw [← hdv2]; exact hgt
                apply WP.spec_mono (niels_neg_spec hE)
                intro r hr
                rw [← signed_pt Bc _ _ rfl, ite_eq_right_of_eq_false _ _ (eq_false hpos)]
                exact hr
            · intro q hq
              step with extended_spec hs1 as ⟨ep, hep⟩
              apply WP.spec_mono (add_affine_completed_spec hep hq)
              intro c hc
              rwa [← CPt.add_val] at hc
          · rename_i heq
            have hd0 : nafD b t1.val = 0 := by
              rw [← hdv2]; have := bne_eq_false_iff_eq.mp (Bool.not_eq_true _ ▸ heq); rw [this]; rfl
            rw [WP.spec_ok, hd0, zero_smul, add_zero]
            exact hs1
        · intro s2 hs2
          rw [← V2_step Pc a b t1.val ht1'] at hs2
          split
          · rename_i h0
            step with extended_spec hs2 as ⟨acc1, hacc1⟩
            exact ⟨by omega, hacc1.proj, fun _ => hacc1, by omega⟩
          · rename_i h0
            step with projective_spec hs2 as ⟨acc1, hacc1⟩
            refine ⟨by omega, hacc1, fun h => ?_, by omega⟩
            exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h0
    · simp only [WP.spec_ok]
      have : top.val = 0 := by scalar_tac
      have h0 := hacc0 this
      rwa [this] at h0
  · exact ⟨ht, hacc, hacc0⟩

/-! ## The double multiplication -/

theorem mul_base_double_vartime_pt_spec (a b : Array Std.U8 32#usize) (ha : leNat a < 2 ^ 255)
    (hb : leNat b < 2 ^ 255) {point : edwards.EdwardsPoint} {P : Pt} (hp : PtRepr point P) :
    edwards.EdwardsPoint.mul_base_double_vartime a point b ⦃ r =>
      PtRepr r (addE dE (smulE (leNat a) P) (smulE (leNat b) Bpt)) ⦄ := by
  let Pc : CPt := ⟨P, hp.1⟩
  unfold edwards.EdwardsPoint.mul_base_double_vartime
  step with naf_spec a ha edwards.POINT_NAF_WIDTH (by unfold edwards.POINT_NAF_WIDTH; decide)
    (by unfold edwards.POINT_NAF_WIDTH; decide) as ⟨an, han, hda⟩
  step with naf_spec b hb edwards.BASE_NAF_WIDTH (by unfold edwards.BASE_NAF_WIDTH; decide)
    (by unfold edwards.BASE_NAF_WIDTH; decide) as ⟨bn, hbn, hdb⟩
  rw [show edwards.POINT_NAF_WIDTH.val = 5 by unfold edwards.POINT_NAF_WIDTH; rfl] at hda
  rw [show edwards.BASE_NAF_WIDTH.val = 8 by unfold edwards.BASE_NAF_WIDTH; rfl] at hdb
  step with double_spec hp.proj as ⟨ep, hep⟩
  step with pniels_spec hep as ⟨dbl, hdbl⟩
  step with pniels_spec hp as ⟨pn, hpn⟩
  step with odd_table_loop_spec Pc dbl (by
      rw [two_nsmul, CPt.add_val]; exact hdbl) (Array.repeat 8#usize pn) point 1#usize
      (by simp) (by simp) (by simpa using hp) (by
      intro e he
      have : e = 0 := by simpa using he
      subst this
      rw [Array.repeat_val, List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]
      simpa using hpn) as ⟨odd, hodd⟩
  step with top_loop_spec an bn edwards.NAF_DIGITS (by unfold edwards.NAF_DIGITS; simp) (by
      intro j hj hle
      unfold edwards.NAF_DIGITS at hle; simp at hle; omega) as ⟨top, htop, hz⟩
  have hV0 : V2 Pc an bn top.val = 0 := by
    unfold V2
    rw [hi_of_zeros an top.val (fun j hj h => (hz j hj h).1),
      hi_of_zeros bn top.val (fun j hj h => (hz j hj h).2), zero_smul, zero_smul, add_zero]
  apply WP.spec_mono (horner_loop_spec Pc an bn hda hdb odd hodd top _ htop
    (by rw [hV0, CPt.zero_val]; exact identity_repr.proj)
    (fun _ => by rw [hV0, CPt.zero_val]; exact identity_repr))
  intro r hr
  unfold V2 at hr
  rwa [hi_zero, hi_zero, han, hbn, natCast_zsmul, natCast_zsmul, CPt.add_val, CPt.nsmul_val,
    CPt.nsmul_val] at hr

/-- `mul_base_double_vartime` is the specification's `[a]Q + [b]G`, for scalars below `2^255`. -/
theorem mul_base_double_vartime_spec (a b : Array Std.U8 32#usize) (ha : leNat a < 2 ^ 255)
    (hb : leNat b < 2 ^ 255) {point : edwards.EdwardsPoint} {Q : Ed25519.Point}
    (hp : PtRepr point (toPt Q)) :
    edwards.EdwardsPoint.mul_base_double_vartime a point b ⦃ r =>
      PtRepr r (toPt (Ed25519.curve.add (Ed25519.curve.smul (leNat a) Q)
        (Ed25519.curve.smul (leNat b) Ed25519.curve.g))) ⦄ := by
  rw [toPt_add, smul_spec Q hp.1, smul_spec _ (Bpt_eq ▸ onE_B), ← Bpt_eq]
  exact mul_base_double_vartime_pt_spec a b ha hb hp

end ecc_25519
