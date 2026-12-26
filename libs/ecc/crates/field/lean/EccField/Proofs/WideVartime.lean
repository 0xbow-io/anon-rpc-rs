/-
`src/wide.rs`'s `pow_vartime`: `base^exponent mod p` for an odd `p ≥ 3` and a `base` below it,
the value RSAVP1 takes, by left-to-right square-and-multiply in Montgomery form.
-/
import EccField.Proofs.WideReduce
import EccField.Proofs.WideConvert

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

theorem wideVartime_word_bits_eq : wide.WORD_BITS = 64#usize := by unfold wide.WORD_BITS; rfl

/-- `mont_mul` on Montgomery forms. -/
theorem wideVartime_mul_repr {N : Std.Usize} (W : Std.Usize) (x y p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (hodd : val p % 2 = 1) (X Y : Nat)
    (hx : val x = X * R N % val p) (hy : val y = Y * R N % val p) :
    wide.mont_mul W x y p inv ⦃ r => val r = X * Y * R N % val p ⦄ := by
  have hP : 0 < val p := by omega
  step with wide_mont_mul_spec W x y p inv h8 hN hW hinv (by rw [hx]; exact Nat.mod_lt _ hP)
    as ⟨r, hr1, hr2⟩
  exact mont_repr _ _ _ X Y _ hodd hr1 hx hy hr2

/-- `mont_square` on Montgomery forms. -/
theorem wideVartime_square_repr {N : Std.Usize} (W : Std.Usize) (x p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (hodd : val p % 2 = 1) (X : Nat)
    (hx : val x = X * R N % val p) :
    wide.mont_square W x p inv ⦃ r => val r = X * X * R N % val p ⦄ := by
  have hP : 0 < val p := by omega
  step with wide_mont_square_spec W x p inv h8 hN hW hinv (by rw [hx]; exact Nat.mod_lt _ hP)
    as ⟨r, hr1, hr2⟩
  exact mont_repr _ _ _ X X _ hodd hr1 hx hx hr2

/-- The loop of `pow_bits`: from the form of `B^(e / 2^bit)`, each pass squares and multiplies by
the base for bit `bit - 1`, down to bit `1`. -/
theorem wideVartime_pow_bits_loop_spec {N : Std.Usize} (W : Std.Usize)
    (base exponent p : Array Std.U64 N) (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0)
    (hN : 8 ≤ N.val) (hW : W.val = 2 * N.val)
    (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0) (hodd : val p % 2 = 1) (B : Nat)
    (hbase : val base = B * R N % val p) (acc : Array Std.U64 N) (bit : Std.Usize)
    (hbit1 : 1 ≤ bit.val) (hbit : bit.val ≤ 64 * N.val)
    (hacc : val acc = B^(val exponent / 2^bit.val) * R N % val p) :
    wide.pow_bits_loop W base exponent p inv acc bit ⦃ r =>
      val r = B^(val exponent / 2) * R N % val p ⦄ := by
  unfold wide.pow_bits_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 N × Std.Usize) => x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ 64 * N.val ∧
      val x.1 = B^(val exponent / 2^x.2.val) * R N % val p)
  · rintro ⟨acc, bit⟩ ⟨hbit1, hbit, hacc⟩
    simp only at hbit1 hbit hacc ⊢
    unfold wide.pow_bits_loop.body
    rw [wideVartime_word_bits_eq]
    split
    · step as ⟨bit1, hbit1'⟩
      step with wideVartime_square_repr W acc p inv h8 hN hW hinv hodd _ hacc as ⟨acc1, hacc1⟩
      step as ⟨i, hi⟩
      have hiN : i.val < N.val := by
        rw [hi]; have : bit1.val < 64 * N.val := by scalar_tac
        omega
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hd : i4.val = val exponent / 2^bit1.val % 2 := by
        have h1 : i1.val = val exponent / 2^(64*i.val) % 2^64 := by
          rw [hi1, getElem_eq_getD _ _ (by simp; omega)]
          exact (limbSum_limb _ _ _ hiN).symm
        rw [hi4, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hi3,
          Nat.shiftRight_eq_div_pow, h1, bit_digit _ _ _ (by rw [hi2]; omega), hi, hi2,
          Nat.div_add_mod]
      have hsplit : val exponent / 2^bit1.val
          = 2 * (val exponent / 2^bit.val) + i4.val := by
        rw [hd, show bit.val = bit1.val + 1 by scalar_tac, pow_succ, ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (val exponent / 2^bit1.val) 2
        omega
      split
      · rename_i h1
        have h1v : i4.val = 1 := by rw [h1]; rfl
        step with wideVartime_mul_repr W acc1 base p inv h8 hN hW hinv hodd _ _ hacc1 hbase
          as ⟨acc2, hacc2⟩
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [hacc2, hsplit, h1v, pow_succ, pow_mul, sq, mul_pow]
      · rename_i h1
        have h0v : i4.val = 0 := by
          have : i4.val < 2 := by rw [hd]; exact Nat.mod_lt _ (by norm_num)
          have : i4.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        rw [WP.spec_ok]
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        rw [hacc1, hsplit, h0v, add_zero, pow_mul, sq, mul_pow]
    · have : bit.val = 1 := by scalar_tac
      rw [WP.spec_ok]
      rw [this, pow_one] at hacc
      exact hacc
  · exact ⟨hbit1, hbit, hacc⟩

/-- **`pow_bits`**: for an exponent `e` of `bits ≥ 2` bits and the Montgomery form of `B`, the
Montgomery form of `B^(e / 2)`: every bit of `e` but bit `0`. -/
theorem wideVartime_pow_bits_spec {N : Std.Usize} (W : Std.Usize)
    (base exponent : Array Std.U64 N) (bits : Std.Usize) (p : Array Std.U64 N)
    (inv : Array Std.U64 8#usize) (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hN128 : N.val ≤ 128)
    (hW : W.val = 2 * N.val) (hinv : (words p.val 0 8 * val inv + 1) % 2^512 = 0)
    (hodd : val p % 2 = 1) (B : Nat) (hbase : val base = B * R N % val p)
    (hb2 : 2 ≤ bits.val) (hbits : bits.val ≤ 64 * N.val) (hlt : val exponent < 2^bits.val)
    (hge : 2^(bits.val - 1) ≤ val exponent) :
    wide.pow_bits W base exponent bits p inv ⦃ r => val r = B^(val exponent / 2) * R N % val p ⦄ := by
  unfold wide.pow_bits
  rw [wideVartime_word_bits_eq]
  step
  step as ⟨i, hi⟩
  step
  step as ⟨bit, hbit⟩
  have he1 : val exponent / 2^bit.val = 1 := by
    rw [hbit]
    have h2 : val exponent < 2 * 2^(bits.val - 1) := by
      rw [← pow_succ', show bits.val - 1 + 1 = bits.val by omega]; exact hlt
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  exact wideVartime_pow_bits_loop_spec W base exponent p inv h8 hN hW hinv hodd B hbase base bit
    (by scalar_tac) (by scalar_tac) (by rw [he1, pow_one]; exact hbase)

/-- The last step of `pow_vartime`: Montgomery's product of the form of `B^(2 (e / 2))` with
`B^(e mod 2)` (the plain base or `1`) is `B^e mod p`. -/
theorem wideVartime_last {N : Std.Usize} (P B E s y r : Nat) (hodd : P % 2 = 1) (hr : r < P)
    (hs : s = B^(E / 2) * B^(E / 2) * R N % P) (hy : y = B^(E % 2))
    (h : r * R N % P = s * y % P) : r = B^E % P := by
  have h' : r * R N % P = B^E * R N % P := by
    rw [h, hs, hy, Nat.mod_mul_mod]
    congr 1
    conv_rhs => rw [← Nat.div_add_mod E 2, pow_add, pow_mul, sq]
    ring
  have := cancel_r (N := N) _ _ _ hodd h'
  rwa [Nat.mod_eq_of_lt hr] at this

/-- **`pow_vartime`** returns `base^exponent mod p` for an odd `p ≥ 3` and `base` below it, and
`None` for every other `p` and `base`. -/
theorem wide_pow_vartime_spec {N : Std.Usize} (W : Std.Usize) (p base exponent : Array Std.U64 N)
    (h8 : N.val % 8 = 0) (hN : 8 ≤ N.val) (hN128 : N.val ≤ 128) (hW : W.val = 2 * N.val) :
    wide.pow_vartime W p base exponent ⦃ r => match r with
      | none => ¬ (val p % 2 = 1 ∧ 3 ≤ val p ∧ val base < val p)
      | some x => val p % 2 = 1 ∧ 3 ≤ val p ∧ val base < val p ∧
          val x = val base ^ val exponent % val p ⦄ := by
  unfold wide.pow_vartime
  rw [wideReduce_row_digits_eq, max_public_limbs_eq]
  step
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_ok]
  step
  step
  step as ⟨i, hi⟩
  step
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hp2 : val p % 2 = i2.val := by
    rw [hi2, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hi1,
      getElem_eq_getD, ← val_mod_word p (by omega), Nat.mod_mod_of_dvd _ (by norm_num)]
  split
  · rename_i h0
    have : i2.val = 0 := by rw [h0]; rfl
    rw [WP.spec_ok]
    omega
  · rename_i h0
    have hodd : val p % 2 = 1 := by
      have : i2.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have : val p % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    step with bit_length_spec p hN128 as ⟨i3, hi3a, hi3b, hi3c⟩
    split
    · rename_i hlt
      rw [WP.spec_ok]
      have : i3.val < 2 := by scalar_tac
      have h21 : 2^i3.val ≤ 2^1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h21
      omega
    · rename_i hlt
      have hp3 : 3 ≤ val p := by
        have h2 : 2 ≤ i3.val := by scalar_tac
        have := hi3c (by omega)
        have : 2^1 ≤ 2^(i3.val - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      step with wide_less_spec base p as ⟨b1, hb1⟩
      split
      · rename_i hb
        have hBP : val base < val p := by simpa [hb] using hb1
        step with wide_digits_spec p 0#usize (by simp; omega) as ⟨a, ha, _⟩
        have hpa : val a % 2 = 1 := by
          have s := wideReduce_limbSum_split p.val 8 (N.val - 8)
          rw [show 8 + (N.val - 8) = N.val by omega] at s
          rw [ha]
          unfold words
          rw [List.drop_zero]
          unfold val at hodd
          rw [s] at hodd
          omega
        step with wide_neg_inverse_digits_spec a hpa as ⟨inv, hinv⟩
        have hinv' : (words p.val 0 8 * val inv + 1) % 2^512 = 0 := by
          rw [← ha]; exact hinv
        step with bit_length_spec exponent hN128 as ⟨bits, hbs1, hbs2, hbs3⟩
        step as ⟨x, back, hx, hback⟩
        have hunit : val (back 1#u64) = 1 := by rw [hback, val_unit (by omega)]; rfl
        split
        · rename_i hb2
          split
          · rename_i hb0
            rw [WP.spec_ok]
            have : bits.val = 0 := by rw [hb0]; rfl
            rw [this, pow_zero] at hbs2
            have he : val exponent = 0 := by omega
            refine ⟨hodd, hp3, hBP, ?_⟩
            rw [hunit, he, pow_zero, Nat.mod_eq_of_lt (by omega)]
          · rename_i hb0
            rw [WP.spec_ok]
            have h1 : bits.val = 1 := by
              have : bits.val ≠ 0 := fun h => hb0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
              scalar_tac
            rw [h1] at hbs2 hbs3
            have he : val exponent = 1 := by have := hbs3 (by norm_num); simp at this hbs2; omega
            refine ⟨hodd, hp3, hBP, ?_⟩
            rw [he, pow_one, Nat.mod_eq_of_lt hBP]
        · rename_i hb2
          step with wide_to_montgomery_spec base p h8 hN hN128 hp3 hBP as ⟨mt, hmt⟩
          step with wideVartime_pow_bits_spec W mt exponent bits p inv h8 hN hN128 hW hinv' hodd
            (val base) hmt (by scalar_tac) hbs1 hbs2 (hbs3 (by scalar_tac)) as ⟨pw, hpw⟩
          step with wideVartime_square_repr W pw p inv h8 hN hW hinv' hodd _ hpw as ⟨sq, hsq⟩
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          have he2 : i5.val = val exponent % 2 := by
            rw [hi5, UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hi4,
              getElem_eq_getD, ← val_mod_word exponent (by omega), Nat.mod_mod_of_dvd _ (by norm_num)]
          split
          · rename_i h1
            have h1v : i5.val = 1 := by rw [h1]; rfl
            step with wide_mont_mul_spec W sq base p inv h8 hN hW hinv'
              (by rw [hsq]; exact Nat.mod_lt _ (by omega)) as ⟨r, hr1, hr2⟩
            refine ⟨hodd, hp3, hBP, ?_⟩
            exact wideVartime_last _ _ _ _ _ _ hodd hr1 hsq (by rw [← he2, h1v, pow_one]) hr2
          · rename_i h1
            have h0v : i5.val = 0 := by
              have : i5.val < 2 := by rw [he2]; exact Nat.mod_lt _ (by norm_num)
              have : i5.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
              omega
            step with wide_mont_mul_spec W sq (back 1#u64) p inv h8 hN hW hinv'
              (by rw [hsq]; exact Nat.mod_lt _ (by omega)) as ⟨r, hr1, hr2⟩
            refine ⟨hodd, hp3, hBP, ?_⟩
            exact wideVartime_last _ _ _ _ _ _ hodd hr1 hsq (by rw [hunit, ← he2, h0v, pow_zero])
              hr2
      · rename_i hb
        rw [WP.spec_ok]
        have : ¬ val base < val p := by simpa [hb] using hb1
        omega

end ecc_field
