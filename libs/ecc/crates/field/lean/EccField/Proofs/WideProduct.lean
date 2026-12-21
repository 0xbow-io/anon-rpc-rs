/-
`src/wide.rs`'s full products: `product` (operand scanning, eight digits of `b` a row) and
`square` (each pair of distinct digits once, doubled, plus the squares of the digits).
-/
import EccField.Proofs.WideRow

open Aeneas Aeneas.Std Result

namespace ecc_field

set_option exponentiation.threshold 1024

/-- Words of `l` that are all zero from `lo` on have value zero. -/
theorem wideProduct_words_zero (l : List Std.U64) (lo n : Nat)
    (h : ∀ k, lo ≤ k → l.getD k 0#u64 = 0#u64) : words l lo n = 0 := by
  unfold words
  apply wideRow_limbSum_eq_zero
  intro j _
  rw [words_getD]
  exact h _ (by omega)

/-- The loop of `product`: after the blocks below `i`, `t` holds `a` times the low `i` words of
`b`, with every word from `i + N` on still zero. -/
theorem wideProduct_product_loop_spec {N W : Std.Usize} (a b : Array Std.U64 N)
    (t : Array Std.U64 W) (i : Std.Usize) (h8 : N.val % 8 = 0) (hW : W.val = 2 * N.val)
    (hi : i.val ≤ N.val) (hi8 : i.val % 8 = 0) (hv : val t = val a * limbSum b.val i.val)
    (hz : ∀ k, i.val + N.val ≤ k → t.val.getD k 0#u64 = 0#u64) :
    wide.product_loop a b t i ⦃ r => val r = val a * val b ⦄ := by
  unfold wide.product_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U64 W × Std.Usize) => N.val - y.2.val)
    (fun y => y.2.val ≤ N.val ∧ y.2.val % 8 = 0 ∧ val y.1 = val a * limbSum b.val y.2.val ∧
      ∀ k, y.2.val + N.val ≤ k → y.1.val.getD k 0#u64 = 0#u64)
  · rintro ⟨t, i⟩ ⟨hi, hi8, hv, hz⟩
    simp only at hi hi8 hv hz ⊢
    unfold wide.product_loop.body
    rw [wideRow_row_digits]
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      have hi8' : i.val + 8 ≤ N.val := by omega
      step with wide_digits_spec b i hi8' as ⟨d, hd, hdk⟩
      step with wide_row_spec t i a d 0#usize (Array.repeat 8#usize 0#u64) (by omega)
        (by simp) as ⟨acc, t1, hv1, hf1⟩
      step as ⟨i1, hi1⟩
      step with wide_place_spec t1 i1 acc (by omega) as ⟨t2, hv2, hf2⟩
      step as ⟨i2, hi2⟩
      have hw0 : words t1.val i1.val 8 = 0 := by
        apply wideProduct_words_zero
        intro k hk
        rw [hf1 k (Or.inr (by omega))]
        exact hz k (by omega)
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · rw [hw0, mul_zero, add_zero] at hv2
        simp only [val_repeat_zero, limbSum_zero, add_zero, mul_zero, Nat.sub_zero] at hv1
        rw [hi2, wideRow_limbSum_add, ← hd, hi1] at *
        rw [hv] at hv1
        unfold val at hv1 hv2 ⊢
        zify at hv1 hv2 ⊢
        linear_combination hv2 + hv1
      · intro k hk
        rw [hf2 k (Or.inr (by omega)), hf1 k (Or.inr (by omega))]
        exact hz k (by omega)
    · have hiN : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only
      rw [hv, hiN]
      rfl
  · exact ⟨hi, hi8, hv, hz⟩

/-- The squares of the low `i` words of `l`, each at twice its word's weight. -/
def wideProduct_squares (l : List Std.U64) (i : Nat) : Nat :=
  ∑ m ∈ Finset.range i, (l.getD m 0#u64).val * (l.getD m 0#u64).val * 2^(128*m)

theorem wideProduct_squares_succ (l : List Std.U64) (i : Nat) :
    wideProduct_squares l (i+1)
      = wideProduct_squares l i + (l.getD i 0#u64).val * (l.getD i 0#u64).val * 2^(128*i) := by
  simp [wideProduct_squares, Finset.sum_range_succ]

/-- The squares of a block's eight digits. -/
def wideProduct_sq8 (d : Array Std.U64 8#usize) : Nat :=
  ∑ k ∈ Finset.range 8, (d.val.getD k 0#u64).val * (d.val.getD k 0#u64).val * 2^(128*k)

theorem wideProduct_squares_add8 (l : List Std.U64) (i : Nat) (d : Array Std.U64 8#usize)
    (hd : ∀ k < 8, d.val.getD k 0#u64 = l.getD (i + k) 0#u64) :
    wideProduct_squares l (i + 8) = wideProduct_squares l i + 2^(128*i) * wideProduct_sq8 d := by
  simp only [wideProduct_sq8, show i + 8 = i + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring,
    wideProduct_squares_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd 4 (by decide),
    hd 5 (by decide), hd 6 (by decide), hd 7 (by decide)]
  simp only [add_zero]
  ring

/-- The eight-digit identity: twice the corner plus the squares of the digits is the square of
the block. -/
theorem wideProduct_corner_square (d : Array Std.U64 8#usize) :
    2 * cornerSum d + wideProduct_sq8 d = val d * val d := by
  rw [wideRow_cornerSum, val_eight]
  simp only [wideProduct_sq8, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The loop of `square`: after the blocks below `i`, twice `t` plus the square of the low `i`
words of `a` and their digits' squares is twice `a` times those words; every word from `i + N`
on is still zero. -/
theorem wideProduct_square_loop_spec {N W : Std.Usize} (a : Array Std.U64 N)
    (t : Array Std.U64 W) (i : Std.Usize) (h8 : N.val % 8 = 0) (hW : W.val = 2 * N.val)
    (hi : i.val ≤ N.val) (hi8 : i.val % 8 = 0)
    (hv : 2 * val t + limbSum a.val i.val * limbSum a.val i.val + wideProduct_squares a.val i.val
      = 2 * val a * limbSum a.val i.val)
    (hz : ∀ k, i.val + N.val ≤ k → t.val.getD k 0#u64 = 0#u64) :
    wide.square_loop a t i ⦃ r => 2 * val r + wideProduct_squares a.val N.val = val a * val a ⦄ := by
  unfold wide.square_loop
  apply loop.spec_decr_nat (fun (y : Array Std.U64 W × Std.Usize) => N.val - y.2.val)
    (fun y => y.2.val ≤ N.val ∧ y.2.val % 8 = 0 ∧
      2 * val y.1 + limbSum a.val y.2.val * limbSum a.val y.2.val
          + wideProduct_squares a.val y.2.val = 2 * val a * limbSum a.val y.2.val ∧
      ∀ k, y.2.val + N.val ≤ k → y.1.val.getD k 0#u64 = 0#u64)
  · rintro ⟨t, i⟩ ⟨hi, hi8, hv, hz⟩
    simp only at hi hi8 hv hz ⊢
    unfold wide.square_loop.body
    rw [wideRow_row_digits]
    split
    · rename_i hlt
      have hlt' : i.val < N.val := by scalar_tac
      have hi8' : i.val + 8 ≤ N.val := by omega
      step with wide_digits_spec a i hi8' as ⟨d, hd, hdk⟩
      step as ⟨i1, hi1⟩
      step with wide_corner_spec t i1 d (by omega) as ⟨acc, t1, hv1, hf1⟩
      step as ⟨i2, hi2⟩
      step with wide_row_spec t1 i a d i2 acc (by omega) (by omega) as ⟨acc1, t2, hv2, hf2⟩
      step as ⟨i3, hi3⟩
      step with wide_place_spec t2 i3 acc1 (by omega) as ⟨t3, hv3, hf3⟩
      have hw0 : words t2.val i3.val 8 = 0 := by
        apply wideProduct_words_zero
        intro k hk
        rw [hf2 k (Or.inr (by omega)), hf1 k (Or.inr (by omega))]
        exact hz k (by omega)
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · rw [hw0, mul_zero, add_zero] at hv3
        have hsq := wideProduct_squares_add8 a.val i.val d hdk
        have hcs := wideProduct_corner_square d
        have hle := wideRow_limbSum_mono a.val (i.val + 8) N.val (by omega)
        have hA8 : limbSum a.val (i.val + 8) = limbSum a.val i.val + 2^(64*i.val) * val d := by
          rw [wideRow_limbSum_add, hd]
        simp only [hi1, hi2, hi3] at hv1 hv2 hv3 ⊢
        rw [hsq]
        rw [hA8] at hle hv2 ⊢
        have hvN : val a = limbSum a.val N.val := rfl
        rw [hvN] at hv ⊢
        zify [hle] at hv1 hv2 hv3 hv hcs ⊢
        linear_combination 2 * hv3 + 2 * hv2 + 2 * hv1 + hv + (2:ℤ)^(128*i.val) * hcs
      · intro k hk
        rw [hf3 k (Or.inr (by omega)), hf2 k (Or.inr (by omega)), hf1 k (Or.inr (by omega))]
        exact hz k (by omega)
    · have hiN : i.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only
      rw [hiN] at hv
      unfold val at hv ⊢
      linarith
  · exact ⟨hi, hi8, hv, hz⟩

/-- A word shifted left by one with a bit `s` in the freed low bit, and the bit it pushes out. -/
theorem wideProduct_shl_or_bit (a s : Nat) (ha : a < 2^64) (hs : s ≤ 1) :
    (a <<< 1 % U64.size ||| s) + 2^64 * (a >>> 63) = 2 * a + s := by
  have hlow : (a <<< 1 % U64.size ||| s) = a <<< 1 % U64.size + s := by
    rw [u64_size_eq, Nat.shiftLeft_eq]
    have hbit : s < 2^1 := by omega
    have : a * 2^1 % 2^64 = 2^1 * (a % 2^63) := by omega
    rw [this, ← Nat.two_pow_add_eq_or_of_lt hbit]
  rw [hlow]
  have := shl_one a ha
  omega

/-- The loop of `double_with_squares`: the words below `2k` are twice the old ones plus the
squares of the low `k` words of `a`, with the bit shifted out and the carry at word `2k`. -/
theorem wideProduct_dws_loop_spec {N W : Std.Usize} (a : Array Std.U64 N)
    (t0 t : Array Std.U64 W) (shifted carry : Std.U64) (k : Std.Usize) (hW : W.val = 2 * N.val)
    (hk : k.val ≤ N.val) (hs : shifted.val ≤ 1) (hc : carry.val ≤ 1)
    (hinv : limbSum t.val (2 * k.val) + 2^(128*k.val) * (shifted.val + carry.val)
      = 2 * limbSum t0.val (2 * k.val) + wideProduct_squares a.val k.val)
    (hfr : ∀ j, 2 * k.val ≤ j → t.val.getD j 0#u64 = t0.val.getD j 0#u64) :
    wide.double_with_squares_loop t a shifted carry k ⦃ r =>
      ∃ s, val r + 2^(64*W.val) * s = 2 * val t0 + wideProduct_squares a.val N.val ⦄ := by
  unfold wide.double_with_squares_loop
  apply loop.spec_decr_nat
    (fun (y : Array Std.U64 W × Std.U64 × Std.U64 × Std.Usize) => N.val - y.2.2.2.val)
    (fun y => y.2.2.2.val ≤ N.val ∧ y.2.1.val ≤ 1 ∧ y.2.2.1.val ≤ 1 ∧
      limbSum y.1.val (2 * y.2.2.2.val) + 2^(128*y.2.2.2.val) * (y.2.1.val + y.2.2.1.val)
        = 2 * limbSum t0.val (2 * y.2.2.2.val) + wideProduct_squares a.val y.2.2.2.val ∧
      ∀ j, 2 * y.2.2.2.val ≤ j → y.1.val.getD j 0#u64 = t0.val.getD j 0#u64)
  · rintro ⟨t, shifted, carry, k⟩ ⟨hk, hs, hc, hinv, hfr⟩
    simp only at hk hs hc hinv hfr ⊢
    unfold wide.double_with_squares_loop.body
    split
    · rename_i hlt
      have hlt' : k.val < N.val := by scalar_tac
      step as ⟨ak, hak⟩
      step as ⟨low, high, hm⟩
      step as ⟨i1, hi1⟩
      step as ⟨x0, hx0⟩
      step as ⟨i2, hi2⟩
      step as ⟨x1, hx1⟩
      step as ⟨i3, hi3, hi3b⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, carry1, hc1, hc1b⟩
      step as ⟨t1, ht1⟩
      step as ⟨i6, hi6, hi6b⟩
      step as ⟨i7, hi7, hi7b⟩
      step as ⟨i8, hi8⟩
      step as ⟨i9, carry2, hc2, hc2b⟩
      step as ⟨i10, hi10⟩
      step as ⟨a1, ha1⟩
      step as ⟨sh1, hsh1, hsh1b⟩
      step as ⟨k1, hk1⟩
      have x0v : x0.val = (t0.val.getD (2 * k.val) 0#u64).val := by
        rw [hx0, getElem_eq_getD, hi1, hfr _ (le_refl _)]
      have x1v : x1.val = (t0.val.getD (2 * k.val + 1) 0#u64).val := by
        rw [hx1, getElem_eq_getD, hi2, hi1, hfr _ (by omega)]
      have akv : ak.val = (a.val.getD k.val 0#u64).val := by rw [hak, getElem_eq_getD]
      have w0 : i4.val + 2^64 * (x0.val >>> 63) = 2 * x0.val + shifted.val := by
        rw [hi4, UScalar.val_or, hi3]
        exact wideProduct_shl_or_bit _ _ (u64_lt x0) hs
      have w1 : i8.val + 2^64 * (x1.val >>> 63) = 2 * x1.val + x0.val >>> 63 := by
        rw [hi8, UScalar.val_or, hi6, hi7]
        exact shl_or _ _ (u64_lt x1) (u64_lt x0)
      have hsh : sh1.val ≤ 1 := by rw [hsh1]; exact shr_bit _ (u64_lt x1)
      have hlenW : t.val.length = W.val := by simp
      have hL : limbSum a1.val (2 * k1.val) = limbSum t.val (2 * k.val)
          + i5.val * 2^(64*(2*k.val)) + i9.val * 2^(64*(2*k.val+1)) := by
        rw [ha1, ht1, Array.set_val_eq, Array.set_val_eq, hk1, hi10, hi1,
          show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by ring,
          limbSum_set _ _ _ (by simp; omega), limbSum_set _ _ _ (by omega)]
      have hT : limbSum t0.val (2 * k1.val) = limbSum t0.val (2 * k.val)
          + x0.val * 2^(64*(2*k.val)) + x1.val * 2^(64*(2*k.val+1)) := by
        rw [hk1, show 2 * (k.val + 1) = 2 * k.val + 1 + 1 by ring, limbSum_succ, limbSum_succ,
          x0v, x1v]
      have hD : wideProduct_squares a.val k1.val
          = wideProduct_squares a.val k.val + ak.val * ak.val * 2^(128*k.val) := by
        rw [hk1, wideProduct_squares_succ, akv]
      refine ⟨by omega, hsh, hc2b, ?_, ?_, by omega⟩
      · rw [hL, hT, hD, hk1, hsh1]
        generalize x0.val >>> 63 = q0 at w0 w1
        generalize x1.val >>> 63 = q1 at w1 ⊢
        simp only [add_zero, zero_add] at hm
        zify at hinv hc1 hc2 hm w0 w1 ⊢
        linear_combination hinv + (2:ℤ)^(128*k.val) * hc1 + (2:ℤ)^(128*k.val) * 2^64 * hc2
          + (2:ℤ)^(128*k.val) * hm + (2:ℤ)^(128*k.val) * w0
          + (2:ℤ)^(128*k.val) * 2^64 * w1
      · intro j hj
        rw [ha1, wideRow_set_getD _ _ _ _ (by omega), ht1, wideRow_set_getD _ _ _ _ (by omega)]
        exact hfr j (by omega)
    · have hkN : k.val = N.val := by scalar_tac
      rw [WP.spec_ok]
      simp only
      refine ⟨shifted.val + carry.val, ?_⟩
      unfold val
      rw [hW, show 64 * (2 * N.val) = 128 * N.val by ring, ← hkN]
      exact hinv
  · exact ⟨hk, hs, hc, hinv, hfr⟩

/-- **`double_with_squares`**: twice `t` plus the squares of `a`'s words, less a multiple of
`2^(64 W)`. -/
theorem wideProduct_dws_spec {N W : Std.Usize} (t : Array Std.U64 W) (a : Array Std.U64 N)
    (hW : W.val = 2 * N.val) :
    wide.double_with_squares t a ⦃ r =>
      ∃ s, val r + 2^(64*W.val) * s = 2 * val t + wideProduct_squares a.val N.val ⦄ := by
  unfold wide.double_with_squares
  step as ⟨i, hi⟩
  step
  exact wideProduct_dws_loop_spec a t t 0#u64 0#u64 0#usize hW (by simp) (by simp) (by simp)
    (by simp [limbSum_zero, wideProduct_squares]) (fun _ _ => rfl)

/-- A value with a multiple of `M` added that comes to below `M` is that value. -/
theorem wideProduct_no_high (R M X s : Nat) (h : R + M * s = X) (hX : X < M) : R = X := by
  rcases s with _ | s
  · simpa using h
  · have : M ≤ M * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- **`product`** is `a b` in `2N` words. -/
theorem wide_product_spec {N : Std.Usize} (W : Std.Usize) (a b : Array Std.U64 N)
    (h8 : N.val % 8 = 0) (hW : W.val = 2 * N.val) :
    wide.product W a b ⦃ t => val t = val a * val b ⦄ := by
  unfold wide.product
  rw [wideRow_row_digits]
  step as ⟨m, hm⟩
  step
  step as ⟨i, hi⟩
  step
  apply wideProduct_product_loop_spec a b _ 0#usize h8 hW (by simp) (by simp)
  · simp [val_repeat_zero, limbSum_zero]
  · intro k _
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-- **`square`** is `a a` in `2N` words. -/
theorem wide_square_spec {N : Std.Usize} (W : Std.Usize) (a : Array Std.U64 N)
    (h8 : N.val % 8 = 0) (hW : W.val = 2 * N.val) :
    wide.square W a ⦃ t => val t = val a * val a ⦄ := by
  unfold wide.square
  rw [wideRow_row_digits]
  step as ⟨m, hm⟩
  step
  step as ⟨i, hi⟩
  step
  step with wideProduct_square_loop_spec a (Array.repeat W 0#u64) 0#usize h8 hW (by simp) (by simp)
    (by simp [val_repeat_zero, limbSum_zero, wideProduct_squares])
    (by
      intro k _
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl) as ⟨t, ht⟩
  step with wideProduct_dws_spec t a hW as ⟨r, s, hs⟩
  have hA := val_lt a
  have hAA : val a * val a < 2^(64*W.val) := by
    rw [hW, show 64 * (2 * N.val) = 64 * N.val + 64 * N.val by ring, pow_add]
    exact Nat.mul_lt_mul'' hA hA
  rw [ht] at hs
  exact wideProduct_no_high _ _ _ _ hs hAA

end ecc_field
