/-
`src/wide.rs`'s full product: `product` (operand scanning, eight digits of `b` a row).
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

end ecc_field
