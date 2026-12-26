/-
`Choice` is ct-choice's (`libs/ct/lean`, `Ct.Proofs.Choice`). The theorems here restate its
specs in the form the curve proofs use: a `Choice` is a mask, all zeros or all ones (`IsMask`),
and each operation the curve crates call is the boolean operation on whether the mask is set.
-/
import EccField.Proofs.Limbs
import Ct.Proofs.Choice

open Aeneas Aeneas.Std Result WP

namespace ecc_field

theorem mask_cases {c : Std.U64} (h : IsMask c) : c = 0#u64 ∨ c = 18446744073709551615#u64 := by
  rcases h with h | h
  · exact Or.inl (UScalar.eq_of_val_eq (by rw [h]; rfl))
  · exact Or.inr (UScalar.eq_of_val_eq (by rw [h]; rfl))

/-- A mask keeps a word or clears it. -/
theorem mask_and (c x : Std.U64) (hc : IsMask c) :
    (c &&& x).val = if c.val = 0 then 0 else x.val := by
  rw [UScalar.val_and]
  rcases hc with h | h
  · rw [h]; simp
  · have hx := u64_lt x
    rw [h, ite_eq_right (by norm_num), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- ct-choice's choice of a flag is a mask, nonzero exactly for true. -/
theorem isMask_of_isChoice {c : Std.U64} {b : Bool} (h : ct_choice.IsChoice c b) :
    IsMask c ∧ (c.val ≠ 0 ↔ b = true) := by
  unfold ct_choice.IsChoice ct_choice.maskOf at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> simp [IsMask, h]

/-- A mask is ct-choice's choice of whether it is set. -/
theorem isChoice_of_isMask {c : Std.U64} (h : IsMask c) : ct_choice.IsChoice c (c.val != 0) := by
  unfold ct_choice.IsChoice ct_choice.maskOf
  rcases h with h | h <;> simp [h]

/-- `Choice::from_mask` of a mask keeps it. -/
theorem choice_from_mask_spec (m : Std.U64) (h : IsMask m) :
    ct_choice.choice.Choice.from_mask m ⦃ c => c = m ⦄ :=
  ct_choice.from_mask_spec m _ (isChoice_of_isMask h)

theorem choice_from_eq_spec (a b : Std.U64) :
    ct_choice.choice.Choice.from_eq a b ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ := by
  apply spec_mono (ct_choice.from_eq_spec a b)
  intro c hc
  obtain ⟨h1, h2⟩ := isMask_of_isChoice hc
  refine ⟨h1, h2.trans ?_⟩
  simp only [beq_iff_eq]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]⟩

/-- `Choice::from_bit` of a bit. -/
theorem choice_from_bit_spec (bit : Std.U64) (h : bit.val ≤ 1) :
    ct_choice.choice.Choice.from_bit bit ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ bit.val = 1) ⦄ := by
  apply spec_mono (ct_choice.from_bit_spec bit h)
  intro c hc
  obtain ⟨h1, h2⟩ := isMask_of_isChoice hc
  exact ⟨h1, h2.trans (by simp)⟩

theorem choice_to_bool_eq (c : ct_choice.choice.Choice) :
    ct_choice.choice.Choice.to_bool c = ok (decide (c.val ≠ 0)) := by
  unfold ct_choice.choice.Choice.to_bool
  rw [bne_zero]

theorem choice_complement_spec (c : ct_choice.choice.Choice) (hc : IsMask c) :
    ct_choice.choice.Choice.complement c ⦃ d => IsMask d ∧ (d.val = 0 ↔ c.val ≠ 0) ⦄ := by
  unfold ct_choice.choice.Choice.complement
  simp only [lift, bind_ok, WP.spec_ok]
  have hn : (~~~c).val = 2^64 - 1 - c.val := by
    show (~~~c.bv).toNat = 2^64 - 1 - c.bv.toNat
    rw [BitVec.toNat_not]
  unfold IsMask
  rcases hc with h | h
  · rw [hn, h]; exact ⟨Or.inr rfl, by norm_num⟩
  · rw [hn, h]; exact ⟨Or.inl (by norm_num), by norm_num⟩

theorem choice_and_spec (a b : ct_choice.choice.Choice) (ha : IsMask a) (hb : IsMask b) :
    ct_choice.choice.Choice.and a b ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a.val ≠ 0 ∧ b.val ≠ 0) ⦄ := by
  unfold ct_choice.choice.Choice.and
  rcases mask_cases ha with rfl | rfl <;> rcases mask_cases hb with rfl | rfl <;>
    simp [lift, IsMask]

theorem choice_or_spec (a b : ct_choice.choice.Choice) (ha : IsMask a) (hb : IsMask b) :
    ct_choice.choice.Choice.or a b ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a.val ≠ 0 ∨ b.val ≠ 0) ⦄ := by
  unfold ct_choice.choice.Choice.or
  rcases mask_cases ha with rfl | rfl <;> rcases mask_cases hb with rfl | rfl <;>
    simp [lift, IsMask]

end ecc_field
