/-
`ecc_field::Choice` as ecc-25519 uses it: a mask word, all zeros or all ones, that stands for a
proposition. Every operation keeps it a mask, so selections stay branch-free.
-/
import Ecc25519.Proofs.Basic
import EccField.Proofs.Limbs
import EccField.Proofs.MontBase
import EccField.Proofs.Choice

open Aeneas Aeneas.Std Result

namespace ecc_25519

open _root_.ecc_field (IsMask)

/-- `c` is a mask that is set exactly when `P` holds. -/
def Ch (c : _root_.ct_choice.choice.Choice) (P : Prop) : Prop := IsMask c ∧ (c.val ≠ 0 ↔ P)

theorem mask_cases {c : Std.U64} (h : IsMask c) : c.val = 0 ∨ c.val = 2 ^ 64 - 1 := h

theorem choice_from_eq_spec (a b : Std.U64) :
    _root_.ct_choice.choice.Choice.from_eq a b ⦃ c => IsMask c ∧ (c.val ≠ 0 ↔ a = b) ⦄ :=
  _root_.ecc_field.choice_from_eq_spec a b

theorem ch_from_eq_spec (a b : Std.U64) :
    _root_.ct_choice.choice.Choice.from_eq a b ⦃ c => Ch c (a.val = b.val) ⦄ :=
  WP.spec_mono (choice_from_eq_spec a b) fun c ⟨hm, h⟩ =>
    ⟨hm, h.trans ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩⟩

theorem ch_from_bit_spec (bit : Std.U64) (h : bit.val ≤ 1) :
    _root_.ct_choice.choice.Choice.from_bit bit ⦃ c => Ch c (bit.val = 1) ⦄ :=
  _root_.ecc_field.choice_from_bit_spec bit h

theorem ch_or_spec {a b : _root_.ct_choice.choice.Choice} {P Q : Prop} (ha : Ch a P)
    (hb : Ch b Q) : _root_.ct_choice.choice.Choice.or a b ⦃ c => Ch c (P ∨ Q) ⦄ := by
  unfold _root_.ct_choice.choice.Choice.or
  simp only [lift, bind_ok, WP.spec_ok]
  obtain ⟨ma, ea⟩ := ha; obtain ⟨mb, eb⟩ := hb
  unfold Ch IsMask
  rw [UScalar.val_or]
  rcases mask_cases ma with h1 | h1 <;> rcases mask_cases mb with h2 | h2 <;>
    simp only [h1, h2] at ea eb ⊢ <;> norm_num at ea eb ⊢ <;> tauto

theorem ch_and_spec {a b : _root_.ct_choice.choice.Choice} {P Q : Prop} (ha : Ch a P)
    (hb : Ch b Q) : _root_.ct_choice.choice.Choice.and a b ⦃ c => Ch c (P ∧ Q) ⦄ := by
  unfold _root_.ct_choice.choice.Choice.and
  simp only [lift, bind_ok, WP.spec_ok]
  obtain ⟨ma, ea⟩ := ha; obtain ⟨mb, eb⟩ := hb
  unfold Ch IsMask
  rw [UScalar.val_and]
  rcases mask_cases ma with h1 | h1 <;> rcases mask_cases mb with h2 | h2 <;>
    simp only [h1, h2] at ea eb ⊢ <;> norm_num at ea eb ⊢ <;> tauto

theorem ch_complement_spec {a : _root_.ct_choice.choice.Choice} {P : Prop} (ha : Ch a P) :
    _root_.ct_choice.choice.Choice.complement a ⦃ c => Ch c (¬ P) ⦄ := by
  unfold _root_.ct_choice.choice.Choice.complement
  simp only [lift, bind_ok, WP.spec_ok]
  obtain ⟨ma, ea⟩ := ha
  unfold Ch IsMask
  have hv : (~~~ a).val = 2 ^ 64 - 1 - a.val := by
    have := _root_.ecc_field.not_val a; omega
  rw [hv]
  rcases mask_cases ma with h1 | h1 <;> simp only [h1] at ea ⊢ <;> norm_num at ea ⊢ <;> tauto

theorem ch_to_bool_spec {a : _root_.ct_choice.choice.Choice} {P : Prop} (ha : Ch a P) :
    _root_.ct_choice.choice.Choice.to_bool a ⦃ b => (b = true ↔ P) ⦄ := by
  unfold _root_.ct_choice.choice.Choice.to_bool
  simp only [WP.spec_ok]
  rw [← ha.2]
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h e; exact h (UScalar.eq_of_val_eq (by simpa using e))
  · intro h e; exact h (by rw [e]; rfl)

theorem ch_mask_spec (a : _root_.ct_choice.choice.Choice) :
    _root_.ct_choice.choice.Choice.mask a ⦃ m => m = a ⦄ := by
  unfold _root_.ct_choice.choice.Choice.mask; simp

end ecc_25519
