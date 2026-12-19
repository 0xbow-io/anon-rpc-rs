/-
`is_contributory` of `src/lib.rs`: the all-zero check of RFC 7748 §6.1.
-/
import X25519.Proofs.LadderX25519

open Aeneas Aeneas.Std Result

namespace x25519

open _root_.ecc_25519

open Ecc25519 Ecc.Spec

theorem contributory_loop_spec (a : Array Std.U8 32#usize) (acc : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ 32) (hd : acc.val < 256)
    (hinv : acc.val = 0 ↔ ∀ k < i.val, (a.val.getD k 0#u8).val = 0) :
    x25519.is_contributory_loop a acc i ⦃ d =>
      d.val < 256 ∧ (d.val = 0 ↔ ∀ k < 32, (a.val.getD k 0#u8).val = 0) ⦄ := by
  unfold x25519.is_contributory_loop
  apply loop.spec_decr_nat (fun (x : Std.U64 × Std.Usize) => 32 - x.2.val)
    (fun x => x.2.val ≤ 32 ∧ x.1.val < 256 ∧
      (x.1.val = 0 ↔ ∀ k < x.2.val, (a.val.getD k 0#u8).val = 0))
  · rintro ⟨acc, i⟩ ⟨hi, hd, hinv⟩
    simp only at hi hd hinv ⊢
    unfold x25519.is_contributory_loop.body
    rw [field_bytes_eq]
    split
    · have hi32 : i.val < 32 := by scalar_tac
      simp only [lift, bind_ok]
      step*
      have ha : i1 = a.val.getD i.val 0#u8 := by
        rw [i1_post, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val < a.val.length by rw [a.property]; exact hi32)]; rfl
      have h4 : (core.convert.num.FromU64U8.from i1).val = i1.val := by
        rw [core.convert.num.FromU64U8.from_val_eq]
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [UScalar.val_or, h4]; exact Nat.or_lt_two_pow (n := 8) hd (u8_lt i1)
      · rw [UScalar.val_or, h4, Nat.or_eq_zero_iff, hinv]
        constructor
        · rintro ⟨h1, h2⟩ k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < i.val + 1 by scalar_tac) with hk' | hk'
          · exact h1 k hk'
          · subst hk'; rw [← ha]; exact h2
        · intro h
          refine ⟨fun k hk => h k (by scalar_tac), ?_⟩
          rw [ha]; exact h i.val (by scalar_tac)
    · simp only [WP.spec_ok]
      have : i.val = 32 := by scalar_tac
      rw [this] at hinv
      exact ⟨hd, hinv⟩
  · exact ⟨hi, hd, hinv⟩

/-- `is_contributory`: set exactly when the shared secret is not all zero octets, the check of
RFC 7748 §6.1. -/
theorem is_contributory_spec (shared : Array Std.U8 32#usize) :
    x25519.is_contributory shared ⦃ c => Ch c (∃ k < 32, (shared.val.getD k 0#u8).val ≠ 0) ⦄ := by
  unfold x25519.is_contributory
  step with contributory_loop_spec shared 0#u64 0#usize (by simp) (by simp) (by simp) as ⟨d, hd, hz⟩
  step with ch_from_eq_spec d 0#u64 as ⟨c, hc⟩
  apply WP.spec_mono (ch_complement_spec hc)
  intro c' hc'
  refine ⟨hc'.1, hc'.2.trans ?_⟩
  rw [hz]
  push Not
  rfl

end x25519
