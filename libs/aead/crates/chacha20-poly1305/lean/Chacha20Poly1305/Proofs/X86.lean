import Chacha20Poly1305.Proofs.Neon
import Chacha20Poly1305.X86.Funs

/-!
# The x86_64 extraction

On x86_64, `xor_keystream` and `first_half_block` pick the portable code (`Chacha20Poly1305.X86`).
Both match the NEON proofs' statements, so every caller's proof holds on x86_64 too: the
portable keystream through `xor_keystream_portable_spec`, and the portable first half block,
proved here, as the first 32 octets of section 2.3's block.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305
open Chacha20Poly1305.ChaCha20 Chacha20Poly1305.Keystream

namespace Chacha20Poly1305.X86

theorem le_bytes_val (x : Std.U32) :
    (core.num.U32.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
  simp [core.num.U32.to_le_bytes]

theorem first_half_block_portable_loop_spec (s : Array Std.U32 16#usize)
    (out : Array Std.U8 32#usize) (j : Std.Usize) (hj : j.val ≤ 8)
    (h : ∀ k < 4 * j.val, out.val[k]! = ser s k) :
    chacha20.first_half_block_portable_loop s out j ⦃ r => ∀ k < 32, r.val[k]! = ser s k ⦄ := by
  unfold chacha20.first_half_block_portable_loop
  apply loop.spec_decr_nat (fun (p : Array Std.U8 32#usize × Std.Usize) => 8 - p.2.val)
    (fun p => p.2.val ≤ 8 ∧ ∀ k < 4 * p.2.val, p.1.val[k]! = ser s k)
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold chacha20.first_half_block_portable_loop.body
    split
    · rename_i hlt
      have hi8 : i.val < 8 := by scalar_tac
      clear hlt
      simp only [lift, bind_ok]
      step as ⟨i1, hi1⟩
      step as ⟨b0, hb0⟩
      step as ⟨i3, hi3⟩
      step as ⟨t1, ht1⟩
      step as ⟨b1, hb1⟩
      step as ⟨i5, hi5⟩
      step as ⟨t2, ht2⟩
      step as ⟨b2, hb2⟩
      step as ⟨i7, hi7⟩
      step as ⟨t3, ht3⟩
      step as ⟨b3, hb3⟩
      step as ⟨i9, hi9⟩
      step as ⟨t4, ht4⟩
      step as ⟨i10, hi10⟩
      have hw : ∀ m < 4, ((core.num.U32.to_le_bytes i1).val)[m]! = ser s (4 * i.val + m) := by
        intro m hm
        rw [le_bytes_val, hi1, ← getElem!_pos s.val i.val (by simp; omega)]
        have := octet_ser s (4 * i.val + m) (by omega)
        rwa [show (4 * i.val + m) / 4 = i.val by omega,
          show (4 * i.val + m) % 4 = m by omega] at this
      have e0 : b0 = ser s (4 * i.val) := by
        rw [hb0, ← getElem!_pos _ 0 (by simp), hw 0 (by omega), Nat.add_zero]
      have e1 : b1 = ser s (4 * i.val + 1) := by
        rw [hb1, ← getElem!_pos _ 1 (by simp), hw 1 (by omega)]
      have e2 : b2 = ser s (4 * i.val + 2) := by
        rw [hb2, ← getElem!_pos _ 2 (by simp), hw 2 (by omega)]
      have e3 : b3 = ser s (4 * i.val + 3) := by
        rw [hb3, ← getElem!_pos _ 3 (by simp), hw 3 (by omega)]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [hi10] at hk
      simp only [ht4, ht3, ht2, ht1, Array.set_val_eq]
      rw [getElem!_set' _ _ _ _ (by simp; omega), getElem!_set' _ _ _ _ (by simp; omega),
        getElem!_set' _ _ _ _ (by simp; omega), getElem!_set' _ _ _ _ (by simp; omega)]
      rw [hi9, hi7, hi5, hi3]
      split
      · rename_i e; subst e; rw [e3]
      split
      · rename_i e; subst e; rw [e2]
      split
      · rename_i e; subst e; rw [e1]
      split
      · rename_i e; rw [e0, e]
      · exact ht k (by omega)
    · simp only [WP.spec_ok]
      intro k hk
      exact ht k (by scalar_tac)
  · exact ⟨hj, h⟩

/-- The portable first half block: octets 0 to 31 of section 2.3's block. -/
@[step] theorem first_half_block_portable_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    chacha20.first_half_block_portable key counter nonce ⦃ out =>
      ∀ i < 32, out.val[i]! = serS (blockW key counter nonce) i ⦄ := by
  unfold chacha20.first_half_block_portable
  step with block_state_spec key counter nonce as ⟨s, hs⟩
  step with first_half_block_portable_loop_spec s _ 0#usize (by simp) (by simp) as ⟨o, ho⟩
  step with wipe_u32_spec s
  intro i hi
  rw [ho i hi, ser_eq s _ hs i (by omega)]
  rfl

/-- `xor_keystream` on x86_64: the portable keystream. -/
@[step] theorem xor_keystream_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) (buf : Slice Std.U8)
    (hfit : counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32) :
    x86.chacha20.xor_keystream key counter nonce buf ⦃ r =>
      r.length = buf.length ∧
        ∀ k < buf.length, r.val[k]! = buf.val[k]! ^^^ ks key counter nonce k ⦄ := by
  unfold x86.chacha20.xor_keystream
  step as ⟨b, hb⟩
  have hl : (Slice.len buf).val = buf.length := by simp
  rw [hb, hl, decide_eq_true hfit]
  step
  exact xor_keystream_portable_spec key counter nonce buf hfit

/-- `first_half_block` on x86_64: the portable first half block. -/
@[step] theorem first_half_block_spec (key : Array Std.U32 8#usize) (counter : Std.U32)
    (nonce : Array Std.U32 3#usize) :
    x86.chacha20.first_half_block key counter nonce ⦃ out =>
      ∀ i < 32, out.val[i]! = serS (blockW key counter nonce) i ⦄ := by
  unfold x86.chacha20.first_half_block
  exact first_half_block_portable_spec key counter nonce

end Chacha20Poly1305.X86
