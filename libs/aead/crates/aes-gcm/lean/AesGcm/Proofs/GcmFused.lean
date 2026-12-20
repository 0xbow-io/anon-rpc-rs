import AesGcm.Proofs.GcmForms
import AesGcm.Proofs.Armv8Gcm

/-!
# The fused pass against SP 800-38D sections 7.1 and 7.2

From 512 octets up, on the aarch64 instructions, `Gcm::seal` and `Gcm::open` (`src/gcm.rs`) run
counter mode and GHASH in one pass (`Gcm::fused`). Its result is `GCTR_K(inc_32(J0), X)` in place
and the tag over the ciphertext (`fused_seal_spec`, `fused_open_spec`); below 512 octets, or on a
portable backend, it returns nothing and leaves the buffer alone.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmFused

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmGctr
  AesGcm.GcmSeal AesGcm.GcmTag AesGcm.AesKey AesGcm.GcmForms

/-- The fused pass on the aarch64 instructions, for either direction: `GCTR_K(inc_32(J0), X)` in
place and the tag over `A` and the ciphertext. -/
theorem fused_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (hc : Dispatch.AesHolds g.aes nr W)
    (hk : Dispatch.KeyHolds g.hash (Aes.cipher (ofInt 0) nr W)) (J : Std.Array Std.U8 16#usize)
    (aad buf : Slice Std.U8) (hl : LengthsOk buf.length aad.length) (op : Bool) :
    gcm.Gcm.fused g J aad buf op ⦃ p =>
      match p.1 with
      | none => p.2 = buf
      | some t => bytesOf p.2.val = gctr (fun B => Aes.cipher B nr W) (inc32 (blk J))
          (bytesOf buf.val) ∧
        ∃ S, Gcm.S (Aes.cipher (ofInt 0) nr W) (bytesOf aad.val)
            (bytesOf (if op then buf.val else p.2.val)) = some S ∧
          blk t = Vector.zipWith (· ^^^ ·) S (Aes.cipher (blk J) nr W) ⦄ := by
  unfold gcm.Gcm.fused
  by_cases hge : Slice.len buf ≥ gcm.FUSED_MIN_BYTES
  · rw [if_pos hge]
    rcases hk with ⟨key, hkey, _⟩ | ⟨hpm, ps, hps, hp⟩
    · simp only [hkey, ghash.Key.powers, bind_ok, WP.spec_ok]
    · simp only [hps, ghash.Key.powers, bind_ok]
      have hA : aad.length < 2 ^ 61 := by have := hl.2; omega
      have hC : buf.length < 2 ^ 61 := by have := hl.1; omega
      step with GcmTag.lengths_spec (Slice.len aad) (Slice.len buf) (by simpa using hA)
        (by simpa using hC) as ⟨l, hlv⟩
      simp only [Slice.len_val] at hlv
      rcases hc with ⟨_, s, hs, _⟩ | ⟨hcpu, h14, hr, keys, hs, hkeys⟩
      · simp only [aes.Aes.gcm, hs, WP.spec_ok]
      · unfold aes.Aes.gcm
        simp only [hs]
        rw [← hr] at hkeys
        step with Armv8.gcm_spec hcpu hpm keys g.aes.rounds (by rw [hr]; exact h14) W hkeys
          (Aes.cipher (ofInt 0) nr W) ps hp J aad buf l op as ⟨t, b2, hd, ht⟩
        rw [hr] at hd ht
        have hsz : ∀ l : List Std.U8, (bytesOf l).size = l.length := bytesOf_size
        have hb2 : b2.length = buf.length := hd.1
        refine ⟨Dispatch.ctrDone_inc _ _ buf b2 hd, _, ?_, ht⟩
        rw [S_eq _ _ _ (blk l) (by
          rw [hsz, hsz]
          cases op
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact (show b2.val.length = buf.length from hb2) ▸ hlv.symm.trans (by simp [blk, u8s])
          · exact hlv.symm.trans (by simp [blk, u8s]))]
        cases op <;> rfl
  · simp only [hge, ↓reduceIte, WP.spec_ok]

theorem fused_seal_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (hc : Dispatch.AesHolds g.aes nr W)
    (hk : Dispatch.KeyHolds g.hash (Aes.cipher (ofInt 0) nr W)) (J : Std.Array Std.U8 16#usize)
    (aad buf : Slice Std.U8) (hl : LengthsOk buf.length aad.length) :
    gcm.Gcm.fused g J aad buf false ⦃ p =>
      FusedSeal (fun B => Aes.cipher B nr W) (blk J) aad buf p ⦄ := by
  apply WP.spec_mono (fused_spec g nr W hnr hc hk J aad buf hl false)
  rintro ⟨t, b2⟩ h
  cases t <;> exact h

theorem fused_open_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (hc : Dispatch.AesHolds g.aes nr W)
    (hk : Dispatch.KeyHolds g.hash (Aes.cipher (ofInt 0) nr W)) (J : Std.Array Std.U8 16#usize)
    (aad buf : Slice Std.U8) (hl : LengthsOk buf.length aad.length) :
    gcm.Gcm.fused g J aad buf true ⦃ p =>
      FusedOpen (fun B => Aes.cipher B nr W) (blk J) aad buf p ⦄ := by
  apply WP.spec_mono (fused_spec g nr W hnr hc hk J aad buf hl true)
  rintro ⟨t, b2⟩ h
  cases t <;> exact h

end AesGcm.GcmFused
