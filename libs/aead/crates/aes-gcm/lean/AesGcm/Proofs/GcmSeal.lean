import AesGcm.Proofs.GcmCtrLoop
import AesGcm.Proofs.GcmGctr

/-!
# Portable GCM against SP 800-38D sections 6.5, 7.1 and 7.2

On the portable backends, `Gcm::gctr(J0, buffer)` returns `CIPH_K(J0)` and
`GCTR_K(inc_32(J0), buffer)` (`gctr_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmSeal

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr
  AesGcm.GcmCtrLoop AesGcm.GcmGctr AesGcm.AesKey

theorem ks_eq (ciph : Block → Block) (ICB : Block) (j : Nat) :
    ks ciph ICB j = ksByte ciph (int ICB) j := by
  simp only [ks, ksByte, inc32_iter]

theorem bytesOf_size (l : List Std.U8) : (bytesOf l).size = l.length := by
  simp [bytesOf, u8s, ByteArray.size]

theorem bytesOf_get! (l : List Std.U8) (j : Nat) (hj : j < l.length) :
    (bytesOf l).get! j = toU8 (l[j]!) := by
  simp [bytesOf, u8s, ByteArray.get!, getElem!_pos, hj]

/-- The counter-mode loop's result is `GCTR_K(ICB, X)`. -/
theorem ctrDone_gctr (ciph : Block → Block) (ICB : Block) (b0 b : Slice Std.U8)
    (h : CtrDone ciph (int ICB) b0 b b0.length) :
    bytesOf b.val = gctr ciph ICB (bytesOf b0.val) := by
  obtain ⟨hl, hx, _⟩ := h
  have hl' : b.val.length = b0.val.length := by simpa [Slice.length] using hl
  apply ByteArray.ext
  apply Array.ext'
  rw [gctr_data, gctrList]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, bytesOf_size]
    simp [bytesOf, u8s, hl']
  · intro j h1 h2
    simp only [bytesOf, u8s, List.length_map] at h1
    replace h1 : j < b0.val.length := by simpa [hl'] using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [bytesOf_get! _ _ (by simpa using h1), ks_eq, ← hx j (by simpa [Slice.length] using h1)]
    have hb : j < b.val.length := by omega
    simp [bytesOf, u8s, List.getElem?_eq_getElem hb]

/-- SP 800-38D sections 7.1 steps 3 and 6: on a portable cipher, `Gcm::gctr(J0, buffer)` returns
`CIPH_K(J0)` and `GCTR_K(inc_32(J0), buffer)`. -/
theorem gctr_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hc : PortableAes g.aes nr W) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (j0 : Std.Array Std.U8 16#usize)
    (buffer : Slice Std.U8) :
    gcm.Gcm.gctr g j0 buffer ⦃ p => blk p.1 = Aes.cipher (blk j0) nr W ∧
      bytesOf p.2.val = gctr (fun B => Aes.cipher B nr W) (inc32 (blk j0)) (bytesOf buffer.val) ⦄ := by
  obtain ⟨hr, s, hs, hk⟩ := hc
  unfold gcm.Gcm.gctr aes.Aes.gctr
  rw [hs]
  simp only [bind_ok]
  step with counter_block_spec j0 1#u32 as ⟨a, ha⟩
  step with ctr_spec g nr W ⟨hr, s, hs, hk⟩ hnr a buffer as ⟨b, hb⟩
  step with encrypt1_portable_spec g.aes nr W ⟨hr, s, hs, hk⟩ hnr j0 as ⟨p, hp⟩
  step
  refine ⟨hp, ?_⟩
  rw [ctrDone_gctr _ (blk a) buffer b hb, ha, ← inc32_eq]

end AesGcm.GcmSeal
