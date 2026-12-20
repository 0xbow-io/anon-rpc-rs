import AesGcm.Proofs.Dispatch

/-!
# The tag against SP 800-38D section 7.1 steps 5 and 6

`Gcm::tag(pad, A, C)` (`src/gcm.rs`) writes `[len(A)]_64 || [len(C)]_64`, hashes, and XORs the
hash with `pad = CIPH_K(J0)`, which for a 128-bit `S` is `GCTR_K(J0, S)` (`tag_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmTag

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr
  AesGcm.GcmXor AesGcm.GcmGctr

theorem be8_byte (y : Std.U64) (a : Std.Array Std.U8 8#usize)
    (ha : a.val = List.map (@UScalar.mk .U8) y.bv.toBEBytes) (k : Nat) (hk : k < 8) :
    (toU8 (a.val[k]!)).toNat = y.val / 256 ^ (7 - k) % 256 := by
  rw [ha, List.getElem!_map_eq _ _ _ (by simp; omega)]
  show (y.bv.toBEBytes[k]!).toNat = _
  rw [toBE_getElem 64 y.bv k (by omega)]
  rfl

theorem numToBe_byte (n k : Nat) (hk : k < 8) (h : k < (numToBeBytes n 8).data.toList.length) :
    ((numToBeBytes n 8).data.toList[k]).toNat = n / 256 ^ (7 - k) % 256 := by
  simp only [numToBeBytes, Array.getElem_toList, Array.getElem_ofFn]
  rw [show 8 - 1 - k = 7 - k by omega, UInt8.toNat_ofNat']

/-- `lengths(a, c)` (`src/gcm.rs`) is `[8a]_64 || [8c]_64`. -/
theorem lengths_spec (na nc : Std.Usize) (hA : na.val < 2 ^ 61) (hC : nc.val < 2 ^ 61) :
    gcm.lengths na nc ⦃ l => u8s l.val =
      (numToBeBytes (8 * na.val) 8 ++ numToBeBytes (8 * nc.val) 8).data.toList ⦄ := by
  unfold gcm.lengths
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
    { «end» := 8#usize } (by simp) as ⟨s, back, hs, hsl, hback⟩
  step*
  have hl : ∀ k < 16, (index_mut_back1 s5).val[k]! = if k < 8 then a.val[k]! else a1.val[k - 8]! := by
    intro k hk
    rw [s3_post2, s5_post, s4_post]
    have hb : (back s2).val.length = 16 := by simp
    split
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hback, s2_post, s1_post,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by simp; omega⟩]
      simp [Std.Array.to_slice]
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by omega⟩]
      simp [Std.Array.to_slice]
  have hn8 : ∀ n, (numToBeBytes n 8).data.toList.length = 8 := by simp [numToBeBytes]
  rw [ByteArray.data_append, Array.toList_append]
  apply List.ext_getElem
  · simp [u8s, numToBeBytes]
  · intro k h1 h2
    have hk : k < 16 := by simpa [u8s] using h1
    apply UInt8.toNat_inj.mp
    simp only [u8s, List.getElem_map]
    rw [← getElem!_pos, hl k hk]
    split
    · rw [List.getElem_append_left (by rw [hn8]; omega), numToBe_byte _ _ (by omega),
        be8_byte i1 a a_post k (by omega), i1_post, i_post]
      simp
    · rw [List.getElem_append_right (by rw [hn8]; omega), numToBe_byte _ _ (by rw [hn8]; omega),
        be8_byte i3 a1 a1_post (k - 8) (by omega), i3_post, i2_post, hn8]
      simp

theorem tag_spec (g : gcm.Gcm) (H : Block) (hk : Dispatch.KeyHolds g.hash H)
    (pad : Std.Array Std.U8 16#usize) (aad ct : Slice Std.U8) (hA : aad.length < 2 ^ 61)
    (hC : ct.length < 2 ^ 61) :
    gcm.Gcm.tag g pad aad ct ⦃ tag => ∃ S, Gcm.S H (bytesOf aad.val) (bytesOf ct.val) = some S ∧
      blk tag = Vector.zipWith (· ^^^ ·) S (blk pad) ⦄ := by
  unfold gcm.Gcm.tag
  step with lengths_spec (Slice.len aad) (Slice.len ct) (by simpa using hA) (by simpa using hC)
    as ⟨l, hl⟩
  simp only [Slice.len_val] at hl
  step with Dispatch.hash_spec g.hash H hk aad ct l hl as ⟨h, hh⟩
  simp only [core.hint.black_box, core.num.U128.from_ne_bytes, core.num.U128.to_ne_bytes, bind_ok,
    lift]
  step*
  refine ⟨blk h, hh, ?_⟩
  apply Vector.ext
  intro k hk
  rw [Vector.getElem_zipWith, blk_getElem _ _ hk, blk_getElem _ _ hk, blk_getElem _ _ hk]
  have := le_xor_byte h pad k hk
  simp only [← getElem!_pos] at this ⊢
  exact congrArg UInt8.ofBitVec this

end AesGcm.GcmTag
