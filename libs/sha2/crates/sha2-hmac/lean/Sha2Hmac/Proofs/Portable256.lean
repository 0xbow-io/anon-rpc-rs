import Sha2Hmac.Proofs.Compress256

/-!
# SHA-256 over whole blocks

`compress_portable` folds `compress_block` over the 64-byte blocks of its input in order.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C256

theorem word32_window (L : List UInt8) (k j : Nat) (hj : j < 16) :
    Model.word32 ((L.drop (64 * k)).take 64) (4 * j) = Model.word32 L (64 * k + 4 * j) := by
  simp only [Model.word32, List.drop_take, List.take_take, List.drop_drop]
  congr 3; omega

theorem blockOf_window (l : List Std.U8) (k : Nat) :
    blockOf ((l.drop (64 * k)).take 64) = Model.block32 (l.map w8) k := by
  apply Vector.ext; intro j hj
  simp only [blockOf, Model.block32, Vector.getElem_ofFn, List.map_take, List.map_drop,
    Nat.mul_zero, Nat.zero_add, word32_window _ k j hj]

theorem fold_range_succ (L : List UInt8) (H : Sha256.HashValue) (k : Nat) :
    ((List.range (k + 1)).map (Model.block32 L)).foldl Sha256.compress H =
      Sha256.compress (((List.range k).map (Model.block32 L)).foldl Sha256.compress H)
        (Model.block32 L k) := by
  simp [List.range_succ, List.foldl_append]

theorem compress_portable_loop_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (n : Nat) (hn : data.length = 64 * n) (offset : Std.Usize) (k : Nat) (hk : k ≤ n)
    (ho : offset.val = 64 * k) (H : Sha256.HashValue)
    (hs : hv state = ((List.range k).map (Model.block32 (data.val.map w8))).foldl
      Sha256.compress H) :
    sha256.compress_portable_loop state data offset ⦃ r =>
      hv r = ((List.range n).map (Model.block32 (data.val.map w8))).foldl Sha256.compress H ⦄ := by
  unfold sha256.compress_portable_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U32 8#usize × Std.Usize) => data.length - x.2.val)
    (fun x => ∃ k, k ≤ n ∧ x.2.val = 64 * k ∧ hv x.1 = ((List.range k).map
      (Model.block32 (data.val.map w8))).foldl Sha256.compress H)
  · rintro ⟨state, offset⟩ ⟨k, hk, ho, hs⟩
    simp only at ho hs ⊢
    unfold sha256.compress_portable_loop.body
    have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
    dsimp only
    split
    · rename_i hlt
      have hkn : k < n := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨s, hs1, hs2⟩
      apply WP.spec_bind (compress_block_spec state s (by scalar_tac))
      intro st hst
      rw [WP.spec_ok]
      refine ⟨⟨k + 1, by omega, by scalar_tac, ?_⟩, by scalar_tac⟩
      have hsv : s.val = (data.val.drop (64 * k)).take 64 := by
        rw [hs1, List.slice, ho, hi1, hL]
        congr 1; omega
      rw [hst, fold_range_succ, ← hs, ← blockOf_window, hsv]
    · have hkn : k = n := by scalar_tac
      rw [WP.spec_ok, ← hkn]
      exact hs
  · exact ⟨k, hk, ho, hs⟩

/-- The portable compression of `data`, `n` whole blocks, is the specification's compression
folded over them. -/
theorem compress_portable_spec (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (hn : data.length % 64 = 0) :
    sha256.compress_portable state data ⦃ r =>
      hv r = (Model.blocks32 (data.val.map w8)).foldl Sha256.compress (hv state) ⦄ := by
  unfold sha256.compress_portable
  have hL : sha256.SHA256_BLOCK_LEN.val = 64 := by simp [sha256.SHA256_BLOCK_LEN]
  step as ⟨b, hb⟩
  have : b = true := by simp [hb, hL, Slice.len, hn]
  subst this
  step
  apply WP.spec_mono (compress_portable_loop_spec state data (data.length / 64) (by omega)
    0#usize 0 (by omega) (by simp) (hv state) (by simp))
  intro r hr
  rw [hr, Model.blocks32]
  simp

end Sha2Hmac.C256
