import Sha2Hmac.Proofs.Compress512

/-!
# SHA-512 over whole blocks

`compress_portable` folds `compress_block` over the 128-byte blocks of its input in order.
-/

open Aeneas Aeneas.Std Result
open Sha2.Spec sha2_hmac

namespace Sha2Hmac.C512

theorem word64_window (L : List UInt8) (k j : Nat) (hj : j < 16) :
    Model.word64 ((L.drop (128 * k)).take 128) (8 * j) = Model.word64 L (128 * k + 8 * j) := by
  simp only [Model.word64, List.drop_take, List.take_take, List.drop_drop]
  congr 3; omega

theorem blockOf_window (l : List Std.U8) (k : Nat) :
    blockOf ((l.drop (128 * k)).take 128) = Model.block64 (l.map w8) k := by
  apply Vector.ext; intro j hj
  simp only [blockOf, Model.block64, Vector.getElem_ofFn, List.map_take, List.map_drop,
    Nat.mul_zero, Nat.zero_add, word64_window _ k j hj]

theorem fold_range_succ (L : List UInt8) (H : Sha512.HashValue) (k : Nat) :
    ((List.range (k + 1)).map (Model.block64 L)).foldl Sha512.compress H =
      Sha512.compress (((List.range k).map (Model.block64 L)).foldl Sha512.compress H)
        (Model.block64 L k) := by
  simp [List.range_succ, List.foldl_append]

theorem compress_portable_loop_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8)
    (n : Nat) (hn : data.length = 128 * n) (offset : Std.Usize) (k : Nat) (hk : k ≤ n)
    (ho : offset.val = 128 * k) (H : Sha512.HashValue)
    (hs : hv state = ((List.range k).map (Model.block64 (data.val.map w8))).foldl
      Sha512.compress H) :
    sha512.compress_portable_loop state data offset ⦃ r =>
      hv r = ((List.range n).map (Model.block64 (data.val.map w8))).foldl Sha512.compress H ⦄ := by
  unfold sha512.compress_portable_loop
  apply loop.spec_decr_nat (fun (x : Array Std.U64 8#usize × Std.Usize) => data.length - x.2.val)
    (fun x => ∃ k, k ≤ n ∧ x.2.val = 128 * k ∧ hv x.1 = ((List.range k).map
      (Model.block64 (data.val.map w8))).foldl Sha512.compress H)
  · rintro ⟨state, offset⟩ ⟨k, hk, ho, hs⟩
    simp only at ho hs ⊢
    unfold sha512.compress_portable_loop.body
    have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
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
      have hsv : s.val = (data.val.drop (128 * k)).take 128 := by
        rw [hs1, List.slice, ho, hi1, hL]
        congr 1; omega
      rw [hst, fold_range_succ, ← hs, ← blockOf_window, hsv]
    · have hkn : k = n := by scalar_tac
      rw [WP.spec_ok, ← hkn]
      exact hs
  · exact ⟨k, hk, ho, hs⟩

/-- The portable compression of `data`, `n` whole blocks, is the specification's compression
folded over them. -/
theorem compress_portable_spec (state : Array Std.U64 8#usize) (data : Slice Std.U8)
    (hn : data.length % 128 = 0) :
    sha512.compress_portable state data ⦃ r =>
      hv r = (Model.blocks64 (data.val.map w8)).foldl Sha512.compress (hv state) ⦄ := by
  unfold sha512.compress_portable
  have hL : sha512.SHA512_BLOCK_LEN.val = 128 := by simp [sha512.SHA512_BLOCK_LEN]
  step as ⟨b, hb⟩
  have : b = true := by simp [hb, hL, Slice.len, hn]
  subst this
  step
  apply WP.spec_mono (compress_portable_loop_spec state data (data.length / 128) (by omega)
    0#usize 0 (by omega) (by simp) (hv state) (by simp))
  intro r hr
  rw [hr, Model.blocks64]
  simp

end Sha2Hmac.C512
