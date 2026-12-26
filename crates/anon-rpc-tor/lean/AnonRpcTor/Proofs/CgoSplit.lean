import AnonRpcTor.Proofs.CgoPrims

/-!
# `cgo.rs`'s octet plumbing

`xor_block` is the octet-wise exclusive-or of two blocks, and `pair`, `halves`, `split_keys`,
`split_seed` and `split_material` cut a key or a seed at the lengths their types name, so the
fallback of zeros after each `unwrap_or` is never taken.
-/

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Cgo

open Aead.Spec AnonRpcTor.Spec.Cgo AesGcm.GhashHash

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (v : α) :
    List.set_opt l i (some v) = l.set i v := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih =>
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

theorem xor_block_spec (a b : Std.Array Std.U8 16#usize) :
    cgo.xor_block a b ⦃ r => blk r = xorBlock (blk a) (blk b) ⦄ := by
  unfold cgo.xor_block cgo.xor_block_loop
  apply loop.spec_decr_nat (fun (p : Std.Array Std.U8 16#usize × Std.Usize) => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ ∀ j < 16, p.1.val[j]! =
      if j < p.2.val then a.val[j]! ^^^ b.val[j]! else a.val[j]!)
  · rintro ⟨x, i⟩ ⟨hi, hx⟩
    unfold cgo.xor_block_loop.body
    simp only [cgo.CGO_BLOCK_LEN] at *
    split
    · rename_i hlt
      have hil : i.val < 16 := by scalar_tac
      have hxl : x.val.length = 16 := by simp
      have hbl : b.val.length = 16 := by simp
      step*
      simp only [core.slice.Slice.get_mut, core.slice.Slice.get, core.slice.index.Usize.get_mut,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, s_post,
        List.getElem?_eq_getElem (show i.val < x.val.length by omega), bind_ok, lift,
        Std.Array.val_to_slice, List.getElem?_eq_getElem (show i.val < b.val.length by omega)]
      step*
      subst to_slice_mut_back_post
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      have hlen : (s.set_opt i (some ((↑x : List Std.U8)[i.val] ^^^ (↑b : List Std.U8)[i.val]))).val.length = (16#usize).val := by
        rw [Slice.set_opt_val_eq, s_post, set_opt_some, List.length_set]; simp
      rw [Std.Array.from_slice_val _ _ hlen, Slice.set_opt_val_eq, s_post, set_opt_some, index1_post]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set]
      by_cases hji : j = i.val
      · subst hji
        have := hx i.val hil
        simp only [lt_irrefl, ite_false] at this
        have ha : (↑a : List Std.U8).length = 16 := by simp
        rw [getElem!_pos (↑x : List Std.U8) i.val (by omega),
          getElem!_pos (↑a : List Std.U8) i.val (by omega)] at this
        simp [hxl, hil, this, getElem!_pos, hbl, ha]
      · have := hx j hj
        simp only [Ne.symm hji, ite_false, ← List.getElem!_eq_getElem?_getD, this]
        by_cases hjl : j < i.val
        · simp [hjl, show j < i.val + 1 by omega]
        · simp [hjl, show ¬ j < i.val + 1 by omega]
    · rename_i hge
      have hi16 : i.val = 16 := by scalar_tac
      simp only [WP.spec_ok]
      apply Vector.ext
      intro j hj
      have := hx j hj
      simp only [hi16, hj, ite_true] at this
      simp only [xorBlock, Vector.getElem_zipWith, blk_getElem _ j hj]
      have hxl : (↑x : List Std.U8).length = 16 := by simp
      have hal : (↑a : List Std.U8).length = 16 := by simp
      have hbl : (↑b : List Std.U8).length = 16 := by simp
      rw [getElem!_pos (↑x : List Std.U8) j (by omega), getElem!_pos (↑a : List Std.U8) j (by omega),
        getElem!_pos (↑b : List Std.U8) j (by omega)] at this
      rw [this]
      rfl
  · refine ⟨by simp, ?_⟩
    intro j hj
    simp

theorem try_from_ok {T : Type} (N : Std.Usize) (s : Slice T) (h : s.length = N.val) :
    ∃ a : Std.Array T N, core.array.TryFromSharedArraySlice.try_from N s = ok (.Ok a) ∧
      a.val = s.val := by
  unfold core.array.TryFromSharedArraySlice.try_from
  have hl : s.len = N := by apply UScalar.eq_of_val_eq; simp [Slice.len_val]; omega
  rw [dif_pos hl]
  exact ⟨_, rfl, by simp⟩

theorem pair_spec (A B : Std.Usize) (s : Slice Std.U8) (h : s.length = A.val + B.val) :
    cgo.pair A B s ⦃ o => ∃ x y, o = some (x, y) ∧ x.val = s.val.take A.val ∧
      y.val = s.val.drop A.val ⦄ := by
  unfold cgo.pair
  simp only [core.slice.Slice.split_first_chunk, show A.val ≤ s.length by omega, _root_.dite_true,
    bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  step*
  obtain ⟨a, ha, hav⟩ := try_from_ok B (Slice.from (List.drop A.val s.val) (by simp; scalar_tac))
    (by simp only [Slice.length, Slice.from_val, List.length_drop] at h ⊢; omega)
  rw [ha]
  simp only [bind_ok, core.result.Result.ok, WP.spec_ok]
  exact ⟨_, _, rfl, by simp, by simp [hav]⟩

theorem halves_spec (keys : Std.Array Std.U8 32#usize) :
    cgo.halves keys ⦃ r => r.1.val = keys.val.take 16 ∧ r.2.val = keys.val.drop 16 ⦄ := by
  unfold cgo.halves
  simp only [lift, bind_ok]
  step with pair_spec 16#usize 16#usize (Std.Array.to_slice keys) (by simp) as ⟨o, x, y, ho, hx, hy⟩
  subst ho
  simp only [core.option.Option.unwrap_or, WP.spec_ok]
  simp [hx, hy, Std.Array.val_to_slice]

theorem split_keys_spec (keys : Std.Array Std.U8 64#usize) :
    cgo.split_keys keys ⦃ r => r.1.val = keys.val.take 32 ∧ r.2.val = keys.val.drop 32 ⦄ := by
  unfold cgo.split_keys
  simp only [lift, bind_ok]
  step with pair_spec 32#usize 32#usize (Std.Array.to_slice keys) (by simp) as ⟨o, x, y, ho, hx, hy⟩
  subst ho
  simp only [core.option.Option.unwrap_or, WP.spec_ok]
  simp [hx, hy, Std.Array.val_to_slice]

theorem split_seed_spec (seed : Std.Array Std.U8 80#usize) :
    cgo.split_seed seed ⦃ r => r.1.val = seed.val.take 64 ∧ r.2.val = seed.val.drop 64 ⦄ := by
  unfold cgo.split_seed
  simp only [lift, bind_ok]
  step with pair_spec 64#usize 16#usize (Std.Array.to_slice seed) (by simp) as ⟨o, x, y, ho, hx, hy⟩
  subst ho
  simp only [core.option.Option.unwrap_or, WP.spec_ok]
  simp [hx, hy, Std.Array.val_to_slice]

theorem split_material_spec (m : Std.Array Std.U8 180#usize) :
    cgo.split_material m ⦃ r => r.1.val = m.val.take 80 ∧ r.2.1.val = (m.val.drop 80).take 80 ∧
      r.2.2.val = m.val.drop 160 ⦄ := by
  unfold cgo.split_material
  simp only [lift, bind_ok]
  step with pair_spec 80#usize 100#usize (Std.Array.to_slice m) (by simp) as ⟨o, x, y, ho, hx, hy⟩
  subst ho
  simp only [core.option.Option.unwrap_or, bind_ok]
  step with pair_spec 80#usize 20#usize (Std.Array.to_slice y) (by simp) as ⟨o, x', y', ho, hx', hy'⟩
  subst ho
  simp only [core.option.Option.unwrap_or]
  step*
  simp only [Std.Array.val_to_slice] at hx hy hx' hy'
  refine ⟨hx, ?_, ?_⟩
  · rw [hx', hy]
  · rw [hy', hy, List.drop_drop]

end AnonRpcTor.Cgo
