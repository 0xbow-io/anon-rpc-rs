import Chacha20Poly1305.Proofs.Aead
import Chacha20Poly1305.Proofs.Limbs26Tag
import Chacha20Poly1305.Proofs.Wasm32

/-!
# The WebAssembly extraction: Poly1305 and the AEAD's tag on five 26-bit limbs

On wasm32 `poly1305::mac` and `chacha20poly1305::tag` keep their accumulator in `Limbs26`. Both
match the statements the `Limbs64` proofs give them (`Poly1305.mac_spec`, `Aead.tag_spec`), so
every caller's proof holds on wasm32 too.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305
open Chacha20Poly1305.Limbs64 (P leNum)
open Chacha20Poly1305.Limbs26
open Chacha20Poly1305.Poly1305 (accK accK_succ accumulate_eq P_eq bytesOf keyVec stepFn num_spec
  mul_mod_P leNum_padded pad_block_spec slice_length bytesOf_size toU8 leU_inj leU_map leU_ofFn)
open Chacha20Poly1305.Aead (accL accL_succ accL_zero accL_append accumulate_accL blk slice_append_left
  padL padded_length padded_getElem! ext! pad16_bytesOf bytesOf_append numToLeBytes_eq cast64
  pow_256_16)
open Chacha20Poly1305.Keystream Chacha20Poly1305.Encrypt

namespace Chacha20Poly1305.Wasm32Mac

theorem rval_eq {a b : poly1305.limbs26.Limbs26} (h : a.r = b.r) : rval a = rval b := by
  simp only [rval, h]

/-! ## `absorb` and `mac` -/

/-- What the accumulator keeps across `absorb`: `Inv`, the key from `st0`, and section 2.5.1's
accumulator after the blocks before `off`. -/
structure Absorbing (st0 : poly1305.limbs26.Limbs26) (msg : List Std.U8)
    (acc : poly1305.limbs26.Limbs26) (off : Nat) : Prop where
  inv : Inv acc
  r : acc.r = st0.r
  s : acc.s = st0.s
  aligned : off % 16 = 0
  le : off ≤ msg.length
  acc : hval acc.h % P = accK (rval st0) (bytesOf msg) (off / 16)

theorem absorb_loop_spec (st0 : poly1305.limbs26.Limbs26) (msg : Slice Std.U8) (len : Std.Usize)
    (hlen : len.val = msg.length) (acc : poly1305.limbs26.Limbs26) (off : Std.Usize)
    (h : Absorbing st0 msg.val acc off.val) :
    wasm32.poly1305.absorb_loop acc msg len off ⦃ p =>
      Absorbing st0 msg.val p.1 p.2.val ∧ msg.length - p.2.val < 16 ⦄ := by
  unfold wasm32.poly1305.absorb_loop
  apply loop.spec_decr_nat
    (fun (p : poly1305.limbs26.Limbs26 × Std.Usize) => msg.length - p.2.val)
    (fun p => Absorbing st0 msg.val p.1 p.2.val)
  · rintro ⟨a, o⟩ ha
    simp only at ha ⊢
    unfold wasm32.poly1305.absorb_loop.body
    have hB : wasm32.poly1305.BLOCK_BYTES = 16#usize := by simp [wasm32.poly1305.BLOCK_BYTES]
    simp only [hB]
    have hml : msg.val.length = msg.length := rfl
    have hle := ha.le
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have hat : o.val + 16 ≤ msg.length := by scalar_tac
      step with block_spec a ha.inv msg o true hat as ⟨a1, hinv, hr, hs, hh⟩
      step as ⟨o1, ho1⟩
      have hal := ha.aligned
      have hk : (o.val + 16) / 16 = o.val / 16 + 1 := by omega
      refine ⟨⟨hinv, hr.trans ha.r, hs.trans ha.s, by omega, by omega, ?_⟩, by omega⟩
      rw [hh, ho1, hk, accK_succ, stepFn, ← ha.acc, num_spec,
        show 16 * (o.val / 16) = o.val by omega, slice_length,
        show min (o.val + 16 - o.val) (msg.val.length - o.val) = 16 by omega, ← rval_eq ha.r, P_eq]
      simp only [↓reduceIte]
      rw [Nat.add_assoc, mul_mod_P]
      norm_num
    · rename_i hlt
      simp only [WP.spec_ok]
      exact ⟨ha, by scalar_tac⟩
  · exact h

/-- `absorb(acc, message)` from `new`'s state: section 2.5.1's accumulator over every block. -/
theorem absorb_spec (st0 : poly1305.limbs26.Limbs26) (msg : Slice Std.U8) (inv : Inv st0)
    (h0 : hval st0.h = 0) :
    wasm32.poly1305.absorb st0 msg ⦃ acc => Inv acc ∧ acc.r = st0.r ∧ acc.s = st0.s ∧
      hval acc.h % P = Aead.Spec.Poly1305.accumulate (rval st0) (bytesOf msg.val) ⦄ := by
  unfold wasm32.poly1305.absorb
  have hml : msg.val.length = msg.length := rfl
  step with absorb_loop_spec st0 msg (Slice.len msg) (by simp) st0 0#usize
    ⟨inv, rfl, rfl, by simp, by simp, by simp [h0, accK]⟩ as ⟨a, o, ha, hlt⟩
  rw [accumulate_eq, bytesOf_size]
  split
  · rename_i hol
    have hol' : o.val < msg.length := by scalar_tac
    step as ⟨sl, hsl⟩
    have hsll : sl.length = msg.length - o.val := by
      simp [Slice.length, hsl]
    step with pad_block_spec sl (by omega) as ⟨pb, hpb⟩
    step as ⟨s1, hs1⟩
    have hs1l : s1.length = 16 := by simp [hs1]
    step with block_spec a ha.inv s1 0#usize false (by simp [hs1l]) as ⟨a1, hinv, hr, hs, hh⟩
    have hk : (msg.length + 15) / 16 = o.val / 16 + 1 := by have := ha.aligned; omega
    refine ⟨hinv, hr.trans ha.r, hs.trans ha.s, ?_⟩
    rw [hh, hml, hk, accK_succ, stepFn, ← ha.acc, num_spec, show 16 * (o.val / 16) = o.val by
      have := ha.aligned; omega]
    have hs1v : s1.val = pb.val := by simp [hs1]
    have hsv : sl.val.length = sl.length := rfl
    have hsl' : s1.val.slice 0 (0 + 16) = sl.val ++ 1#u8 :: List.replicate (15 - sl.length) 0#u8 := by
      rw [hs1v, hpb, List.slice, List.drop_zero, Nat.sub_zero, List.take_of_length_le]
      simp; omega
    have hdrop : msg.val.slice o.val (o.val + 16) = sl.val := by
      rw [hsl, List.slice, List.take_of_length_le]; simp; omega
    rw [hsl', leNum_padded, hdrop, rval_eq ha.r, P_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [mul_mod_P]
  · rename_i hge
    have := ha.le
    have heq : o.val = msg.length := by scalar_tac
    have hk : (msg.length + 15) / 16 = o.val / 16 := by have := ha.aligned; omega
    simp only [WP.spec_ok]
    exact ⟨ha.inv, ha.r, ha.s, by rw [hml, hk]; exact ha.acc⟩

/-- `mac(key, message)` returns RFC 8439 section 2.5.1's `poly1305_mac(msg, key)`. -/
theorem mac_spec (key : Array Std.U8 32#usize) (msg : Slice Std.U8) :
    wasm32.poly1305.mac key msg ⦃ t =>
      t.val.map toU8 = (Aead.Spec.Poly1305.mac (bytesOf msg.val) (keyVec key)).toList ⦄ := by
  unfold wasm32.poly1305.mac
  step with new_spec key as ⟨st, hinv, h0, hr, hsv⟩
  step with absorb_spec st msg hinv h0 as ⟨acc, hinv', hr', hs', hacc⟩
  step with Chacha20Poly1305.Limbs26.tag_spec acc hinv'.h as ⟨t, ht⟩
  apply leU_inj _ _ (by simp)
  rw [leU_map, ht, hacc, hr, show sval acc = sval st by simp only [sval, hs'], hsv,
    Aead.Spec.Poly1305.mac, Vector.toList_ofFn, leU_ofFn]
  rfl

/-! ## `absorb_padded` and `tag` -/

/-- What `absorb_padded`'s block loop keeps: the key, and section 2.5.1's accumulator over the
whole blocks before `off`, from `a0`. -/
structure Padding (acc0 : poly1305.limbs26.Limbs26) (msg : List Std.U8) (a0 : Nat)
    (acc : poly1305.limbs26.Limbs26) (off : Nat) : Prop where
  inv : Inv acc
  r : acc.r = acc0.r
  s : acc.s = acc0.s
  aligned : off % 16 = 0
  le : off ≤ msg.length
  acc : hval acc.h % P = accL (rval acc0) (msg ++ padL msg) a0 (off / 16)

theorem padded_loop0_spec (acc0 : poly1305.limbs26.Limbs26) (data : Slice Std.U8)
    (len : Std.Usize) (hlen : len.val = data.length) (a0 : Nat) (acc : poly1305.limbs26.Limbs26)
    (off : Std.Usize) (h : Padding acc0 data.val a0 acc off.val) :
    wasm32.poly1305.absorb_padded_loop0 acc data len off ⦃ p =>
      Padding acc0 data.val a0 p.1 p.2.val ∧ data.length - p.2.val < 16 ⦄ := by
  unfold wasm32.poly1305.absorb_padded_loop0
  apply loop.spec_decr_nat
    (fun (p : poly1305.limbs26.Limbs26 × Std.Usize) => data.length - p.2.val)
    (fun p => Padding acc0 data.val a0 p.1 p.2.val)
  · rintro ⟨a, o⟩ ha
    simp only at ha ⊢
    unfold wasm32.poly1305.absorb_padded_loop0.body
    have hB : wasm32.poly1305.BLOCK_BYTES = 16#usize := by simp [wasm32.poly1305.BLOCK_BYTES]
    simp only [hB]
    have hml : data.val.length = data.length := rfl
    have hle := ha.le
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have hat : o.val + 16 ≤ data.length := by scalar_tac
      step with block_spec a ha.inv data o true hat as ⟨a1, hinv, hr, hs, hh⟩
      step as ⟨o1, ho1⟩
      have hal := ha.aligned
      have hk : (o.val + 16) / 16 = o.val / 16 + 1 := by omega
      refine ⟨⟨hinv, hr.trans ha.r, hs.trans ha.s, by omega, by omega, ?_⟩, by omega⟩
      rw [hh, ho1, hk, accL_succ, blk, ← ha.acc, show 16 * (o.val / 16) = o.val by omega,
        slice_append_left _ _ _ _ (by omega) (by omega), ← rval_eq ha.r]
      simp only [↓reduceIte]
      rw [Nat.add_assoc, mul_mod_P]
    · simp only [WP.spec_ok]
      exact ⟨ha, by scalar_tac⟩
  · exact h

/-- The tail loop copies the octets from `off` into a zero block. -/
theorem padded_loop1_spec (data : Slice Std.U8) (len : Std.Usize) (hlen : len.val = data.length)
    (off : Std.Usize) (hoff : off.val ≤ data.length) (hlt : data.length - off.val < 16) :
    wasm32.poly1305.absorb_padded_loop1 data len off (Array.repeat 16#usize 0#u8) 0#usize ⦃ b =>
      ∀ j < 16, b.val[j]! = if off.val + j < data.length then data.val[off.val + j]! else 0#u8 ⦄ := by
  unfold wasm32.poly1305.absorb_padded_loop1
  apply loop.spec_decr_nat (fun (p : Array Std.U8 16#usize × Std.Usize) => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ off.val + p.2.val ≤ data.length ∧
      ∀ j < 16, p.1.val[j]! = if j < p.2.val then data.val[off.val + j]! else 0#u8)
  · rintro ⟨b, i⟩ ⟨hi16, hil, hb⟩
    simp only at hi16 hil hb ⊢
    unfold wasm32.poly1305.absorb_padded_loop1.body
    step as ⟨i1, hi1⟩
    split
    · rename_i hlt1
      have hlt1' : off.val + i.val < data.length := by scalar_tac
      clear hlt1
      step as ⟨x, hx⟩
      step as ⟨b1, hb1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, by omega, fun j hj => ?_, by omega⟩
      rw [hb1, Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega)]
      split
      · rename_i hji
        rw [if_pos (by omega), hx, ← getElem!_pos, show i1.val = off.val + j by omega]
      · rename_i hji
        rw [hb j hj]
        by_cases hj' : j < i.val
        · rw [if_pos hj', if_pos (by omega)]
        · rw [if_neg hj', if_neg (by omega)]
    · simp only [WP.spec_ok]
      have heq : off.val + i.val = data.length := by scalar_tac
      intro j hj
      rw [hb j hj]
      by_cases hj' : j < i.val
      · rw [if_pos hj', if_pos (by omega)]
      · rw [if_neg hj', if_neg (by omega)]
  · refine ⟨by simp, by simp; omega, fun j hj => ?_⟩
    rw [if_neg (by simp)]
    simp [Array.repeat]
    interval_cases j <;> rfl

/-- `absorb_padded(acc, data)`: section 2.5.1's steps over `data | pad16(data)`. -/
theorem absorb_padded_spec (acc : poly1305.limbs26.Limbs26) (data : Slice Std.U8) (inv : Inv acc) :
    wasm32.poly1305.absorb_padded acc data ⦃ acc' => Inv acc' ∧ acc'.r = acc.r ∧ acc'.s = acc.s ∧
      hval acc'.h % P = accL (rval acc) (data.val ++ padL data.val) (hval acc.h % P)
        ((data.length + 15) / 16) ⦄ := by
  unfold wasm32.poly1305.absorb_padded
  have hml : data.val.length = data.length := rfl
  step with padded_loop0_spec acc data (Slice.len data) (by simp) (hval acc.h % P) acc
    0#usize ⟨inv, rfl, rfl, by simp, by simp, by simp [accL_zero]⟩ as ⟨a, o, ha, hlt⟩
  split
  · rename_i hol
    have hol' : o.val < data.length := by scalar_tac
    have hal := ha.aligned
    step with padded_loop1_spec data (Slice.len data) (by simp) o (by omega) hlt as ⟨b, hb⟩
    step as ⟨s1, hs1⟩
    have hs1v : s1.val = b.val := by simp [hs1]
    have hs1l : s1.length = 16 := by simp [Slice.length, hs1v]
    step with block_spec a ha.inv s1 0#usize true (by rw [hs1l]; simp) as ⟨a1, hinv, hr, hs, hh⟩
    refine ⟨hinv, hr.trans ha.r, hs.trans ha.s, ?_⟩
    have hk : (data.length + 15) / 16 = o.val / 16 + 1 := by omega
    have hblock : s1.val.slice 0 (0 + 16) =
        (data.val ++ padL data.val).slice o.val (o.val + 16) := by
      have hpl := padded_length data.val
      apply ext!
      · simp [Poly1305.slice_length, hs1v, hpl]
        omega
      · intro j hj
        simp only [Poly1305.slice_length, hs1v] at hj
        rw [List.getElem!_slice _ _ _ _ ⟨by simp [hs1v], by omega⟩,
          List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, hs1v, Nat.zero_add,
          hb j (by omega), padded_getElem! _ _ (by omega)]
    rw [hh, hk, accL_succ, blk, ← ha.acc, show 16 * (o.val / 16) = o.val by omega, ← hblock,
      ← rval_eq ha.r]
    simp only [↓reduceIte]
    rw [Nat.add_assoc, mul_mod_P]
  · rename_i hge
    have := ha.le
    have heq : o.val = data.length := by scalar_tac
    have hal := ha.aligned
    have hk : (data.length + 15) / 16 = o.val / 16 := by omega
    simp only [WP.spec_ok]
    exact ⟨ha.inv, ha.r, ha.s, by rw [hk]; exact ha.acc⟩

/-- `tag(otk, aad, ciphertext)`: section 2.8.1's `poly1305_mac(mac_data, otk)`. -/
theorem tag_spec (otk : Array Std.U8 32#usize) (aad ct : Slice Std.U8) :
    wasm32.chacha20poly1305.tag otk aad ct ⦃ t =>
      t.val.map toU8 = (Aead.Spec.Poly1305.mac
        (Aead.Spec.ChaCha20Poly1305.macData (bytesOf aad.val) (bytesOf ct.val))
        (keyVec otk)).toList ⦄ := by
  unfold wasm32.chacha20poly1305.tag
  step with new_spec otk as ⟨st, hinv, h0, hr, hsv⟩
  step with absorb_padded_spec st aad hinv as ⟨a1, hinv1, hr1, hs1, hh1⟩
  step with absorb_padded_spec a1 ct hinv1 as ⟨a2, hinv2, hr2, hs2, hh2⟩
  step with Array.index_mut_SliceIndexRangeToUsizeSlice as ⟨x1, back1, hx1, hx1l, hback1⟩
  simp only [lift, bind_ok]
  step as ⟨sa, hsa⟩
  step as ⟨x2, back2, hx2, hx2l, hback2⟩
  step as ⟨sc, hsc⟩
  set LA := (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 aad.len)).val with hLA
  set LC := (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 ct.len)).val with hLC
  have hLAl : LA.length = 8 := by simp [hLA]
  have hLCl : LC.length = 8 := by simp [hLC]
  have hL : (back2 sc).val = LA ++ LC := by
    have hz : (Array.repeat 16#usize 0#u8).val.length = 16 := by simp
    apply ext!
    · rw [hback2, List.length_setSlice!, hback1, List.length_setSlice!, hz]; simp [hLAl, hLCl]
    · intro j hj
      rw [hback2, List.length_setSlice!, hback1, List.length_setSlice!, hz] at hj
      rw [hback2, getElem!_pos (LA ++ LC) j (by simp [hLAl, hLCl]; omega)]
      by_cases hj8 : j < 8
      · rw [List.getElem!_setSlice!_same _ _ _ _ (Or.inl hj8), hback1,
          List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [hsa]; omega,
            by simp; omega⟩, List.getElem_append_left (by omega), hsa, Nat.sub_zero,
          getElem!_pos _ _ (by simp; omega)]
        simp [hLA]
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [hsc]; omega,
            by rw [hback1, List.length_setSlice!, hz]; omega⟩,
          List.getElem_append_right (by omega), hsc, getElem!_pos _ _ (by simp; omega)]
        simp [hLA, hLC]
  have hsl : (back2 sc).to_slice.length = 16 := by
    simp only [Slice.length, Array.val_to_slice, hL, List.length_append, hLAl, hLCl]
  step with block_spec a2 hinv2 (back2 sc).to_slice 0#usize true (by rw [hsl]; simp) as
    ⟨a3, hinv3, hr3, hs3, hh3⟩
  step with Chacha20Poly1305.Limbs26.tag_spec a3 hinv3.h as ⟨t, ht⟩
  have hmd : Aead.Spec.ChaCha20Poly1305.macData (bytesOf aad.val) (bytesOf ct.val) =
      bytesOf (aad.val ++ padL aad.val ++ (ct.val ++ padL ct.val ++ (LA ++ LC))) := by
    unfold Aead.Spec.ChaCha20Poly1305.macData
    rw [pad16_bytesOf, pad16_bytesOf, bytesOf_size, bytesOf_size,
      show aad.val.length = (UScalar.cast UScalarTy.U64 aad.len).val by rw [cast64]; simp,
      show ct.val.length = (UScalar.cast UScalarTy.U64 ct.len).val by rw [cast64]; simp,
      numToLeBytes_eq, numToLeBytes_eq]
    simp only [← bytesOf_append, List.append_assoc]
    rfl
  have hML : (aad.val ++ padL aad.val ++ (ct.val ++ padL ct.val ++ (LA ++ LC))).length =
      16 * ((aad.length + 15) / 16 + ((ct.length + 15) / 16 + 1)) := by
    rw [List.length_append, padded_length, List.length_append, padded_length, List.length_append,
      hLAl, hLCl]
    simp only [Slice.length]
    ring
  have hacc : hval a3.h % P = accL (rval st)
      (aad.val ++ padL aad.val ++ (ct.val ++ padL ct.val ++ (LA ++ LC))) 0
      ((aad.length + 15) / 16 + ((ct.length + 15) / 16 + 1)) := by
    rw [accL_append _ _ _ _ _ _ (padded_length aad.val),
      accL_append _ _ _ _ _ _ (padded_length ct.val), accL_succ, accL_zero, blk, hh3]
    simp only [ite_true, Array.val_to_slice, hL]
    rw [Nat.add_assoc, mul_mod_P, hh2, hh1, h0, Nat.zero_mod, rval_eq hr2, rval_eq hr1]
  apply leU_inj _ _ (by simp)
  rw [leU_map, ht, Aead.Spec.Poly1305.mac, Vector.toList_ofFn, leU_ofFn, pow_256_16, hmd,
    ← hr, accumulate_accL _ _ _ hML, ← hacc, ← hsv]
  simp only [sval, hs3, hs2, hs1]

end Chacha20Poly1305.Wasm32Mac
