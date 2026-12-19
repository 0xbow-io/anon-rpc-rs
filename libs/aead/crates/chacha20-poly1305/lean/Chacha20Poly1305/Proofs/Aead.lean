import Chacha20Poly1305.Proofs.Neon
import AeadCiphers.Proofs.SealedVec
import AeadCiphers.Proofs.VecForms
import Chacha20Poly1305.Proofs.AeadForms

/-!
# ChaCha20-Poly1305 and XChaCha20-Poly1305 against RFC 8439 section 2.8

`tag` absorbs the AAD and the ciphertext each zero-padded to whole blocks, then the block of both
lengths, so its accumulator is section 2.5.1's over `mac_data` (`accL_append`). `seal` and
`open` key Poly1305 with block 0 and run the keystream from block 1, and the XChaCha20 forms run
them with the HChaCha20 subkey (draft-irtf-cfrg-xchacha-03 section 2.3).
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305
open AeadCiphers.VecForms
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)
open Chacha20Poly1305.Limbs64 Chacha20Poly1305.Poly1305 Chacha20Poly1305.Keystream Chacha20Poly1305.Encrypt
  Chacha20Poly1305.Neon

namespace Chacha20Poly1305.Aead

/-! ## Section 2.5.1's accumulator over whole blocks -/

/-- Section 2.5.1's step on whole block `i` of `l`: the block with `0x01` appended. -/
def blk (r : Nat) (l : List Std.U8) (a i : Nat) : Nat :=
  r * (a + (leNum (l.slice (16 * i) (16 * i + 16)) + 2 ^ 128)) % Limbs64.P

/-- The accumulator after blocks `0` to `k - 1` of `l`, from `a`. -/
def accL (r : Nat) (l : List Std.U8) (a k : Nat) : Nat := (List.range k).foldl (blk r l) a

theorem foldl_range_succ {β : Type} (f : β → Nat → β) (a : β) (k : Nat) :
    (List.range (k + 1)).foldl f a = f ((List.range k).foldl f a) k := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem accL_succ (r : Nat) (l : List Std.U8) (a k : Nat) :
    accL r l a (k + 1) = blk r l (accL r l a k) k :=
  foldl_range_succ (blk r l) a k

theorem slice_append_left (l1 l2 : List Std.U8) (i j : Nat) (hij : i ≤ j) (h : j ≤ l1.length) :
    (l1 ++ l2).slice i j = l1.slice i j := by
  simp only [List.slice]
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem slice_append_right (l1 l2 : List Std.U8) (i j : Nat) :
    (l1 ++ l2).slice (l1.length + i) (l1.length + j) = l2.slice i j := by
  simp only [List.slice, Nat.add_sub_add_left]
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left]

theorem accL_zero (r : Nat) (l : List Std.U8) (a : Nat) : accL r l a 0 = a := by
  simp only [accL, List.range_zero, List.foldl_nil]

theorem blk_congr (r : Nat) (l1 l2 : List Std.U8) (a i j : Nat)
    (h : l1.slice (16 * i) (16 * i + 16) = l2.slice (16 * j) (16 * j + 16)) :
    blk r l1 a i = blk r l2 a j := by
  simp only [blk, h]

theorem accL_left (r : Nat) (l1 l2 : List Std.U8) (a m : Nat) (h : 16 * m ≤ l1.length) :
    accL r (l1 ++ l2) a m = accL r l1 a m := by
  induction m with
  | zero => rw [accL_zero, accL_zero]
  | succ m ih =>
    rw [accL_succ, accL_succ, ih (by omega)]
    exact blk_congr _ _ _ _ _ _ (slice_append_left _ _ _ _ (by omega) (by omega))

/-- Blocks past a whole-block prefix continue from the prefix's accumulator. -/
theorem accL_append (r : Nat) (l1 l2 : List Std.U8) (a n k : Nat) (h : l1.length = 16 * n) :
    accL r (l1 ++ l2) a (n + k) = accL r l2 (accL r l1 a n) k := by
  induction k with
  | zero => rw [Nat.add_zero, accL_zero]; exact accL_left r l1 l2 a n (by omega)
  | succ k ih =>
    rw [← Nat.add_assoc, accL_succ, accL_succ, ih]
    apply blk_congr
    rw [show 16 * (n + k) = l1.length + 16 * k by omega,
      show l1.length + 16 * k + 16 = l1.length + (16 * k + 16) by omega, slice_append_right]

theorem pow_256_16 : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num

theorem stepFn_blk (r : Nat) (M : List Std.U8) (a k : Nat) (h : 16 * k + 16 ≤ M.length) :
    stepFn r (bytesOf M) a k = blk r M a k := by
  have hl : (M.slice (16 * k) (16 * k + 16)).length = 16 := by
    rw [Poly1305.slice_length]; omega
  rw [stepFn, blk, num_spec, hl, pow_256_16, P_eq]

theorem accK_accL (r : Nat) (M : List Std.U8) (n k : Nat) (h : M.length = 16 * n) (hk : k ≤ n) :
    accK r (bytesOf M) k = accL r M 0 k := by
  induction k with
  | zero => simp only [accK, accL, List.range_zero, List.foldl_nil]
  | succ k ih =>
    rw [accK_succ, accL_succ, ← ih (by omega)]
    exact stepFn_blk r M _ k (by omega)

/-- Section 2.5.1's accumulator over a whole number of blocks. -/
theorem accumulate_accL (r : Nat) (M : List Std.U8) (n : Nat) (h : M.length = 16 * n) :
    Aead.Spec.Poly1305.accumulate r (bytesOf M) = accL r M 0 n := by
  rw [accumulate_eq, bytesOf_size, h, show (16 * n + 15) / 16 = n by omega]
  exact accK_accL r M n n h (le_refl n)

/-! ## `absorb_padded`: a message and its `pad16` -/

/-- Section 2.8.1's `pad16(x)` as octets. -/
def padL (l : List Std.U8) : List Std.U8 := List.replicate ((16 - l.length % 16) % 16) 0#u8

theorem padded_length (l : List Std.U8) :
    (l ++ padL l).length = 16 * ((l.length + 15) / 16) := by
  simp only [padL, List.length_append, List.length_replicate]
  omega

theorem padded_getElem! (l : List Std.U8) (i : Nat) (hi : i < 16 * ((l.length + 15) / 16)) :
    (l ++ padL l)[i]! = if i < l.length then l[i]! else 0#u8 := by
  have hlen := padded_length l
  rw [getElem!_pos (l ++ padL l) i (by omega)]
  split
  · rename_i h
    rw [List.getElem_append_left h, getElem!_pos l i h]
  · rename_i h
    rw [List.getElem_append_right (by omega)]
    simp [padL]

theorem ext! (a b : List Std.U8) (hl : a.length = b.length) (h : ∀ i < a.length, a[i]! = b[i]!) :
    a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

/-- What `absorb_padded`'s block loop keeps: the key, and section 2.5.1's accumulator over the
whole blocks before `off`, from `a0`. -/
structure Padding (acc0 : poly1305.limbs64.Limbs64) (msg : List Std.U8) (a0 : Nat)
    (acc : poly1305.limbs64.Limbs64) (off : Nat) : Prop where
  inv : Inv acc
  r : acc.r = acc0.r
  s : acc.s = acc0.s
  aligned : off % 16 = 0
  le : off ≤ msg.length
  acc : hval acc.h % Limbs64.P = accL (rval acc0) (msg ++ padL msg) a0 (off / 16)

theorem padded_loop0_spec (acc0 : poly1305.limbs64.Limbs64) (data : Slice Std.U8)
    (len : Std.Usize) (hlen : len.val = data.length) (a0 : Nat) (acc : poly1305.limbs64.Limbs64)
    (off : Std.Usize) (h : Padding acc0 data.val a0 acc off.val) :
    poly1305.absorb_padded_loop0 acc data len off ⦃ p =>
      Padding acc0 data.val a0 p.1 p.2.val ∧ data.length - p.2.val < 16 ⦄ := by
  unfold poly1305.absorb_padded_loop0
  apply loop.spec_decr_nat
    (fun (p : poly1305.limbs64.Limbs64 × Std.Usize) => data.length - p.2.val)
    (fun p => Padding acc0 data.val a0 p.1 p.2.val)
  · rintro ⟨a, o⟩ ha
    simp only at ha ⊢
    unfold poly1305.absorb_padded_loop0.body
    have hB : poly1305.BLOCK_BYTES = 16#usize := by simp [poly1305.BLOCK_BYTES]
    simp only [hB]
    have hml : data.val.length = data.length := rfl
    have hle := ha.le
    step as ⟨i, hi⟩
    split
    · rename_i hge
      have hat : o.val + 16 ≤ data.length := by scalar_tac
      step with block_spec a ha.inv data o true hat as ⟨a1, hinv, hr, hs1, hs, hh⟩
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
    poly1305.absorb_padded_loop1 data len off (Array.repeat 16#usize 0#u8) 0#usize ⦃ b =>
      ∀ j < 16, b.val[j]! = if off.val + j < data.length then data.val[off.val + j]! else 0#u8 ⦄ := by
  unfold poly1305.absorb_padded_loop1
  apply loop.spec_decr_nat (fun (p : Array Std.U8 16#usize × Std.Usize) => 16 - p.2.val)
    (fun p => p.2.val ≤ 16 ∧ off.val + p.2.val ≤ data.length ∧
      ∀ j < 16, p.1.val[j]! = if j < p.2.val then data.val[off.val + j]! else 0#u8)
  · rintro ⟨b, i⟩ ⟨hi16, hil, hb⟩
    simp only at hi16 hil hb ⊢
    unfold poly1305.absorb_padded_loop1.body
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
theorem absorb_padded_spec (acc : poly1305.limbs64.Limbs64) (data : Slice Std.U8) (inv : Inv acc) :
    poly1305.absorb_padded acc data ⦃ acc' => Inv acc' ∧ acc'.r = acc.r ∧ acc'.s = acc.s ∧
      hval acc'.h % Limbs64.P = accL (rval acc) (data.val ++ padL data.val) (hval acc.h % Limbs64.P)
        ((data.length + 15) / 16) ⦄ := by
  unfold poly1305.absorb_padded
  have hml : data.val.length = data.length := rfl
  step with padded_loop0_spec acc data (Slice.len data) (by simp) (hval acc.h % Limbs64.P) acc
    0#usize ⟨inv, rfl, rfl, by simp, by simp, by simp [accL_zero]⟩ as ⟨a, o, ha, hlt⟩
  split
  · rename_i hol
    have hol' : o.val < data.length := by scalar_tac
    have hal := ha.aligned
    step with padded_loop1_spec data (Slice.len data) (by simp) o (by omega) hlt as ⟨b, hb⟩
    step as ⟨s1, hs1⟩
    have hs1v : s1.val = b.val := by simp [hs1]
    have hs1l : s1.length = 16 := by simp [Slice.length, hs1v]
    step with block_spec a ha.inv s1 0#usize true (by rw [hs1l]; simp) as ⟨a1, hinv, hr, _, hs, hh⟩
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

/-! ## `mac_data` as octets -/

theorem pad16_bytesOf (l : List Std.U8) :
    Aead.Spec.ChaCha20Poly1305.pad16 (bytesOf l) = bytesOf (padL l) := by
  unfold Aead.Spec.ChaCha20Poly1305.pad16 padL
  rw [bytesOf_size]
  apply ByteArray.ext
  split
  · rename_i h
    rw [show (16 - l.length % 16) % 16 = 0 by omega]
    simp [bytesOf]
  · rename_i h
    rw [show (16 - l.length % 16) % 16 = 16 - l.length % 16 by omega]
    simp [bytesOf, Aead.Spec.zeros, toU8]

theorem leNum_to_le_bytes64 (x : Std.U64) :
    leNum (core.num.U64.to_le_bytes x).val = x.val := by
  simp only [core.num.U64.to_le_bytes, Array.from_val, leNum, List.map_map]
  have : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := rfl
  rw [this, List.map_id, ← fromLEBytes_toNat, BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

theorem numToLeBytes_eq (x : Std.U64) :
    Aead.Spec.numToLeBytes x.val 8 = bytesOf (core.num.U64.to_le_bytes x).val := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Aead.Spec.numToLeBytes, bytesOf, List.toList_toArray, Array.toList_ofFn]
  apply leU_inj _ _ (by simp)
  rw [leU_ofFn, leU_map, leNum_to_le_bytes64]
  have := x.hBounds
  exact Nat.mod_eq_of_lt (by simpa using this)

/-! ## `tag` -/

theorem cast64 (n : Std.Usize) : (UScalar.cast UScalarTy.U64 n).val = n.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using usize_lt_64 n)

/-- `tag(otk, aad, ciphertext)`: section 2.8.1's `poly1305_mac(mac_data, otk)`. -/
theorem tag_spec (otk : Array Std.U8 32#usize) (aad ct : Slice Std.U8) :
    chacha20poly1305.tag otk aad ct ⦃ t =>
      t.val.map toU8 = (Aead.Spec.Poly1305.mac
        (Aead.Spec.ChaCha20Poly1305.macData (bytesOf aad.val) (bytesOf ct.val))
        (keyVec otk)).toList ⦄ := by
  unfold chacha20poly1305.tag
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
    ⟨a3, hinv3, hr3, _, hs3, hh3⟩
  step with Chacha20Poly1305.Poly1305.tag_spec a3 hinv3.h2 as ⟨t, ht⟩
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
  have hacc : hval a3.h % Limbs64.P = accL (rval st)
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

/-! ## `seal` and `open` -/

theorem check_length_spec (len : Std.Usize) :
    chacha20poly1305.check_length len ⦃ r =>
      r = if len.val ≤ Aead.Spec.ChaCha20Poly1305.pMax then .Ok () else .Err aead_ciphers.error.Error.TooLong ⦄ := by
  unfold chacha20poly1305.check_length chacha20poly1305.P_MAX chacha20.BLOCKS
  have hBB : chacha20.BLOCK_BYTES = 64#usize := by simp [chacha20.BLOCK_BYTES]
  have hc64 : (UScalar.cast UScalarTy.U64 (64#usize)).val = 64 := by
    rw [UScalar.cast_val_eq]; simp
  simp only [hBB, lift, bind_ok]
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  step as ⟨p, hp⟩
  have hpv : p.val = Aead.Spec.ChaCha20Poly1305.pMax := by
    rw [hp, hb1, hc64, hb]; simp [U64.size, U64.numBits, Aead.Spec.ChaCha20Poly1305.pMax]
  split
  · rename_i hgt
    have h1 : (UScalar.cast UScalarTy.U64 len).val > p.val := hgt
    rw [cast64, hpv] at h1
    simp only [WP.spec_ok]
    rw [if_neg (by omega)]
  · rename_i hgt
    have h1 : ¬ (UScalar.cast UScalarTy.U64 len).val > p.val := hgt
    rw [cast64, hpv] at h1
    simp only [WP.spec_ok]
    rw [if_pos (by omega)]

/-- Octets 0 to 31 of block 0 are section 2.6's `poly1305_key_gen`. -/
theorem one_time_key_octets (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, Chacha20Poly1305.ChaCha20.wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j))
    (otk : Array Std.U8 32#usize)
    (hotk : ∀ i < 32, otk.val[i]! = serS (blockW kw 0#u32 nw) i) :
    keyVec otk = Aead.Spec.ChaCha20Poly1305.poly1305KeyGen (octVec key) (octVec nonce) := by
  apply Vector.ext
  intro i hi
  have he := ks_eq key nonce kw nw 0#u32 hk hn i
  have h64 : i % 64 = i := Nat.mod_eq_of_lt (by omega)
  have h0 : i / 64 = 0 := by omega
  simp only [ks, h64, h0, ctrAt_zero, Nat.add_zero] at he
  rw [← hotk i hi] at he
  simp only [keyVec, Aead.Spec.ChaCha20Poly1305.poly1305KeyGen, Vector.getElem_ofFn,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_map]
  rw [← getElem!_pos otk.val i (by simp; omega), he]
  rfl

/-- `one_time_key`: section 2.6's `poly1305_key_gen`, octets 0 to 31 of block 0. -/
theorem one_time_key_spec (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, Chacha20Poly1305.ChaCha20.wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j)) :
    chacha20poly1305.one_time_key kw nw ⦃ otk =>
      keyVec otk = Aead.Spec.ChaCha20Poly1305.poly1305KeyGen (octVec key) (octVec nonce) ⦄ := by
  unfold chacha20poly1305.one_time_key
  step with first_half_block_spec kw 0#u32 nw as ⟨otk, hotk⟩
  exact one_time_key_octets key nonce kw nw hk hn otk hotk

theorem seal_eq (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (aad buf : Slice Std.U8) :
    chacha20poly1305.seal kw nw aad buf =
      sealForm buf (chacha20poly1305.check_length buf.len)
        (chacha20poly1305.one_time_key kw nw) (chacha20.xor_keystream kw 1#u32 nw buf)
        (fun k b => chacha20poly1305.tag k aad b) := by
  unfold chacha20poly1305.seal sealForm
  simp only [ct_wipe.secret.Secret.new, ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref,
    bind_ok]
  exact bind_congr fun r => bind_congr fun cf => by cases cf <;> rfl

theorem open_eq (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (aad buf : Slice Std.U8) (expected : Array Std.U8 16#usize) :
    chacha20poly1305.open kw nw aad buf expected =
      openForm aead_ciphers.error.Error.Unauthentic buf expected _root_.aead_ciphers.TAG_BYTES (chacha20poly1305.check_length buf.len)
        (chacha20poly1305.one_time_key kw nw) (chacha20.xor_keystream kw 1#u32 nw buf)
        (fun k b => chacha20poly1305.tag k aad b) := by
  unfold chacha20poly1305.open openForm
  simp only [ct_wipe.secret.Secret.new, ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref,
    chacha20_poly1305.aead_ciphers.TAG_BYTES, bind_ok]
  exact bind_congr fun r => bind_congr fun cf => by cases cf <;> rfl

/-- `seal`: section 2.8.1's `chacha20_aead_encrypt`, the ciphertext in place and the tag, or
`TooLong` with the buffer untouched where the spec has no encryption. -/
theorem seal_spec (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, Chacha20Poly1305.ChaCha20.wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j))
    (aad buf : Slice Std.U8) :
    chacha20poly1305.seal kw nw aad buf ⦃ r =>
      match Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf buf.val) with
      | some (ct, tag) => ∃ t, r.1 = .Ok t ∧ bytesOf r.2.val = ct ∧ t.val.map toU8 = tag.toList
      | none => r.1 = .Err aead_ciphers.error.Error.TooLong ∧ r.2 = buf ⦄ := by
  rw [seal_eq]
  refine seal_form aead_ciphers.error.Error.TooLong (octVec key) (octVec nonce) aad buf _ _ _ _
    (by simpa [lengthResult] using check_length_spec buf.len)
    (one_time_key_spec key nonce kw nw hk hn) (fun hp => ?_) (fun k b => tag_spec k aad b)
  have hfit := pmax_fits buf.length hp
  refine WP.spec_mono (xor_keystream_spec kw 1#u32 nw buf hfit) (fun b1 hb1 => ?_)
  rw [← encrypt_bytes key nonce kw nw 1#u32 hk hn buf.val b1.val hfit hb1.1 hb1.2, wd_one]

/-- `open`: section 2.8's decryption, the plaintext in place when the tag matches. Otherwise
`TooLong` with the buffer untouched, or `Unauthentic` with the buffer zeroed. -/
theorem open_spec (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, Chacha20Poly1305.ChaCha20.wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j))
    (aad buf : Slice Std.U8) (expected : Array Std.U8 16#usize) :
    chacha20poly1305.open kw nw aad buf expected ⦃ r =>
      match Aead.Spec.ChaCha20Poly1305.decrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf buf.val) (tagVec expected) with
      | some pt => r.1 = .Ok () ∧ bytesOf r.2.val = pt
      | none =>
        if Aead.Spec.ChaCha20Poly1305.pMax < buf.length
        then r.1 = .Err aead_ciphers.error.Error.TooLong ∧ r.2 = buf
        else r.1 = .Err aead_ciphers.error.Error.Unauthentic ∧ r.2.val = List.replicate buf.length 0#u8 ⦄ := by
  rw [open_eq]
  refine open_form aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic (octVec key) (octVec nonce) aad buf
    expected _root_.aead_ciphers.TAG_BYTES (by simp [_root_.aead_ciphers.TAG_BYTES]) _ _ _ _
    (by simpa [lengthResult] using check_length_spec buf.len)
    (one_time_key_spec key nonce kw nw hk hn) (fun hp => ?_) (fun k b => tag_spec k aad b)
  have hfit := pmax_fits buf.length hp
  refine WP.spec_mono (xor_keystream_spec kw 1#u32 nw buf hfit) (fun b1 hb1 => ?_)
  rw [← encrypt_bytes key nonce kw nw 1#u32 hk hn buf.val b1.val hfit hb1.1 hb1.2, wd_one]

/-! ## XChaCha20-Poly1305 -/

/-- A spec octet string as an extracted array. -/
def arrOf {N : Std.Usize} (v : Vector UInt8 N.val) : Array Std.U8 N :=
  Array.make N (v.toList.map (fun b => (⟨b.toBitVec⟩ : Std.U8))) (by simp)

theorem octVec_arrOf {N : Std.Usize} (v : Vector UInt8 N.val) : octVec (arrOf v) = v := by
  apply Vector.ext
  intro i hi
  simp only [octVec, arrOf, Array.make_val, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_map, Vector.getElem_toList]
  rfl

theorem bytesOf_arrOf {N : Std.Usize} (v : Vector UInt8 N.val) :
    bytesOf (arrOf v).val = Aead.Spec.toBytes v := by
  rw [← toBytes_octVec, octVec_arrOf]

theorem arrOf_get! {N : Std.Usize} (v : Vector UInt8 N.val) (k : Nat) (hk : k < N.val) :
    (arrOf v).val[k]! = ⟨v[k].toBitVec⟩ := by
  rw [getElem!_pos _ k (by simp [arrOf]; omega)]
  simp only [arrOf, Array.make_val, List.getElem_map, Vector.getElem_toList]

theorem u8_toU8 (x : Std.U8) : (⟨(toU8 x).toBitVec⟩ : Std.U8) = x := rfl

theorem xchacha_nonce_spec (nonce : Array Std.U8 24#usize) :
    chacha20poly1305.xchacha_nonce nonce ⦃ r => ∀ j < 3, Chacha20Poly1305.ChaCha20.wd r.val[j]! =
      Aead.Spec.le32At (bytesOf (arrOf (N := 12#usize)
        (Aead.Spec.XChaCha20.chachaNonce (octVec nonce))).val) (4 * j) ⦄ := by
  unfold chacha20poly1305.xchacha_nonce
  have hl : nonce.val.length = 24 := by simp
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [Array.val_to_slice] at hi hi1
  have hc : ∀ k (hk : k < 12), (arrOf (N := 12#usize)
      (Aead.Spec.XChaCha20.chachaNonce (octVec nonce))).val[k]! =
      if k < 4 then 0#u8 else nonce.val[k + 12]! := by
    intro k hk
    rw [arrOf_get! (N := 12#usize) _ k hk]
    simp only [Aead.Spec.XChaCha20.chachaNonce, Vector.getElem_ofFn]
    split
    · rfl
    · simp only [octVec, Vector.getElem_mk, List.getElem_toArray, List.getElem_map]
      rw [getElem!_pos nonce.val (k + 12) (by omega)]
      rfl
  intro j hj
  interval_cases j
  · apply wd_le32 _ 0 (by simp) _
    simp only [hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
      Array.make_val, List.getElem!_cons_zero, Nat.reduceLT, ↓reduceIte]
    rfl
  · apply wd_le32 _ 4 (by simp) _
    simp only [hc 4 (by omega), hc 5 (by omega), hc 6 (by omega), hc 7 (by omega),
      Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.reduceLT, ↓reduceIte,
      Nat.reduceAdd]
    exact hi
  · apply wd_le32 _ 8 (by simp) _
    simp only [hc 8 (by omega), hc 9 (by omega), hc 10 (by omega), hc 11 (by omega),
      Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.reduceLT, ↓reduceIte,
      Nat.reduceAdd]
    exact hi1

theorem xchacha_subkey_spec (key : Array Std.U8 32#usize) (kw : Array Std.U32 8#usize)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) :
    chacha20poly1305.xchacha_subkey kw nonce ⦃ r => ∀ j < 8, Chacha20Poly1305.ChaCha20.wd r.val[j]! =
      Aead.Spec.le32At (bytesOf (arrOf (N := 32#usize)
        (Aead.Spec.XChaCha20.subkey (octVec key) (octVec nonce))).val) (4 * j) ⦄ := by
  unfold chacha20poly1305.xchacha_subkey
  simp only [lift, bind_ok, Array.to_slice_mut]
  step as ⟨s1, hs1, hs1l⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
    (Array.repeat 16#usize 0#u8).to_slice s1 (by simp [hs1l]) as ⟨s2, hs2⟩
  subst hs2
  step with hchacha20_spec key kw hk _ as ⟨r, hr⟩
  have hv : octVec ((Array.repeat 16#usize 0#u8).from_slice s2) =
      Vector.ofFn fun i : Fin 16 => (octVec nonce)[i.val] := by
    apply Vector.ext
    intro i hi
    replace hi : i < 16 := by simpa using hi
    have hn : nonce.val.length = 24 := by simp
    simp only [octVec, Vector.getElem_mk, List.getElem_toArray, List.getElem_map,
      Vector.getElem_ofFn]
    congr 1
    rw [← getElem!_pos _ i (by simp; omega), ← getElem!_pos nonce.val i (by omega),
      Array.from_slice_val _ _ (by simp [hs1l]), hs1, Array.val_to_slice,
      List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
    simp
  rename_i j hj
  rw [hr j hj, hv, bytesOf_arrOf]
  rfl

/-! ## The public types -/

theorem chacha_new_spec (key : Array Std.U8 32#usize) :
    chacha20poly1305.ChaCha20Poly1305.new key ⦃ c => ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! =
      Aead.Spec.le32At (bytesOf key.val) (4 * j) ⦄ := by
  unfold chacha20poly1305.ChaCha20Poly1305.new
  step with key_words_new_spec key as ⟨kw, hkw⟩
  exact hkw

theorem xchacha_new_spec (key : Array Std.U8 32#usize) :
    chacha20poly1305.XChaCha20Poly1305.new key ⦃ c => ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! =
      Aead.Spec.le32At (bytesOf key.val) (4 * j) ⦄ := by
  unfold chacha20poly1305.XChaCha20Poly1305.new
  step with key_words_new_spec key as ⟨kw, hkw⟩
  exact hkw

/-- `ChaCha20Poly1305::seal_in_place_detached` from `new(key)`: RFC 8439 section 2.8. -/
theorem chacha_seal_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad buf : Slice Std.U8) :
    chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached c nonce aad buf ⦃ r =>
      match Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf buf.val) with
      | some (ct, tag) => ∃ t, r.1 = .Ok t ∧ bytesOf r.2.val = ct ∧ t.val.map toU8 = tag.toList
      | none => r.1 = .Err aead_ciphers.error.Error.TooLong ∧ r.2 = buf ⦄ := by
  unfold chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached
  step with nonce_words_spec nonce as ⟨nw, hn⟩
  exact seal_spec key nonce c.key nw hk hn aad buf

/-- `ChaCha20Poly1305::open_in_place_detached` from `new(key)`: RFC 8439 section 2.8. -/
theorem chacha_open_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad buf : Slice Std.U8) (tag : Array Std.U8 16#usize) :
    chacha20poly1305.ChaCha20Poly1305.open_in_place_detached c nonce aad buf tag ⦃ r =>
      match Aead.Spec.ChaCha20Poly1305.decrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf buf.val) (tagVec tag) with
      | some pt => r.1 = .Ok () ∧ bytesOf r.2.val = pt
      | none =>
        if Aead.Spec.ChaCha20Poly1305.pMax < buf.length
        then r.1 = .Err aead_ciphers.error.Error.TooLong ∧ r.2 = buf
        else r.1 = .Err aead_ciphers.error.Error.Unauthentic ∧ r.2.val = List.replicate buf.length 0#u8 ⦄ := by
  unfold chacha20poly1305.ChaCha20Poly1305.open_in_place_detached
  step with nonce_words_spec nonce as ⟨nw, hn⟩
  exact open_spec key nonce c.key nw hk hn aad buf tag

/-- `XChaCha20Poly1305::seal_in_place_detached` from `new(key)`: the XChaCha draft's
AEAD_XChaCha20_Poly1305 encryption. -/
theorem xchacha_seal_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad buf : Slice Std.U8) :
    chacha20poly1305.XChaCha20Poly1305.seal_in_place_detached c nonce aad buf ⦃ r =>
      match Aead.Spec.XChaCha20.aeadEncrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf buf.val) with
      | some (ct, tag) => ∃ t, r.1 = .Ok t ∧ bytesOf r.2.val = ct ∧ t.val.map toU8 = tag.toList
      | none => r.1 = .Err aead_ciphers.error.Error.TooLong ∧ r.2 = buf ⦄ := by
  unfold chacha20poly1305.XChaCha20Poly1305.seal_in_place_detached
  step with xchacha_subkey_spec key c.key hk nonce as ⟨sk, hsk⟩
  step with xchacha_nonce_spec nonce as ⟨nw, hn⟩
  have h := seal_spec _ _ sk nw hsk hn aad buf
  rw [octVec_arrOf, octVec_arrOf] at h
  exact h

/-- `XChaCha20Poly1305::open_in_place_detached` from `new(key)`: the XChaCha draft's
AEAD_XChaCha20_Poly1305 decryption. -/
theorem xchacha_open_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad buf : Slice Std.U8) (tag : Array Std.U8 16#usize) :
    chacha20poly1305.XChaCha20Poly1305.open_in_place_detached c nonce aad buf tag ⦃ r =>
      match Aead.Spec.XChaCha20.aeadDecrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf buf.val) (tagVec tag) with
      | some pt => r.1 = .Ok () ∧ bytesOf r.2.val = pt
      | none =>
        if Aead.Spec.ChaCha20Poly1305.pMax < buf.length
        then r.1 = .Err aead_ciphers.error.Error.TooLong ∧ r.2 = buf
        else r.1 = .Err aead_ciphers.error.Error.Unauthentic ∧ r.2.val = List.replicate buf.length 0#u8 ⦄ := by
  unfold chacha20poly1305.XChaCha20Poly1305.open_in_place_detached
  step with xchacha_subkey_spec key c.key hk nonce as ⟨sk, hsk⟩
  step with xchacha_nonce_spec nonce as ⟨nw, hn⟩
  have h := open_spec _ _ sk nw hsk hn aad buf tag
  rw [octVec_arrOf, octVec_arrOf] at h
  exact h

/-! ## The vector-returning `seal` and `open` -/

/-- Whether section 2.8's decryption refuses the text for its length or for its tag. -/
def openErr (n : Nat) : aead_ciphers.error.Error :=
  if Aead.Spec.ChaCha20Poly1305.pMax < n then .TooLong else .Unauthentic

/-- `ChaCha20Poly1305::seal`: section 2.8's ciphertext followed by its tag. -/
theorem chacha_seal_vec_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    chacha20poly1305.ChaCha20Poly1305.seal c nonce aad pt ⦃ r =>
      match Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf pt.val) with
      | some (ct, tag) => ∃ v, r = .Ok v ∧ bytesOf v.val = ct ++ Aead.Spec.toBytes tag
      | none => r = .Err aead_ciphers.error.Error.TooLong ⦄ := by
  unfold chacha20poly1305.ChaCha20Poly1305.seal
  exact seal_vec_of_sealed aead_ciphers.error.Error.TooLong pt hpt
    (Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce) (bytesOf aad.val))
    (fun ct tag h => by
      rw [aead_encrypt_size _ _ _ _ _ _ h, bytesOf_size])
    (fun s => chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached c nonce aad s)
    (fun b => chacha_seal_spec key c hk nonce aad b) aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

/-- `XChaCha20Poly1305::seal`: the XChaCha draft's ciphertext followed by its tag. -/
theorem xchacha_seal_vec_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    chacha20poly1305.XChaCha20Poly1305.seal c nonce aad pt ⦃ r =>
      match Aead.Spec.XChaCha20.aeadEncrypt (octVec key) (octVec nonce) (bytesOf aad.val)
          (bytesOf pt.val) with
      | some (ct, tag) => ∃ v, r = .Ok v ∧ bytesOf v.val = ct ++ Aead.Spec.toBytes tag
      | none => r = .Err aead_ciphers.error.Error.TooLong ⦄ := by
  unfold chacha20poly1305.XChaCha20Poly1305.seal
  exact seal_vec_of_sealed aead_ciphers.error.Error.TooLong pt hpt
    (Aead.Spec.XChaCha20.aeadEncrypt (octVec key) (octVec nonce) (bytesOf aad.val))
    (fun ct tag h => by
      unfold Aead.Spec.XChaCha20.aeadEncrypt at h
      rw [aead_encrypt_size _ _ _ _ _ _ h, bytesOf_size])
    (fun s => chacha20poly1305.XChaCha20Poly1305.seal_in_place_detached c nonce aad s)
    (fun b => xchacha_seal_spec key c hk nonce aad b) aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem chacha_open_vec_eq (c : chacha20poly1305.ChaCha20Poly1305)
    (nonce : Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    chacha20poly1305.ChaCha20Poly1305.open c nonce aad sealed =
      openVecForm aead_ciphers.error.Error.Unauthentic sealed
        (fun s t => chacha20poly1305.ChaCha20Poly1305.open_in_place_detached c nonce aad s t) := by
  unfold chacha20poly1305.ChaCha20Poly1305.open openVecForm
  refine bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p => exact bind_congr fun _ => bind_congr fun _ => bind_congr fun cf => by cases cf <;> rfl

/-- `ChaCha20Poly1305::open`: the last 16 octets are the tag, and the rest opens with section
2.8's decryption. -/
theorem chacha_open_vec_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    chacha20poly1305.ChaCha20Poly1305.open c nonce aad sealed ⦃ r =>
      if h : 16 ≤ sealed.length then
        match Aead.Spec.ChaCha20Poly1305.decrypt (octVec key) (octVec nonce) (bytesOf aad.val)
            (bytesOf (sealed.val.take (sealed.length - 16)))
            (tagVec (Array.make 16#usize (sealed.val.drop (sealed.length - 16))
              (by rw [List.length_drop]; simp only [Slice.length] at h ⊢; simp; omega))) with
        | some pt => ∃ v, r = .Ok v ∧ bytesOf v.val = pt
        | none => r = .Err (openErr (sealed.length - 16))
      else r = .Err aead_ciphers.error.Error.Unauthentic ⦄ := by
  rw [chacha_open_vec_eq]
  exact open_vec_of_opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic sealed
    (Aead.Spec.ChaCha20Poly1305.decrypt (octVec key) (octVec nonce) (bytesOf aad.val))
    (fun s t => chacha20poly1305.ChaCha20Poly1305.open_in_place_detached c nonce aad s t)
    (fun b t => chacha_open_spec key c hk nonce aad b t)

theorem xchacha_open_vec_eq (c : chacha20poly1305.XChaCha20Poly1305)
    (nonce : Array Std.U8 24#usize) (aad sealed : Slice Std.U8) :
    chacha20poly1305.XChaCha20Poly1305.open c nonce aad sealed =
      openVecForm aead_ciphers.error.Error.Unauthentic sealed
        (fun s t => chacha20poly1305.XChaCha20Poly1305.open_in_place_detached c nonce aad s t) := by
  unfold chacha20poly1305.XChaCha20Poly1305.open openVecForm
  refine bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p => exact bind_congr fun _ => bind_congr fun _ => bind_congr fun cf => by cases cf <;> rfl

/-- `XChaCha20Poly1305::open`: the last 16 octets are the tag, and the rest opens with the
XChaCha draft's decryption. -/
theorem xchacha_open_vec_spec (key : Array Std.U8 32#usize) (c : chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, Chacha20Poly1305.ChaCha20.wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad sealed : Slice Std.U8) :
    chacha20poly1305.XChaCha20Poly1305.open c nonce aad sealed ⦃ r =>
      if h : 16 ≤ sealed.length then
        match Aead.Spec.XChaCha20.aeadDecrypt (octVec key) (octVec nonce) (bytesOf aad.val)
            (bytesOf (sealed.val.take (sealed.length - 16)))
            (tagVec (Array.make 16#usize (sealed.val.drop (sealed.length - 16))
              (by rw [List.length_drop]; simp only [Slice.length] at h ⊢; simp; omega))) with
        | some pt => ∃ v, r = .Ok v ∧ bytesOf v.val = pt
        | none => r = .Err (openErr (sealed.length - 16))
      else r = .Err aead_ciphers.error.Error.Unauthentic ⦄ := by
  rw [xchacha_open_vec_eq]
  exact open_vec_of_opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic sealed
    (Aead.Spec.XChaCha20.aeadDecrypt (octVec key) (octVec nonce) (bytesOf aad.val))
    (fun s t => chacha20poly1305.XChaCha20Poly1305.open_in_place_detached c nonce aad s t)
    (fun b t => xchacha_open_spec key c hk nonce aad b t)

end Chacha20Poly1305.Aead
