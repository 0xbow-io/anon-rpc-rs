import AesGcm.Proofs.GhashHash

/-!
# Counter blocks against SP 800-38D section 6.2

`inc_32` adds one to the block's low 32 bits modulo `2^32` and keeps the high 96. Read through
`int`, `k` applications of it add `k` to the low 32 bits (`inc32_iter`), and `counter_block`
(`src/gcm.rs`) returns that block for `k = n` (`counter_block_spec`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.GcmCtr

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash

/-- `int(X)` with `k` added to its low 32 bits modulo `2^32`. -/
def incN (x k : Nat) : Nat := x / 2 ^ 32 * 2 ^ 32 + (x % 2 ^ 32 + k) % 2 ^ 32

theorem incN_lt (x k : Nat) (hx : x < 2 ^ 128) : incN x k < 2 ^ 128 := by
  unfold incN; omega

theorem incN_incN (x a b : Nat) : incN (incN x a) b = incN x (a + b) := by
  unfold incN; omega

theorem incN_zero (x : Nat) : incN x 0 = x := by
  unfold incN; omega

theorem foldl_beStep_init (l : List UInt8) (a : Nat) :
    l.foldl beStep a = a * 256 ^ l.length + l.foldl beStep 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (beStep a x), ih (beStep 0 x)]
    simp only [beStep, pow_succ]
    ring

theorem int_mod_eq (X : Block) : int X % 2 ^ 32 = (X.toList.drop 12).foldl beStep 0 := by
  rw [int_eq]
  conv_lhs => rw [← List.take_append_drop 12 X.toList, List.foldl_append, foldl_beStep_init]
  have hl := foldl_beStep_lt (X.toList.drop 12)
  simp only [Vector.length_toList, List.length_drop] at hl ⊢
  omega

/-- The counter `inc_32` reads, `int(LSB_32(X))`, is `int(X) mod 2^32`. -/
theorem ctr_eq (X : Block) : beBytesToNum (slice (toBytes X) 12 16) = int X % 2 ^ 32 := by
  rw [beBytesToNum_eq, int_mod_eq]
  congr 1
  simp only [slice, toBytes, ByteArray.data_extract, Array.toList_extract, Vector.toList]
  rw [List.extract_eq_take_drop]
  simp

/-- Section 6.2's `inc_32(X)`, read through `int`. -/
theorem inc32_eq (X : Block) : inc32 X = ofInt (incN (int X) 1) := by
  have hx := int_lt X
  apply Vector.ext
  intro i hi
  apply UInt8.toNat_inj.mp
  rw [ofInt_getElem _ i hi]
  simp only [inc32, Vector.getElem_ofFn, ctr_eq]
  have hd := fun k (hk : k < 16) => int_digit X k hk
  unfold incN
  split
  · simp only [Fin.getElem_fin]
    rw [← hd i hi]
    interval_cases i <;> norm_num <;> omega
  · simp only [UInt8.toNat_ofNat']
    interval_cases i <;> norm_num <;> omega

/-- `k` applications of `inc_32` add `k` to the low 32 bits modulo `2^32`. -/
theorem inc32_iter (X : Block) (k : Nat) : inc32^[k] X = ofInt (incN (int X) k) := by
  induction k with
  | zero => simp [incN_zero, ofInt_int]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, inc32_eq, int_ofInt _ (incN_lt _ _ (int_lt X)), incN_incN]

theorem u8s_length (l : List Std.U8) : (u8s l).length = l.length := by simp [u8s]

/-- `from_be_bytes` on `L` octets is their big-endian value. -/
theorem fromBE_toNat (l : List Std.U8) (h : 8 * (l.map U8.bv).length = 8 * l.length) :
    ((BitVec.fromBEBytes (l.map U8.bv)).cast h).toNat = (u8s l).foldl beStep 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BitVec.toNat_cast, ← BitVec.getElem!_eq_testBit_toNat, BitVec.fromBEBytes,
    BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!]
  by_cases hj : j < 8 * l.length
  · have hk : l.length - 1 - j / 8 < (u8s l).length := by rw [u8s_length]; omega
    have hd := foldl_beStep_digit (u8s l) (l.length - 1 - j / 8) hk
    rw [u8s_length, show l.length - 1 - (l.length - 1 - j / 8) = j / 8 by omega] at hd
    rw [testBit_eq_digit, hd]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some, u8s, List.getElem_map]
    rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (foldl_beStep_lt _)
      (by rw [u8s_length, show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp

/-- Octet `k` of `to_be_bytes` is digit `L - 1 - k` of the value. -/
theorem toBE_getElem (w : Nat) (y : BitVec w) (k : Nat) (hk : k < (w + 7) / 8) :
    (y.toBEBytes[k]!).toNat = y.toNat / 256 ^ ((w + 7) / 8 - 1 - k) % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_digit]
  simp only [BitVec.toBEBytes]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (by simp; omega),
    List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, BitVec.toLEBytes_length]
  by_cases hi : i < 8
  · have := BitVec.toLEBytes_getElem!_testBit y ((w + 7) / 8 - 1 - k) i hi
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)] at this
    simp only [Option.getD_some, Byte.testBit] at this
    rw [this, BitVec.getElem!_eq_testBit_toNat]
    simp only [hi, decide_true, Bool.true_and]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- Section 6.2: `counter_block(icb, n)` is `inc_32^n(ICB)`, read through `int`. -/
@[step] theorem counter_block_spec (icb : Array Std.U8 16#usize) (n : Std.U32) :
    gcm.counter_block icb n ⦃ r => blk r = ofInt (incN (int (blk icb)) n.val) ⦄ := by
  unfold gcm.counter_block
  step*
  have hl : icb.val.length = 16 := by simp
  have hal : a.val.length = 4 := by simp
  have hr : ∀ k < 16, (index_mut_back s2).val[k]! =
      if k < 12 then icb.val[k]! else a.val[k - 12]! := by
    intro k hk
    rw [s_post2, s2_post, s1_post]
    split
    · exact List.getElem!_setSlice!_prefix _ _ _ _ (by omega)
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Array.to_slice]; omega,
        by omega⟩]
      simp [Array.to_slice]
  have hdrop : (blk icb).toList.drop 12 = u8s [i, i1, i2, i3] := by
    apply List.ext_getElem
    · simp [blk, u8s]
    · intro m h1 h2
      simp only [u8s, List.length_map, List.length_cons, List.length_nil] at h2
      simp only [List.getElem_drop, blk, Vector.toList, List.getElem_map, u8s]
      interval_cases m <;> simp [*]
  have hi4 : i4.val = int (blk icb) % 2 ^ 32 := by
    rw [int_mod_eq, hdrop, ← fromBE_toNat _ (by simp)]
    show i4.bv.toNat = _
    rw [i4_post]
    rfl
  have hc : counter.val = (int (blk icb) % 2 ^ 32 + n.val) % 2 ^ 32 := by
    rw [counter_post, ← hi4]
    simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]
  have hx := int_lt (blk icb)
  have hd := fun j (hj : j < 16) => int_digit (blk icb) j hj
  apply Vector.ext
  intro k hk
  rw [blk_getElem _ k hk]
  apply UInt8.toNat_inj.mp
  rw [ofInt_getElem _ k hk, ← getElem!_pos, hr k hk]
  unfold incN
  split
  · rw [show (toU8 icb.val[k]!).toNat = ((blk icb)[k]).toNat by
      rw [blk_getElem _ k hk, getElem!_pos], ← hd k hk]
    interval_cases k <;> norm_num <;> omega
  · rw [show (toU8 a.val[k - 12]!).toNat = (counter.bv.toBEBytes[k - 12]!).toNat by
      rw [a_post, List.getElem!_map_eq _ _ _ (by simp; omega)]; rfl,
      toBE_getElem 32 counter.bv (k - 12) (by omega)]
    show counter.val / _ % _ = _
    rw [hc]
    interval_cases k <;> norm_num <;> omega

end AesGcm.GcmCtr
