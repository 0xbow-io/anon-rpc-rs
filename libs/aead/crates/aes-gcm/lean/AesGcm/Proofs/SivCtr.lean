import Aead.Spec.GcmSiv
import AesGcm.Proofs.SivBlock
import AesGcm.Proofs.CtrEncrypt
import AesGcm.Proofs.PolyvalGhash

/-!
# RFC 8452's counter mode on the portable backend

RFC 8452 section 4's `AES_CTR` counts in the first four octets of the block, little-endian, and
SP 800-38D's `inc_32` in the last four, big-endian. Reversing the block's octets turns one into
the other: counter block `m` from `T` is `ByteReverse(inc_32^m(ByteReverse(T)))`
(`counterBlock_eq`). So a buffer that `CtrDone (ciph ∘ ByteReverse) (int (ByteReverse T))` says
is done is RFC 8452's `AES_CTR` of it (`ctrDone_siv`), and the GCM counter-mode lemmas of
`GcmCtrLoop` and `Armv8Ctr` apply.

`siv_ctr_with` (`src/block.rs`) with the bitsliced lanes writes four counter blocks at a time,
encrypts them and XORs them into the buffer (`siv_ctr_with_spec`). It rests on no external
model.
-/

open Aeneas Aeneas.Std Result
open aes_gcm

namespace AesGcm.SivCtr

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr AesGcm.GcmCtrLoop
  AesGcm.PolyvalSpec AesGcm.Bitsliced AesGcm.AesKey AesGcm.SivBlock

/-! ## The counter blocks -/

/-- Counter block `m` from `T`, through GCM's counter on the reversed block. -/
def sivBlock (T : Block) (m : Nat) : Block := rev (ofInt (incN (int (rev T)) m))

theorem rev_ofInt_getElem (z k : Nat) (hk : k < 16) :
    ((rev (ofInt z))[k]).toNat = z / 256 ^ k % 256 := by
  simp only [rev, Vector.getElem_reverse]
  rw [ofInt_getElem _ _ (by omega)]
  congr 3
  omega

theorem int_rev_digit (T : Block) (k : Nat) (hk : k < 16) :
    int (rev T) / 256 ^ k % 256 = (T[k]).toNat := by
  have := int_digit (rev T) (15 - k) (by omega)
  rw [show 15 - (15 - k) = k by omega] at this
  rw [this]
  simp only [rev, Vector.getElem_reverse]
  congr 2
  omega

theorem sivBlock_getElem (T : Block) (m k : Nat) (hk : k < 16) :
    ((sivBlock T m)[k]).toNat =
      if k < 4 then (int (rev T) % 2 ^ 32 + m) % 2 ^ 32 / 256 ^ k % 256 else (T[k]).toNat := by
  rw [sivBlock, rev_ofInt_getElem _ _ hk]
  have hd := int_rev_digit T k hk
  unfold incN
  split
  · interval_cases k <;> omega
  · rw [← hd]
    interval_cases k <;> omega

theorem leBytes_foldr (l : List UInt8) (a : Nat) :
    l.foldr (fun x acc => acc * 256 + x.toNat) a =
      l.foldr (fun x acc => acc * 256 + x.toNat) 0 + a * 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, List.length_cons, ih, pow_succ]
    ring

theorem leBytes_lt (l : List UInt8) : l.foldr (fun x acc => acc * 256 + x.toNat) 0 < 256 ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    have := x.toNat_lt
    omega

/-- Section 4's `read_little_endian_uint32(block[0:4])` is the low 32 bits of the reversed
block's integer. -/
theorem le32_eq (T : Block) : leBytesToNum (slice (toBytes T) 0 4) = int (rev T) % 2 ^ 32 := by
  rw [← int_rev]
  unfold Polyval.int leBytesToNum
  have hl : T.toList.length = 16 := by simp
  have h1 : (slice (toBytes T) 0 4).data.toList = T.toList.take 4 := by
    simp [slice, toBytes, ByteArray.data_extract, Array.toList_extract, List.extract]
    rfl
  have h2 : (toBytes T).data.toList = T.toList.take 4 ++ T.toList.drop 4 := by
    simp [toBytes]
    rfl
  rw [← Array.foldr_toList, ← Array.foldr_toList, h1, h2, List.foldr_append,
    leBytes_foldr (T.toList.take 4) (List.foldr (fun x acc => acc * 256 + x.toNat) 0
      (T.toList.drop 4))]
  have := leBytes_lt (T.toList.take 4)
  rw [List.length_take, hl, show min 4 16 = 4 from rfl] at this ⊢
  rw [show (2 : Nat) ^ 32 = 256 ^ 4 by norm_num, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt this]

/-- RFC 8452 section 4's counter block `m` is `ByteReverse(inc_32^m(ByteReverse(T)))`. -/
theorem counterBlock_eq (T : Block) (m : Nat) : GcmSiv.counterBlock T m = sivBlock T m := by
  apply Vector.ext
  intro k hk
  apply UInt8.toNat_inj.mp
  rw [sivBlock_getElem _ _ _ hk]
  simp only [GcmSiv.counterBlock, Vector.getElem_ofFn, le32_eq]
  split
  · simp [UInt8.toNat_ofNat]
  · rfl

/-! ## The keystream -/

theorem ksByte_siv (ciph : Block → Block) (T : Block) (j : Nat) :
    ksByte (fun B => ciph (rev B)) (int (rev T)) j =
      (ciph (GcmSiv.counterBlock T (j / 16)))[j % 16]'(Nat.mod_lt _ (by decide)) := by
  rw [counterBlock_eq]
  rfl

open AesGcm.GcmGctr AesGcm.GcmSeal in
theorem ctr_fold (ciph : Block → Block) (T : Block) (X : ByteArray) (m : Nat)
    (hm : 16 * m ≤ X.size + 15) :
    ((List.range m).foldl (fun out j => out ++ xorBytes (slice X (16 * j) (16 * j + 16))
      (toBytes (ciph (GcmSiv.counterBlock T j)))) ByteArray.empty).data.toList =
      (List.range (min (16 * m) X.size)).map (fun j => X.get! j ^^^
        (ciph (GcmSiv.counterBlock T (j / 16)))[j % 16]'(Nat.mod_lt _ (by decide))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [ByteArray.data_append, Array.toList_append, ih (by omega), xorBytes_data,
      slice_size]
    rw [show min (16 * (m + 1)) X.size = min (16 * m) X.size + min 16 (X.size - 16 * m) by omega,
      List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    simp only [Function.comp]
    rw [slice_get! _ _ _ (by rw [slice_size]; exact hi), show min (16 * m) X.size = 16 * m by omega]
    have h1 : (16 * m + i) / 16 = m := by omega
    congr 1
    have hv : ∀ v : Block, v[(16 * m + i) % 16]'(by omega) = v[i]'(by omega) :=
      fun v => by congr 1; omega
    rw [hv, h1]
    simp [toBytes, ByteArray.get!, getElem!_pos, show i < 16 by omega]

theorem ctr_data (ciph : Block → Block) (T : Block) (X : ByteArray) :
    (GcmSiv.ctr ciph T X).data.toList =
      (List.range X.size).map (fun j => X.get! j ^^^
        (ciph (GcmSiv.counterBlock T (j / 16)))[j % 16]'(Nat.mod_lt _ (by decide))) := by
  have := ctr_fold ciph T X ((X.size + 15) / 16) (by omega)
  rw [show min (16 * ((X.size + 15) / 16)) X.size = X.size by omega] at this
  rw [← this]
  rfl

theorem ctr_size (ciph : Block → Block) (T : Block) (X : ByteArray) :
    (GcmSiv.ctr ciph T X).size = X.size := by
  have := congrArg List.length (ctr_data ciph T X)
  simpa using this

open AesGcm.GcmSeal in
/-- A buffer that the counter-mode loops leave done, through the reversed block, is RFC 8452's
`AES_CTR` of the buffer it started as. -/
theorem ctrDone_siv (ciph : Block → Block) (T : Block) (b0 b : Slice Std.U8)
    (h : CtrDone (fun B => ciph (rev B)) (int (rev T)) b0 b b0.length) :
    bytesOf b.val = GcmSiv.ctr ciph T (bytesOf b0.val) := by
  obtain ⟨hl, hx, _⟩ := h
  have hl' : b.val.length = b0.val.length := by simpa [Slice.length] using hl
  apply ByteArray.ext
  apply Array.ext'
  rw [ctr_data]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, bytesOf_size]
    simp [bytesOf, u8s, hl']
  · intro j h1 h2
    simp only [bytesOf, u8s, List.length_map] at h1
    replace h1 : j < b0.val.length := by simpa [hl'] using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [bytesOf_get! _ _ (by simpa using h1), ← ksByte_siv, ← hx j (by simpa [Slice.length] using h1)]
    have hb : j < b.val.length := by omega
    simp [bytesOf, u8s, List.getElem?_eq_getElem hb]

/-! ## The octets of the counter -/

/-- Octet `k` of `to_le_bytes` is digit `k` of the value. -/
theorem toLE_getElem (w : Nat) (y : BitVec w) (k : Nat) :
    (y.toLEBytes[k]!).toNat = y.toNat / 256 ^ k % 256 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_digit]
  by_cases hi : i < 8
  · have := BitVec.toLEBytes_getElem!_testBit y k i hi
    simp only [Byte.testBit] at this
    rw [this, BitVec.getElem!_eq_testBit_toNat]
    simp only [hi, decide_true, Bool.true_and]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- `u32::from_le_bytes(initial[0..4])` is section 4's `read_little_endian_uint32(block[0:4])`. -/
theorem from_le4_val (initial : Std.Array Std.U8 16#usize) (i0 i1 i2 i3 : Std.U8)
    (h0 : i0 = initial.val[0]!) (h1 : i1 = initial.val[1]!) (h2 : i2 = initial.val[2]!)
    (h3 : i3 = initial.val[3]!) :
    (core.num.U32.from_le_bytes (Std.Array.make 4#usize [i0, i1, i2, i3])).val =
      int (rev (blk initial)) % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  show (core.num.U32.from_le_bytes _).bv.toNat.testBit j = _
  unfold core.num.U32.from_le_bytes
  rw [BitVec.toNat_cast, ← BitVec.getElem!_eq_testBit_toNat, BitVec.fromLEBytes_getElem!]
  by_cases hj : j < 32
  · have hd := int_rev_digit (blk initial) (j / 8) (by omega)
    rw [testBit_eq_digit (int _) j, hd, blk_getElem _ _ (by omega)]
    simp only [hj, decide_true, Bool.true_and]
    have hl : initial.val.length = 16 := by simp
    have e : ∀ m < 4, [i0, i1, i2, i3][m]! = initial.val[m]! := by
      intro m hm
      interval_cases m <;> simp [h0, h1, h2, h3]
    rw [show (Std.Array.make 4#usize [i0, i1, i2, i3]).val = [i0, i1, i2, i3] from rfl,
      List.getElem!_map_eq _ _ _ (by simp; omega), e _ (by omega),
      getElem!_pos initial.val (j / 8) (by omega)]
    rfl
  · simp only [hj, decide_false, Bool.false_and]
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp

/-- Writing `to_le_bytes(x)` over a block's first four octets, for `x = first + m mod 2^32`,
gives counter block `m`. -/
theorem le_splice (a : Std.Array Std.U8 16#usize) (x : Std.U32) (m : Nat)
    (hx : x.val = (int (rev (blk a)) % 2 ^ 32 + m) % 2 ^ 32) (a1 : Std.Array Std.U8 4#usize)
    (ha1 : a1.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))
    (back : Slice Std.U8 → Std.Array Std.U8 16#usize)
    (hback : ∀ s', (back s').val = a.val.setSlice! 0 s'.val) :
    blk (back (Std.Array.to_slice a1)) = sivBlock (blk a) m := by
  have hl : a.val.length = 16 := by simp
  have hal : a1.val.length = 4 := by simp
  have hr : ∀ k < 16, (back (Std.Array.to_slice a1)).val[k]! =
      if k < 4 then a1.val[k]! else a.val[k]! := by
    intro k hk
    rw [hback]
    split
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
        by omega⟩]
      simp [Std.Array.to_slice]
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by simp [Std.Array.to_slice]; omega)
  apply Vector.ext
  intro k hk
  rw [blk_getElem _ k hk]
  apply UInt8.toNat_inj.mp
  rw [sivBlock_getElem _ _ _ hk, ← getElem!_pos, hr k hk]
  split
  · rw [show (toU8 a1.val[k]!).toNat = (x.bv.toLEBytes[k]!).toNat by
      rw [ha1, List.getElem!_map_eq _ _ _ (by simp; omega)]; rfl,
      toLE_getElem 32 x.bv k]
    show x.val / _ % _ = _
    rw [hx]
  · rw [blk_getElem _ k hk, getElem!_pos]

/-! ## `siv_ctr_with` on the bitsliced lanes -/

/-- Four blocks, one per lane. -/
abbrev Lanes4 := Std.Array (Std.Array Std.U8 16#usize) 4#usize

theorem bs_val : block.SIV_BATCH.val = 4 := by unfold block.SIV_BATCH; rfl
theorem step_val : block.SIV_STEP.val = 4 := by unfold block.SIV_STEP; rfl
theorem blen_val : block.BLOCK_LEN.val = 16 := by unfold block.BLOCK_LEN; rfl

theorem wrapping_add_val (a b : Std.U32) : (core.num.U32.wrapping_add a b).val = (a.val + b.val) % 2 ^ 32 := by
  simp [core.num.U32.wrapping_add, U32.size_def, U32.numBits]

/-- The four counter blocks of a turn: blocks `4q` to `4q + 3`. -/
theorem fill_spec (initial : Std.Array Std.U8 16#usize) (first n : Std.U32) (q : Nat)
    (hf : first.val = int (rev (blk initial)) % 2 ^ 32) (hn : n.val = 4 * q % 2 ^ 32) :
    block.siv_ctr_with_loop0_loop0 first n (Std.Array.repeat 4#usize initial) 0#usize 0#u32 ⦃ r =>
      ∀ k < 4, blk (r.val[k]!) = sivBlock (blk initial) (4 * q + k) ⦄ := by
  unfold block.siv_ctr_with_loop0_loop0
  apply loop.spec_decr_nat
    (fun (x : Std.Array (Std.Array Std.U8 16#usize) 4#usize × Std.Usize × Std.U32) => 4 - x.2.1.val)
    (fun x => x.2.1.val ≤ 4 ∧ x.2.2.val = x.2.1.val ∧
      (∀ k < x.2.1.val, blk (x.1.val[k]!) = sivBlock (blk initial) (4 * q + k)) ∧
      ∀ k < 4, x.2.1.val ≤ k → x.1.val[k]! = initial)
  · rintro ⟨t, k, st⟩ ⟨hk, hst, ht, hrest⟩
    simp only at hk hst ht hrest ⊢
    unfold block.siv_ctr_with_loop0_loop0.body
    split
    · rename_i hlt
      have hk4 : k.val < 4 := by rw [← bs_val]; scalar_tac
      step as ⟨i, hi⟩
      step as ⟨cnt, hcnt⟩
      step as ⟨a, back, ha, hback⟩
      have hai : a = initial := by rw [ha, ← getElem!_pos]; exact hrest k.val hk4 le_rfl
      subst hai
      step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice a { «end» := 4#usize } (by simp)
        as ⟨s, back1, hs, hsl, hback1⟩
      step as ⟨a1, ha1⟩
      simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s
        (Std.Array.to_slice a1) (by rw [hsl]; simp [Std.Array.to_slice, Slice.length]) as ⟨s2, hs2⟩
      subst hs2
      step as ⟨k1, hk1⟩
      step as ⟨st1, hst1⟩
      have hcv : cnt.val = (int (rev (blk a)) % 2 ^ 32 + (4 * q + k.val)) % 2 ^ 32 := by
        rw [hcnt, wrapping_add_val, hi, wrapping_add_val, hf, hn, hst]
        omega
      have ha3 := le_splice a cnt _ hcv a1 ha1 back1 hback1
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [hback, set_getElem! _ _ _ _ (by simpa using hk4)]
        split
        · rename_i hjk; rw [hjk, ha3]
        · exact ht j (by omega)
      · intro j hj hj'
        rw [hback, set_getElem!_ne _ _ _ _ (by omega)]
        exact hrest j hj (by omega)
    · simp only [WP.spec_ok]
      have : ¬ k.val < 4 := by have := bs_val; scalar_tac
      intro j hj
      exact ht j (by omega)
  · refine ⟨by simp, by simp, by simp, fun k hk _ => ?_⟩
    rw [Std.Array.repeat_val, getElem!_pos _ _ (by simp; omega)]
    simp
    interval_cases k <;> rfl

/-- The octet loop XORs block `k`'s keystream into the buffer up to `end`. -/
theorem octets_spec (ciph : Block → Block) (c : Nat) (b0 b : Slice Std.U8)
    (blocks : Lanes4) (q : Nat)
    (hb : ∀ m < 4, blk (blocks.val[m]!) = ciph (ofInt (incN c (4 * q + m))))
    (offset k e : Std.Usize) (hk : k.val < 4) (ho : offset.val = 64 * q + 16 * k.val)
    (he : e.val = min b0.length (offset.val + 16)) (hoe : offset.val < e.val)
    (hd : CtrDone ciph c b0 b offset.val) :
    block.siv_ctr_with_loop0_loop1_loop0 b offset blocks k e 0#usize ⦃ r =>
      CtrDone ciph c b0 r e.val ⦄ := by
  unfold block.siv_ctr_with_loop0_loop1_loop0
  have hmax : b0.length ≤ Usize.max := b0.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize) => e.val - offset.val - x.2.val)
    (fun x => offset.val + x.2.val ≤ e.val ∧ CtrDone ciph c b0 x.1 (offset.val + x.2.val))
  · rintro ⟨t, i⟩ ⟨hi, ht⟩
    simp only at hi ht ⊢
    unfold block.siv_ctr_with_loop0_loop1_loop0.body
    have htl : t.length = b0.length := ht.1
    have htlv : t.val.length = b0.val.length := by simpa [Slice.length] using htl
    step as ⟨i1, hi1⟩
    split
    · rename_i hc
      have hc' : i1.val < e.val := by scalar_tac
      have hi16 : i.val < 16 := by omega
      step as ⟨a, ha⟩
      step as ⟨p, hp⟩
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      step as ⟨t1, ht1⟩
      step as ⟨i2, hi2⟩
      have hb0 : b0.length = b0.val.length := rfl
      have hlv : i1.val < t.val.length := by omega
      refine ⟨by omega, ⟨by rw [ht1]; simpa using htl, ?_, ?_⟩, by omega⟩
      · intro j hj
        rw [ht1, Slice.set_val_eq]
        by_cases hj1 : j = i1.val
        · subst hj1
          rw [List.set_getElem!_eq _ _ _ _ ⟨hlv, rfl⟩]
          have h2 := ht.2.2 i1.val (by omega)
          rw [hx, ← getElem!_pos, h2]
          unfold ksByte
          have hv : ∀ v : Block, v[i1.val % 16]'(by omega) = v[i.val]'hi16 :=
            fun v => by congr 1; omega
          rw [hv, show i1.val / 16 = 4 * q + k.val by omega, ← hb k.val hk, blk_getElem _ _ hi16,
            hp, ha, getElem!_pos blocks.val k.val (by simp; try omega)]
          try rfl
        · rw [List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
          exact ht.2.1 j (by omega)
      · intro j hj
        rw [ht1, Slice.set_val_eq, List.set_getElem!_ne _ _ _ _ (by simp only [Nat.not_eq]; omega)]
        exact ht.2.2 j (by omega)
    · rename_i hc
      simp only [WP.spec_ok]
      rw [show e.val = offset.val + i.val by scalar_tac]
      exact ht
  · exact ⟨by simpa using hoe.le, by simpa using hd⟩

/-- The block loop XORs the four blocks' keystream into the buffer, up to its end. -/
theorem blocks_spec (ciph : Block → Block) (c : Nat) (b0 : Slice Std.U8) (len : Std.Usize)
    (hlen : len.val = b0.length) (hroom : b0.length + 16 ≤ Usize.max)
    (blocks : Lanes4) (q : Nat)
    (hb : ∀ m < 4, blk (blocks.val[m]!) = ciph (ofInt (incN c (4 * q + m))))
    (b : Slice Std.U8) (offset : Std.Usize) (ho : offset.val = min (64 * q) len.val)
    (hd : CtrDone ciph c b0 b offset.val) :
    block.siv_ctr_with_loop0_loop1 b len offset blocks 0#usize ⦃ r =>
      r.2.val = min (64 * q + 64) len.val ∧ CtrDone ciph c b0 r.1 r.2.val ⦄ := by
  unfold block.siv_ctr_with_loop0_loop1
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.Usize) => 4 - x.2.2.val)
    (fun x => x.2.2.val ≤ 4 ∧ x.2.1.val = min (64 * q + 16 * x.2.2.val) len.val ∧
      CtrDone ciph c b0 x.1 x.2.1.val)
  · rintro ⟨t, o, k⟩ ⟨hk, ho', ht⟩
    simp only at hk ho' ht ⊢
    unfold block.siv_ctr_with_loop0_loop1.body
    split
    · rename_i hk4
      have hk4' : k.val < 4 := by rw [← bs_val]; scalar_tac
      split
      · rename_i hol
        have hol' : o.val < len.val := by scalar_tac
        have hb16 := blen_val
        step as ⟨i, hi⟩
        try simp only [lift, bind_ok]
        have hev : (core.cmp.impls.OrdUsize.min len i).val = min b0.length (o.val + 16) := by
          simp only [core.cmp.impls.OrdUsize.min]
          split <;> scalar_tac
        step with octets_spec ciph c b0 t blocks q hb o k _ hk4' (by omega) hev
          (by rw [hev]; try omega) ht as ⟨t1, ht1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, by rw [hev, hk1]; try omega, ht1, by omega⟩
      · simp only [WP.spec_ok]
        have : o.val = len.val := by scalar_tac
        exact ⟨by omega, ht⟩
    · simp only [WP.spec_ok]
      have : k.val = 4 := by
        have : ¬ k.val < block.SIV_BATCH.val := by scalar_tac
        rw [bs_val] at this; omega
      rw [this] at ho'
      exact ⟨ho', ht⟩
  · exact ⟨by simp, by simpa using ho, hd⟩

/-- RFC 8452 section 4's `AES_CTR` through four bitsliced lanes: `siv_ctr_with(initial, buffer,
Sliced(keys))` XORs octet `j` of the buffer with octet `j mod 16` of `CIPHER()` of counter block
`j / 16`. -/
theorem siv_ctr_with_spec (W : _root_.Array Aes.Word)
    (sliced : Std.Array (Std.Array Std.U64 8#usize) 15#usize) (hk : KeysHold sliced W 14)
    (initial : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    block.siv_ctr_with initial buffer (block.Lanes.Sliced sliced) ⦃ r =>
      CtrDone (fun B => Aes.cipher (rev B) 14 W) (int (rev (blk initial))) buffer r
        buffer.length ⦄ := by
  unfold block.siv_ctr_with
  simp only
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  simp only [lift, bind_ok]
  have hf := from_le4_val initial i0 i1 i2 i3 (by rw [h0, getElem!_pos]) (by rw [h1, getElem!_pos])
    (by rw [h2, getElem!_pos]) (by rw [h3, getElem!_pos])
  generalize core.num.U32.from_le_bytes (Std.Array.make 4#usize [i0, i1, i2, i3]) = first at hf
  have hl : (Slice.len buffer).val = buffer.length := by simp
  generalize Slice.len buffer = len at hl
  unfold block.siv_ctr_with_loop0
  have hmax : buffer.length ≤ Usize.max := buffer.property
  apply loop.spec_decr_nat
    (fun (x : Slice Std.U8 × Std.Usize × Std.U32) => len.val - x.2.1.val)
    (fun x => ∃ q : Nat, x.2.2.val = 4 * q % 2 ^ 32 ∧ x.2.1.val = min (64 * q) len.val ∧
      CtrDone (fun B => Aes.cipher (rev B) 14 W) (int (rev (blk initial))) buffer x.1 x.2.1.val)
  · rintro ⟨t, o, n⟩ ⟨q, hn, ho, ht⟩
    simp only at hn ho ht ⊢
    unfold block.siv_ctr_with_loop0.body
    split
    · rename_i hol
      have hol' : o.val < len.val := by scalar_tac
      step with fill_spec initial first n q hf hn as ⟨bl, hbl⟩
      unfold block.Lanes.encrypt4
      simp only
      step with encrypt4_sliced_spec sliced W hk bl as ⟨bl2, hbl2⟩
      have hbb : ∀ m < 4, blk (bl2.val[m]!) =
          (fun B => Aes.cipher (rev B) 14 W) (ofInt (incN (int (rev (blk initial))) (4 * q + m))) := by
        intro m hm
        have := hbl2 m hm
        simp only [Bitsliced.blocksOf] at this
        show sv _ = _
        rw [this]
        show Aes.cipher (blk _) 14 W = _
        rw [hbl m hm, sivBlock]
      step with blocks_spec _ _ buffer len hl hroom bl2 q hbb t o ho ht as ⟨t1, o1, ho1, ht1⟩
      step*
      have hn1 : n1.val = (n.val + 4) % 2 ^ 32 := by
        rw [n1_post, wrapping_add_val, step_val]
      refine ⟨⟨q + 1, by rw [hn1, hn]; omega, by rw [ho1]; ring_nf, ht1⟩, by omega⟩
    · simp only [WP.spec_ok]
      have : o.val = len.val := by
        have : ¬ o.val < len.val := by scalar_tac
        omega
      rw [← hl, ← this]; exact ht
  · exact ⟨0, by simp, by simp, by simp [CtrDone]⟩

end AesGcm.SivCtr
