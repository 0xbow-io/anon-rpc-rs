import AesGcmSiv.Proofs.Android.Record

/-!
# The tag and the counter mode on Android aarch64

`Record::tag` (`src/lib.rs`) is RFC 8452 section 4's tag: POLYVAL over the padded additional data,
the padded text and the length block, the nonce XORed over the first 12 octets, the top bit
cleared, then AES-256 under the message-encryption key (`tag_spec`). `Record::ctr` is section 4's
`AES_CTR` from the tag with its top bit set (`ctr_spec`).

The host's proof (`AesGcmSiv/Proofs/Tag.lean`) for the Android aarch64 extraction, which calls
aes-gcm's Android aarch64 `Aes256Enc` (`SivAndroid`) and the host's `Uhf`. It rests on `cpuHasAes`,
`cpuHasPmull` and the Arm models, on the backends that use them.
-/

open Aeneas Aeneas.Std Result
open aes_gcm_siv.android

namespace AesGcmSiv.Android

open Aead.Spec AesGcm.GhashHash AesGcm.SivAndroid

/-! ## Octet lemmas -/

theorem set_getElem! {α : Type _} [Inhabited α] (l : List α) (i j : Nat) (v : α)
    (hi : i < l.length) : (l.set i v)[j]! = if i = j then v else l[j]! := by
  by_cases h : i = j
  · subst h; simp [hi]
  · simp [h, List.getElem!_eq_getElem?_getD, List.getElem?_set]

/-- Octet `i` of `to_le_bytes(x)` is `x / 256^i mod 256`. -/
theorem le_byte (x : Std.U64) (i : Nat) (hi : i < 8) :
    toU8 ((x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[i]!) = UInt8.ofNat (x.val / 256 ^ i) := by
  have hl : x.bv.toLEBytes.length = 8 := by simp [BitVec.toLEBytes_length]
  rw [getElem!_pos _ i (by simp [hl]; omega), List.getElem_map]
  apply UInt8.toBitVec_inj.mp
  show x.bv.toLEBytes[i] = BitVec.ofNat 8 (x.val / 256 ^ i)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← getElem!_pos x.bv.toLEBytes i (by omega), ← BitVec.testBit_toNat, ← Byte.testBit,
    BitVec.toLEBytes_getElem!_testBit _ _ _ hj, BitVec.getElem!_eq_testBit_toNat,
    BitVec.getLsbD_ofNat, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [pow_mul]; rfl,
    Nat.testBit_div_two_pow]
  simp only [hj, decide_true, Bool.true_and]
  rw [Nat.add_comm]
  rfl

theorem toU8_xor (x y : Std.U8) : toU8 (x ^^^ y) = toU8 x ^^^ toU8 y := rfl
theorem toU8_and (x y : Std.U8) : toU8 (x &&& y) = toU8 x &&& toU8 y := rfl
theorem toU8_or (x y : Std.U8) : toU8 (x ||| y) = toU8 x ||| toU8 y := rfl

theorem sv_eq_blk (a : Std.Array Std.U8 16#usize) : AesGcm.Bitsliced.sv a = blk a := rfl

theorem blk_ext (a : Std.Array Std.U8 16#usize) (B : GcmSiv.Block)
    (h : ∀ j (hj : j < 16), toU8 (a.val[j]!) = B[j]) : blk a = B := by
  apply Vector.ext
  intro j hj
  rw [blk_getElem _ j hj, ← getElem!_pos a.val j (by simp; omega), h j hj]

/-! ## Constants -/

theorem block_len_spec : aes_gcm_siv.android.aes_gcm.block.BLOCK_LEN ⦃ b => b.val = 16 ⦄ := by
  rw [block_len_eq]; simp

theorem tag_bytes_eq : aes_gcm_siv.android.aead_ciphers.TAG_BYTES = ok 16#usize := by
  unfold aes_gcm_siv.android.aead_ciphers.TAG_BYTES _root_.aead_ciphers.TAG_BYTES; rfl

/-! ## The nonce loop -/

theorem tag_loop_spec (nonce : Std.Array Std.U8 12#usize) (s : Std.Array Std.U8 16#usize) :
    Record.tag_loop nonce s 0#usize ⦃ r =>
      ∀ j < 16, r.val[j]! = if j < 12 then s.val[j]! ^^^ nonce.val[j]! else s.val[j]! ⦄ := by
  unfold Record.tag_loop
  apply loop.spec_decr_nat (fun (x : Std.Array Std.U8 16#usize × Std.Usize) => 12 - x.2.val)
    (fun x => x.2.val ≤ 12 ∧
      ∀ j < 16, x.1.val[j]! = if j < x.2.val then s.val[j]! ^^^ nonce.val[j]! else s.val[j]!)
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    simp only at hi ha ⊢
    unfold Record.tag_loop.body
    have hn := nonce_bytes_val
    split
    · rename_i hlt
      have hi12 : i.val < 12 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz, _⟩
      have hz' : z = y ^^^ x := UScalar.eq_of_val_eq hz
      step as ⟨a2, ha2⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      rw [ha2, Std.Array.set_val_eq, set_getElem! _ _ _ _ (by simp; omega)]
      by_cases hij : i.val = j
      · subst hij
        have hai := ha i.val hj
        rw [if_neg (by omega)] at hai
        rw [if_pos rfl, if_pos (by omega), hz', hx, hy, ← getElem!_pos a.val i.val (by simp; omega),
          ← getElem!_pos nonce.val i.val (by simp; omega), hai]
      · rw [if_neg hij, ha j hj]
        by_cases hj' : j < i.val
        · rw [if_pos hj', if_pos (by omega)]
        · rw [if_neg hj', if_neg (by omega)]
    · simp only [WP.spec_ok]
      have : ¬ i.val < 12 := by scalar_tac
      intro j hj
      rw [ha j hj, show i.val = 12 by omega]
  · exact ⟨by simp, fun j hj => by simp⟩

/-! ## The length block -/

theorem cast_u64 (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  cases System.Platform.numBits_eq <;> simp_all <;> omega

/-- The length block's octets, from the two little-endian halves. -/
theorem lengths_blk (A P : ByteArray) (a b : Std.U64) (ha : a.val = 8 * A.size)
    (hb : b.val = 8 * P.size) (l : Std.Array Std.U8 16#usize)
    (h1 : ∀ j < 8, l.val[j]! = (a.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[j]!)
    (h2 : ∀ j < 8, l.val[8 + j]! = (b.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8))[j]!) :
    blk l = GcmSiv.lengthBlock A P := by
  apply blk_ext
  intro j hj
  simp only [GcmSiv.lengthBlock, Vector.getElem_ofFn]
  split
  · rename_i hj8
    rw [h1 j hj8, le_byte a j hj8, ha]
  · rename_i hj8
    have := h2 (j - 8) (by omega)
    rw [show 8 + (j - 8) = j by omega] at this
    rw [this, le_byte b (j - 8) (by omega), hb]

/-! ## `tag` -/

/-- RFC 8452 section 4's tag, for text and additional data within `P_MAX` and `A_MAX`. -/
theorem tag_spec (r : Record) (H : GcmSiv.Block) (E : GcmSiv.Key) (hr : RecordKeyed r H E)
    (nonce : Std.Array Std.U8 12#usize) (aad text : Slice Std.U8)
    (ha : aad.length ≤ GcmSiv.A_MAX) (ht : text.length ≤ GcmSiv.P_MAX) :
    Record.tag r nonce aad text ⦃ t =>
      blk t = GcmSiv.tag H E (nonceOf nonce) (bytesOf aad.val) (bytesOf text.val) ⦄ := by
  unfold GcmSiv.A_MAX at ha
  unfold GcmSiv.P_MAX at ht
  unfold Record.tag
  step with half_spec as ⟨h8, hh8⟩
  step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
    { «end» := h8 } (by scalar_tac) as ⟨s, back, hs, hsl, hback⟩
  simp only [Slice.len]
  step as ⟨c1, hc1⟩
  have hc1' : c1.val = aad.val.length := by rw [hc1, cast_u64]; rfl
  step as ⟨m1, hm1⟩
  step as ⟨b1, hb1⟩
  rw [show lift (Std.Array.to_slice b1) = ok (Std.Array.to_slice b1) from rfl, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s (Std.Array.to_slice b1)
    (by simp [Slice.length, Std.Array.to_slice] at hsl ⊢; omega) as ⟨s2, hs2⟩
  subst s2
  step with Std.Array.index_mut_SliceIndexRangeFromUsizeSlice (back (Std.Array.to_slice b1))
    { start := h8 } (by scalar_tac) as ⟨s3, back3, hs3, hsl3, hback3⟩
  step as ⟨c2, hc2⟩
  have hc2' : c2.val = text.val.length := by rw [hc2, cast_u64]; rfl
  step as ⟨m2, hm2⟩
  step as ⟨b2, hb2⟩
  rw [show lift (Std.Array.to_slice b2) = ok (Std.Array.to_slice b2) from rfl, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 (Std.Array.to_slice b2)
    (by simp [Slice.length, Std.Array.to_slice] at hsl3 ⊢; omega) as ⟨s5, hs5⟩
  subst s5
  have hlen : blk (back3 (Std.Array.to_slice b2)) =
      GcmSiv.lengthBlock (bytesOf aad.val) (bytesOf text.val) := by
    have hb1l : b1.val.length = 8 := by simp
    have hb2l : b2.val.length = 8 := by simp
    apply lengths_blk _ _ m1 m2
      (by rw [hm1, hc1', AesGcm.GcmSeal.bytesOf_size])
      (by rw [hm2, hc2', AesGcm.GcmSeal.bytesOf_size])
    · intro j hj
      rw [hback3, List.getElem!_setSlice!_prefix _ _ _ _ (by omega), hback,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by simp; omega⟩, Nat.sub_zero, ← hb1]
      simp [Std.Array.to_slice]
    · intro j hj
      rw [hback3, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp [Std.Array.to_slice]; omega,
          by simp [hback]; omega⟩, show 8 + j - h8.val = j by omega, ← hb2]
      simp [Std.Array.to_slice]
  step with AesGcm.SivHash.hash_segments_spec r.auth H hr.1 aad text _ as ⟨s6, hs6⟩
  step with tag_loop_spec nonce s6 as ⟨s7, hs7⟩
  step with block_len_spec as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10, _⟩
  have hi10' : i10 = i9 &&& 127#u8 := UScalar.eq_of_val_eq hi10
  step as ⟨s8, hs8⟩
  step with AesGcm.SivAndroid.encrypt_spec r.enc (sched E) hr.2 s8 as ⟨t, ht⟩
  rw [sv_eq_blk, sv_eq_blk] at ht
  rw [ht, GcmSiv.tag, aes_eq]
  congr 1
  rw [← hlen, ← hs6]
  apply blk_ext
  intro j hj
  rw [hs8, Std.Array.set_val_eq, set_getElem! _ _ _ _ (by simp; omega)]
  simp only [Vector.getElem_ofFn, Fin.getElem_fin]
  by_cases h15 : i8.val = j
  · have hj15 : j = 15 := by omega
    rw [if_pos h15, hi10', hi9, toU8_and, ← getElem!_pos s7.val i8.val (by simp; omega), h15,
      hs7 j hj, if_neg (by omega), dif_neg (by omega), if_pos hj15, blk_getElem _ j hj,
      ← getElem!_pos s6.val j (by simp; omega)]
    rfl
  · rw [if_neg h15, hs7 j hj]
    by_cases h12 : j < 12
    · rw [if_pos h12, dif_pos h12, toU8_xor, blk_getElem _ j hj,
        ← getElem!_pos s6.val j (by simp; omega)]
      simp only [nonceOf, Vector.getElem_mk, List.getElem_toArray, List.getElem_map]
      rw [getElem!_pos nonce.val j (by simp; omega)]
    · rw [if_neg h12, dif_neg h12, if_neg (by omega), blk_getElem _ j hj,
        ← getElem!_pos s6.val j (by simp; omega)]

/-! ## `ctr` -/

theorem counterStart_blk (tag : Std.Array Std.U8 16#usize) (i : Std.Usize) (hi : i.val = 15)
    (x : Std.U8) (hx : x = tag.val[i.val]'(by simp; omega) ||| 128#u8) :
    blk (tag.set i x) = GcmSiv.counterStart (blk tag) := by
  apply blk_ext
  intro j hj
  rw [Std.Array.set_val_eq, set_getElem! _ _ _ _ (by simp; omega)]
  simp only [GcmSiv.counterStart, Vector.getElem_ofFn, Fin.getElem_fin, blk_getElem _ j hj]
  by_cases h : i.val = j
  · rw [if_pos h, if_pos (by omega), hx, toU8_or]
    subst h
    rfl
  · rw [if_neg h, if_neg (by omega), getElem!_pos tag.val j (by simp; omega)]
    try simp only [blk_getElem _ j hj]

/-- RFC 8452 section 4's `AES_CTR` from the tag with its top bit set. -/
theorem ctr_spec (r : Record) (H : GcmSiv.Block) (E : GcmSiv.Key) (hr : RecordKeyed r H E)
    (tag : Std.Array Std.U8 16#usize) (buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    Record.ctr r tag buffer ⦃ out =>
      bytesOf out.val = GcmSiv.ctr (GcmSiv.aes E) (GcmSiv.counterStart (blk tag))
        (bytesOf buffer.val) ⦄ := by
  unfold Record.ctr
  step with block_len_spec as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3, _⟩
  have hi3' : i3 = i2 ||| 128#u8 := UScalar.eq_of_val_eq hi3
  step as ⟨t1, ht1⟩
  step with AesGcm.SivAndroid.siv_ctr_spec r.enc (sched E) hr.2 t1 buffer hroom as ⟨b, hb⟩
  step*
  rw [hb, ht1, counterStart_blk tag i1 (by omega) i3 (by rw [hi3', hi2])]
  rfl

end AesGcmSiv.Android
