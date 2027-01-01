import AesGcmSiv.Proofs.Android.Tag
import AesGcm.Proofs.GcmForms

/-!
# Sealing and opening on Android aarch64

`seal_in_place_detached` returns RFC 8452 section 4's ciphertext in place and its tag, or the
length error of section 6's limits with the buffer untouched (`seal_spec`). `open_in_place_detached`
returns section 5's plaintext in place, the length error with the buffer untouched, or
`Unauthentic` with the buffer zeroed (`open_spec`). Section 5 inverts section 4
(`decrypt_encrypt`), so opening what sealing returned gives back the plaintext (`open_seal`).

The one hypothesis beyond the specification's is `buffer.length + 16 ≤ Usize.max`, which
`siv_ctr` needs because the model's `usize` can hold any length up to `2^64 - 1` while a Rust slice
holds at most `isize::MAX` octets.

The host's proof (`AesGcmSiv/Proofs/Seal.lean`) for the Android aarch64 extraction, which calls
aes-gcm's Android aarch64 `Aes256Enc` (`SivAndroid`) and the host's `Uhf`. It rests on `cpuHasAes`,
`cpuHasPmull` and the Arm models, on the backends that use them.
-/

open Aeneas Aeneas.Std Result
open aes_gcm_siv.android

namespace AesGcmSiv.Android

open Aead.Spec AesGcm.GhashHash AesGcm.SivAndroid

/-! ## The specification -/

theorem get!_eq (X : ByteArray) (j : Nat) (hj : j < X.size) :
    X.get! j = X.data.toList[j]'(by rw [Array.length_toList]; exact hj) := by
  obtain ⟨d⟩ := X
  show d[j]! = _
  rw [getElem!_pos d j hj, Array.getElem_toList]

/-- `AES_CTR` is its own inverse. -/
theorem ctr_ctr (ciph : GcmSiv.Block → GcmSiv.Block) (T : GcmSiv.Block) (X : ByteArray) :
    GcmSiv.ctr ciph T (GcmSiv.ctr ciph T X) = X := by
  have hs := AesGcm.SivCtr.ctr_size ciph T X
  apply ByteArray.ext
  apply Array.toList_inj.mp
  apply List.ext_getElem
  · rw [AesGcm.SivCtr.ctr_data, List.length_map, List.length_range, hs, Array.length_toList]
    rfl
  intro j h1 h2
  have hj : j < X.size := by rw [Array.length_toList] at h2; exact h2
  rw [List.getElem_of_eq (AesGcm.SivCtr.ctr_data ciph T _) h1]
  simp only [List.getElem_map, List.getElem_range]
  rw [get!_eq _ j (by rw [hs]; exact hj), List.getElem_of_eq (AesGcm.SivCtr.ctr_data ciph T X)
    (by rw [Array.length_toList]; show j < (GcmSiv.ctr ciph T X).size; rw [hs]; exact hj)]
  simp only [List.getElem_map, List.getElem_range]
  rw [get!_eq _ j hj]
  apply UInt8.toBitVec_inj.mp
  simp [BitVec.xor_assoc]

/-- Section 5 inverts section 4. -/
theorem decrypt_encrypt (K : GcmSiv.Key) (N : GcmSiv.Nonce) (P A C : ByteArray) (T : GcmSiv.Block)
    (h : GcmSiv.encrypt K N P A = some (C, T)) : GcmSiv.decrypt K N C A T = some P := by
  unfold GcmSiv.encrypt at h
  split at h
  · cases h
  · rename_i hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hC, hT⟩ := h
    unfold GcmSiv.decrypt
    rw [if_neg (by rw [← hC, AesGcm.SivCtr.ctr_size]; exact hl)]
    simp only
    rw [← hC, ← hT, ctr_ctr, if_pos rfl]

/-! ## Lengths -/

/-- The error for a text and additional data beyond the limits: `check_lengths` refuses the text
first. -/
def lengthError (text : Nat) : aead_ciphers.error.Error :=
  if text ≤ GcmSiv.P_MAX then .AadTooLong else .TooLong

/-- Section 6's limits. -/
def LengthsOk (text aad : Nat) : Prop := text ≤ GcmSiv.P_MAX ∧ aad ≤ GcmSiv.A_MAX

instance (text aad : Nat) : Decidable (LengthsOk text aad) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- What `check_lengths` returns. -/
def lengthsResult (text aad : Nat) : core.result.Result Unit aead_ciphers.error.Error :=
  if LengthsOk text aad then .Ok () else .Err (lengthError text)

theorem max_spec (m : Result Std.U64) (hm : m = 1#u64 <<< 36#i32) : m ⦃ p => p.val = 2 ^ 36 ⦄ := by
  subst hm
  step*

theorem p_max_spec : P_MAX ⦃ p => p.val = GcmSiv.P_MAX ⦄ := by
  unfold P_MAX; exact max_spec _ rfl

theorem a_max_spec : A_MAX ⦃ p => p.val = GcmSiv.A_MAX ⦄ := by
  unfold A_MAX; exact max_spec _ rfl

theorem check_lengths_spec (text aad : Std.Usize) :
    check_lengths text aad ⦃ r => r = lengthsResult text.val aad.val ⦄ := by
  unfold check_lengths
  step as ⟨c, hc⟩
  step with p_max_spec as ⟨p, hp⟩
  have hc' : c.val = text.val := by rw [hc, cast_u64]
  unfold lengthsResult LengthsOk lengthError
  split
  · rename_i hgt
    have : ¬ text.val ≤ GcmSiv.P_MAX := by scalar_tac
    simp only [WP.spec_ok, this, false_and, ↓reduceIte]
  · rename_i hle
    have ht : text.val ≤ GcmSiv.P_MAX := by scalar_tac
    step as ⟨d, hd⟩
    step with a_max_spec as ⟨q, hq⟩
    have hd' : d.val = aad.val := by rw [hd, cast_u64]
    split
    · have : ¬ aad.val ≤ GcmSiv.A_MAX := by scalar_tac
      simp only [WP.spec_ok, ht, this, and_false, ↓reduceIte]
    · have : aad.val ≤ GcmSiv.A_MAX := by scalar_tac
      simp only [WP.spec_ok, ht, this, and_self, ↓reduceIte]

/-! ## `seal_in_place_detached` -/

/-- What sealing `buf` in place returns where section 4 returns `E`: the ciphertext in place and
the tag, or the length error with the buffer untouched. -/
def Sealed (E : Option (ByteArray × GcmSiv.Block)) (buf : Slice Std.U8)
    (r : core.result.Result (Std.Array Std.U8 16#usize) aead_ciphers.error.Error × Slice Std.U8) :
    Prop :=
  match E with
  | some (ct, tag) => ∃ t, r.1 = .Ok t ∧ bytesOf r.2.val = ct ∧ blk t = tag
  | none => r.1 = .Err (lengthError buf.length) ∧ r.2 = buf

theorem slice_size (s : Slice Std.U8) : (bytesOf s.val).size = s.length :=
  AesGcm.GcmSeal.bytesOf_size _

/-- RFC 8452 section 4: `seal_in_place_detached` returns `encrypt`'s ciphertext and tag. -/
theorem seal_spec (s : Aes256GcmSiv) (K : GcmSiv.Key) (hs : SivKeyed s K)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    s.seal_in_place_detached nonce aad buffer ⦃ r =>
      Sealed (GcmSiv.encrypt K (nonceOf nonce) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  unfold Aes256GcmSiv.seal_in_place_detached
  apply WP.spec_bind (check_lengths_spec _ _)
  rintro c rfl
  simp only [Slice.len_val]
  by_cases hl : LengthsOk buffer.length aad.length
  · simp only [lengthsResult, if_pos hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with record_spec s K hs nonce as ⟨rec, hrec⟩
    step with tag_spec rec _ _ hrec nonce aad buffer hl.2 hl.1 as ⟨t, ht⟩
    step with ctr_spec rec _ _ hrec t buffer hroom as ⟨b, hb⟩
    simp only [Sealed, GcmSiv.encrypt]
    rw [if_neg (by rw [slice_size, slice_size]; unfold LengthsOk at hl; omega)]
    exact ⟨t, rfl, by rw [hb, ht], ht⟩
  · simp only [lengthsResult, if_neg hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rw [bind_tc_ok]
    simp only [bind_ok, WP.spec_ok]
    simp only [Sealed, GcmSiv.encrypt]
    rw [if_pos (by rw [slice_size, slice_size]; unfold LengthsOk at hl; omega)]
    refine ⟨?_, ?_⟩ <;> first | rfl | trivial

/-! ## `open_in_place_detached` -/

/-- What opening `buf` in place returns where section 5 returns `D`: the plaintext in place, or
the length error with the buffer untouched, or `Unauthentic` with the buffer zeroed. -/
def Opened (D : Option ByteArray) (aad buf : Slice Std.U8)
    (r : core.result.Result Unit aead_ciphers.error.Error × Slice Std.U8) : Prop :=
  match D with
  | some pt => r.1 = .Ok () ∧ bytesOf r.2.val = pt
  | none =>
    if LengthsOk buf.length aad.length
    then r.1 = .Err .Unauthentic ∧ r.2.val = List.replicate buf.length 0#u8
    else r.1 = .Err (lengthError buf.length) ∧ r.2 = buf

theorem blk_inj (a b : Std.Array Std.U8 16#usize) (h : blk a = blk b) : a = b :=
  AesGcm.GcmForms.bytesOf_inj a b (by rw [AesGcm.GcmForms.bytesOf_blk, h]; rfl)

/-- RFC 8452 section 5: `open_in_place_detached` returns `decrypt`'s plaintext, or `Unauthentic`
with the buffer zeroed. -/
theorem open_spec (s : Aes256GcmSiv) (K : GcmSiv.Key) (hs : SivKeyed s K)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    s.open_in_place_detached nonce aad buffer tag ⦃ r =>
      Opened (GcmSiv.decrypt K (nonceOf nonce) (bytesOf buffer.val) (bytesOf aad.val) (blk tag))
        aad buffer r ⦄ := by
  unfold Aes256GcmSiv.open_in_place_detached
  apply WP.spec_bind (check_lengths_spec _ _)
  rintro c rfl
  simp only [Slice.len_val]
  by_cases hl : LengthsOk buffer.length aad.length
  · simp only [lengthsResult, if_pos hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with record_spec s K hs nonce as ⟨rec, hrec⟩
    step with ctr_spec rec _ _ hrec tag buffer hroom as ⟨b, hb⟩
    have hbl : b.length = buffer.length := by
      rw [← slice_size, ← slice_size, hb, AesGcm.SivCtr.ctr_size]
    step with tag_spec rec _ _ hrec nonce aad b hl.2 (by rw [hbl]; exact hl.1) as ⟨e, he⟩
    rw [tag_bytes_eq, bind_ok]
    step with AeadCiphers.Ct.tags_equal_spec e tag 16#usize (by simp) as ⟨ok', hok⟩
    step as ⟨_⟩
    have hok' : ok' = decide (e = tag) := by
      rw [hok, List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
      simp only [Std.Array.eq_iff]
    have hd : GcmSiv.decrypt K (nonceOf nonce) (bytesOf buffer.val) (bytesOf aad.val) (blk tag) =
        if e = tag then some (bytesOf b.val) else none := by
      unfold GcmSiv.decrypt
      rw [if_neg (by rw [slice_size, slice_size]; unfold LengthsOk at hl; omega)]
      simp only
      rw [← hb, ← he]
      by_cases h : e = tag
      · rw [if_pos (by rw [h]), if_pos h]
      · rw [if_neg (fun h' => h (blk_inj _ _ h')), if_neg h]
    rw [hd, hok']
    by_cases h : e = tag
    · simp only [h, decide_true, ↓reduceIte, WP.spec_ok, Opened, and_self]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      step with wipe_slice b as ⟨z, hz⟩
      simp only [Opened, if_pos hl]
      refine ⟨?_, by rw [hz, hbl]⟩
      first | rfl | trivial
  · simp only [lengthsResult, if_neg hl, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    rw [bind_tc_ok]
    simp only [bind_ok, WP.spec_ok]
    simp only [Opened, GcmSiv.decrypt]
    rw [if_pos (by rw [slice_size, slice_size]; unfold LengthsOk at hl; omega)]
    simp only [if_neg hl, and_self]

/-- A buffer and tag that section 5 rejects, within the limits, open to `Unauthentic` and a zeroed
buffer. -/
theorem open_unauthentic (s : Aes256GcmSiv) (K : GcmSiv.Key) (hs : SivKeyed s K)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize)
    (hroom : buffer.length + 16 ≤ Usize.max) (hl : LengthsOk buffer.length aad.length)
    (hwrong : GcmSiv.tag (GcmSiv.authKey K (nonceOf nonce)) (GcmSiv.encKey K (nonceOf nonce))
      (nonceOf nonce) (bytesOf aad.val)
      (GcmSiv.ctr (GcmSiv.aes (GcmSiv.encKey K (nonceOf nonce))) (GcmSiv.counterStart (blk tag))
        (bytesOf buffer.val)) ≠ blk tag) :
    s.open_in_place_detached nonce aad buffer tag ⦃ r =>
      r.1 = .Err .Unauthentic ∧ r.2.val = List.replicate buffer.length 0#u8 ⦄ := by
  have hd : GcmSiv.decrypt K (nonceOf nonce) (bytesOf buffer.val) (bytesOf aad.val) (blk tag) =
      none := by
    unfold GcmSiv.decrypt
    rw [if_neg (by rw [slice_size, slice_size]; unfold LengthsOk at hl; omega)]
    exact if_neg hwrong
  refine WP.spec_mono (open_spec s K hs nonce aad buffer tag hroom) ?_
  intro r hr
  rw [hd] at hr
  simp only [Opened, if_pos hl] at hr
  exact hr

/-- Lengths beyond section 6's limits fail with the length error and the buffer untouched:
`TooLong` for the text first, then `AadTooLong`. -/
theorem seal_too_long (s : Aes256GcmSiv) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (hl : ¬ LengthsOk buffer.length aad.length) :
    s.seal_in_place_detached nonce aad buffer ⦃ r =>
      r.1 = .Err (lengthError buffer.length) ∧ r.2 = buffer ⦄ := by
  unfold Aes256GcmSiv.seal_in_place_detached
  apply WP.spec_bind (check_lengths_spec _ _)
  rintro c rfl
  simp only [Slice.len_val, lengthsResult, if_neg hl, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  rw [bind_tc_ok]
  simp only [bind_ok, WP.spec_ok, and_self]

theorem open_too_long (s : Aes256GcmSiv) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize)
    (hl : ¬ LengthsOk buffer.length aad.length) :
    s.open_in_place_detached nonce aad buffer tag ⦃ r =>
      r.1 = .Err (lengthError buffer.length) ∧ r.2 = buffer ⦄ := by
  unfold Aes256GcmSiv.open_in_place_detached
  apply WP.spec_bind (check_lengths_spec _ _)
  rintro c rfl
  simp only [Slice.len_val, lengthsResult, if_neg hl, core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  rw [bind_tc_ok]
  simp only [bind_ok, WP.spec_ok, and_self]

/-! ## Opening what sealing returned -/

theorem bytesOf_inj' (a b : List Std.U8) (h : bytesOf a = bytesOf b) : a = b := by
  have hl : u8s a = u8s b := by
    have := congrArg (fun x : ByteArray => x.data.toList) h
    simpa [bytesOf] using this
  have hinj : Function.Injective toU8 := by
    intro x y hxy
    have : x.bv = y.bv := congrArg UInt8.toBitVec hxy
    cases x; cases y; simp_all
  exact (List.map_injective_iff.mpr hinj) hl

/-- Opening the ciphertext and tag that sealing returned gives back the plaintext. -/
theorem open_seal (s : Aes256GcmSiv) (K : GcmSiv.Key) (hs : SivKeyed s K)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (hroom : buffer.length + 16 ≤ Usize.max) :
    s.seal_in_place_detached nonce aad buffer ⦃ r => ∀ t, r.1 = .Ok t →
      s.open_in_place_detached nonce aad r.2 t ⦃ o => o.1 = .Ok () ∧ o.2.val = buffer.val ⦄ ⦄ := by
  refine WP.spec_mono (seal_spec s K hs nonce aad buffer hroom) ?_
  rintro ⟨r1, c⟩ hr t ht
  simp only at ht
  unfold Sealed at hr
  split at hr
  · rename_i ct tg he
    obtain ⟨t', h1, h2, h3⟩ := hr
    simp only at h1 h2
    rw [ht] at h1
    cases h1
    have hcl : c.length = buffer.length := by
      rw [← slice_size, ← slice_size, h2]
      unfold GcmSiv.encrypt at he
      split at he
      · cases he
      · simp only [Option.some.injEq, Prod.mk.injEq] at he
        rw [← he.1, AesGcm.SivCtr.ctr_size]
    have hd := decrypt_encrypt _ _ _ _ _ _ he
    rw [← h2, ← h3] at hd
    refine WP.spec_mono (open_spec s K hs nonce aad c t (by rw [hcl]; exact hroom)) ?_
    intro o ho
    rw [hd] at ho
    exact ⟨ho.1, bytesOf_inj' _ _ ho.2⟩
  · obtain ⟨h1, -⟩ := hr
    simp only at h1
    rw [ht] at h1
    cases h1

end AesGcmSiv.Android
