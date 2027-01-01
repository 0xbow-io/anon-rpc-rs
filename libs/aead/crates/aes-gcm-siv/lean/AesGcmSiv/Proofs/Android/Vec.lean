import AesGcmSiv.Proofs.Android.Seal
import AeadCiphers.Proofs.VecForms
import AeadCiphers.Proofs.SealedVec

/-!
# The vector forms on Android aarch64

`seal` (`src/lib.rs`) returns RFC 8452 section 4's ciphertext followed by its tag, or the length
error (`seal_vec_spec`). `open` takes the last 16 octets as the tag and returns section 5's
plaintext of the rest, or the error `open_in_place_detached` names; a shorter input is
`Unauthentic` (`open_vec_spec`).

The host's proof (`AesGcmSiv/Proofs/Vec.lean`) for the Android aarch64 extraction, which calls
aes-gcm's Android aarch64 `Aes256Enc` (`SivAndroid`) and the host's `Uhf`. It rests on `cpuHasAes`,
`cpuHasPmull` and the Arm models, on the backends that use them.
-/

open Aeneas Aeneas.Std Result
open aes_gcm_siv.android

namespace AesGcmSiv.Android

open Aead.Spec AesGcm.GhashHash AesGcm.SivAndroid

theorem encrypt_size (K : GcmSiv.Key) (N : GcmSiv.Nonce) (P A C : ByteArray) (T : GcmSiv.Block)
    (h : GcmSiv.encrypt K N P A = some (C, T)) : C.size = P.size := by
  unfold GcmSiv.encrypt at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, AesGcm.SivCtr.ctr_size]

/-- RFC 8452 section 4: `seal(nonce, aad, plaintext)` is `encrypt`'s ciphertext followed by its
tag, or the length error. -/
theorem seal_vec_spec (s : Aes256GcmSiv) (K : GcmSiv.Key) (hs : SivKeyed s K)
    (nonce : Std.Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    s.seal nonce aad pt ⦃ r =>
      match r with
      | .Ok v => ∃ c t, v.val = c ++ t.val ∧
          GcmSiv.encrypt K (nonceOf nonce) (bytesOf pt.val) (bytesOf aad.val) =
            some (bytesOf c, blk t)
      | .Err e => GcmSiv.encrypt K (nonceOf nonce) (bytesOf pt.val) (bytesOf aad.val) = none ∧
          e = lengthError pt.length ⦄ := by
  unfold Aes256GcmSiv.seal
  refine WP.spec_mono (AeadCiphers.VecForms.seal_vec_form pt hpt
    (fun c t => GcmSiv.encrypt K (nonceOf nonce) (bytesOf pt.val) (bytesOf aad.val) =
      some (bytesOf c, blk t))
    (fun e => GcmSiv.encrypt K (nonceOf nonce) (bytesOf pt.val) (bytesOf aad.val) = none ∧
      e = lengthError pt.length)
    (fun b => s.seal_in_place_detached nonce aad b) ?_ aead_ciphers.vector.sealed_vec
    AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err) ?_
  · intro b hb
    have hbl : b.length = pt.length := congrArg List.length hb
    refine WP.spec_mono (seal_spec s K hs nonce aad b (by omega)) ?_
    rintro ⟨r1, r2⟩ hr
    rw [hb] at hr
    unfold Sealed at hr
    cases hE : GcmSiv.encrypt K (nonceOf nonce) (bytesOf pt.val) (bytesOf aad.val) with
    | none =>
      rw [hE] at hr
      obtain ⟨h1, -⟩ := hr
      simp only at h1
      subst h1
      exact ⟨rfl, by rw [hbl]⟩
    | some p =>
      obtain ⟨ct, tag⟩ := p
      rw [hE] at hr
      obtain ⟨t, h1, h2, h3⟩ := hr
      simp only at h1 h2
      subst h1
      refine ⟨?_, by rw [h2, h3]⟩
      rw [← slice_size, h2, encrypt_size _ _ _ _ _ _ hE, slice_size]
  · intro r hr
    cases r with
    | Ok v => exact hr
    | Err e => exact hr

theorem open_vec_eq (s : Aes256GcmSiv) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    s.open nonce aad sealed = AeadCiphers.VecForms.openVecForm
      aead_ciphers.error.Error.Unauthentic sealed
      (fun b t => s.open_in_place_detached nonce aad b t) := by
  unfold Aes256GcmSiv.open AeadCiphers.VecForms.openVecForm
  refine AeadCiphers.VecForms.bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p =>
    exact AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun _ =>
      AeadCiphers.VecForms.bind_congr fun cf => by cases cf <;> rfl

/-- RFC 8452 section 5: `open(nonce, aad, sealed)` is `decrypt`'s plaintext of all but the last
16 octets under the tag they hold, or the error `open_in_place_detached` names; a shorter input
is `Unauthentic`. -/
theorem open_vec_spec (s : Aes256GcmSiv) (K : GcmSiv.Key) (hs : SivKeyed s K)
    (nonce : Std.Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    s.open nonce aad sealed ⦃ r =>
      if h : 16 ≤ sealed.length then
        match GcmSiv.decrypt K (nonceOf nonce) (bytesOf (sealed.val.take (sealed.length - 16)))
            (bytesOf aad.val) (blk (AeadCiphers.VecForms.lastTag sealed h)) with
        | some p => ∃ v, r = .Ok v ∧ bytesOf v.val = p
        | none => r = .Err (if LengthsOk (sealed.length - 16) aad.length then .Unauthentic
            else lengthError (sealed.length - 16))
      else r = .Err .Unauthentic ⦄ := by
  rw [open_vec_eq]
  refine WP.spec_mono (AeadCiphers.VecForms.open_vec_form_within .Unauthentic sealed
    (fun c t p => GcmSiv.decrypt K (nonceOf nonce) (bytesOf c) (bytesOf aad.val) (blk t) =
      some (bytesOf p))
    (fun c t e => GcmSiv.decrypt K (nonceOf nonce) (bytesOf c) (bytesOf aad.val) (blk t) = none ∧
      e = if LengthsOk c.length aad.length then .Unauthentic else lengthError c.length) _ ?_) ?_
  · intro b tag hb
    have hmax : sealed.length ≤ Usize.max := sealed.property
    refine WP.spec_mono (open_spec s K hs nonce aad b tag (by omega)) ?_
    rintro ⟨r1, r2⟩ hr
    unfold Opened at hr
    cases hD : GcmSiv.decrypt K (nonceOf nonce) (bytesOf b.val) (bytesOf aad.val) (blk tag) with
    | none =>
      rw [hD] at hr
      simp only at hr ⊢
      split at hr <;> rename_i hl <;> obtain ⟨h1, -⟩ := hr <;> rw [h1]
      · exact ⟨trivial, (ite_eq_left hl).symm⟩
      · exact ⟨trivial, (ite_eq_right hl).symm⟩
    | some pt =>
      rw [hD] at hr
      obtain ⟨h1, h2⟩ := hr
      simp only at h1 h2 ⊢
      rw [h1]
      simp only [h2]
  · intro r hr
    split
    · rename_i h
      rw [dite_eq_left h] at hr
      have hlen : (sealed.val.take (sealed.length - 16)).length = sealed.length - 16 := by
        rw [List.length_take]; show min _ sealed.val.length = _; simp [Slice.length]
      cases hD : GcmSiv.decrypt K (nonceOf nonce) (bytesOf (sealed.val.take (sealed.length - 16)))
          (bytesOf aad.val) (blk (AeadCiphers.VecForms.lastTag sealed h)) with
      | none =>
        cases r with
        | Ok v => exact absurd (hr.symm.trans hD) (by simp)
        | Err e => rw [hr.2, hlen]
      | some p =>
        cases r with
        | Ok v =>
          rw [hD] at hr
          exact ⟨v, rfl, (Option.some.inj hr).symm⟩
        | Err e => exact absurd hr.1 (by rw [hD]; simp)
    · rename_i h
      rw [dite_eq_right h] at hr
      exact hr

end AesGcmSiv.Android
