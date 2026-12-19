import AesGcm.Proofs.GcmFused
import AesGcm.Proofs.GhashPortable

/-!
# AES-GCM against SP 800-38D sections 7.1 and 7.2

On every backend, `Gcm::seal` and `Gcm::open` (`src/gcm.rs`) compute `GCM-AE_K` and `GCM-AD_K` for
a 96-bit IV and a 128-bit tag (`seal_spec`, `open_spec`). `Aes128Gcm::new` and `Aes256Gcm::new`
pick the backends the CPU has, and the ciphers they return seal and open as the specification does
under AES with the key given (`aes128_seal`, `aes128_open`, `aes256_seal`, `aes256_open`).
-/

open Aeneas Aeneas.Std Result
open aes_gcm
open aead_ciphers (ld1Octets st1Octets st1Octets_length st1Into st1Into_length)

namespace AesGcm.GcmAead

open Aead.Spec Aead.Spec.Gcm AesGcm.Gf128 AesGcm.GhashHash AesGcm.GcmCtr
  AesGcm.GcmGctr AesGcm.GcmSeal AesGcm.GcmTag AesGcm.AesKey
  AesGcm.GcmForms

theorem check_lengths_spec (text aad : Std.Usize) :
    gcm.check_lengths text aad ⦃ r =>
      r = lengthsResult aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong text.val aad.val ⦄ := by
  unfold gcm.check_lengths gcm.P_MAX gcm.A_MAX
  step*
  all_goals
    have ht : i.val = text.val := by rw [i_post]; simp
    simp only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits, one_mul] at *
    norm_num at *
  · have : i.val > i1.val := by assumption
    exact (lengthsResult_text _ _ _ (by omega)).symm
  · have : i2.val > i3.val := by assumption
    have : i2.val = aad.val := by rw [i2_post]; simp
    exact (lengthsResult_aad _ _ (by omega) (by omega)).symm
  · have : i2.val = aad.val := by rw [i2_post]; simp
    exact (lengthsResult_ok _ _ (by omega) (by omega)).symm

/-- Sections 7.1 and 7.2, step 2 for a 96-bit IV: `J_0 = IV || 0^31 || 1`. -/
theorem j0_96_spec (H : Block) (nonce : Std.Array Std.U8 12#usize) :
    gcm.Gcm.j0_96 nonce ⦃ r => j0 H (bytesOf nonce.val) = some (blk r) ⦄ := by
  unfold gcm.Gcm.j0_96
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
    { «end» := gcm.NONCE_BYTES } (by simp [gcm.NONCE_BYTES]) as ⟨s, back, hs, hsl, hback⟩
  step*
  · rw [hsl, s1_post]; simp [gcm.NONCE_BYTES]
  · have hsz : (bytesOf nonce.val).size = 12 := by rw [bytesOf_size]; simp
    have hb : (back s2).val.length = 16 := by simp
    unfold j0
    simp only [hsz, ↓reduceIte, Option.some.injEq]
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn, blk_getElem _ _ hi]
    simp only [← getElem!_pos, r_post]
    by_cases h15 : i = 15
    · subst h15
      have := set_getElem!_eq (back s2) 15#usize 1#u8 (by simp)
      simp only [show (15#usize : Std.Usize).val = 15 from rfl] at this
      rw [this]
      rfl
    · rw [set_getElem!_ne _ _ _ _ (by simpa using h15), hback, s2_post, s1_post]
      by_cases h12 : i < 12
      · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by simp; omega, by simp; omega⟩]
        rw [bytesOf_get! _ _ (by simp; omega)]
        simp [h12, Std.Array.to_slice]
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simp; omega)]
        simp only [h12, h15, ↓reduceIte, Std.Array.repeat]
        interval_cases i <;> first | omega | rfl

/-- A `Gcm` on any backends, with `CIPH_K = Aes.cipher · nr W` and the hash subkey
`H = CIPH_K(0^128)`. -/
def GcmHolds (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) : Prop :=
  (nr = 10 ∨ nr = 12 ∨ nr = 14) ∧ Dispatch.AesHolds g.aes nr W ∧
    Dispatch.KeyHolds g.hash (Aes.cipher (ofInt 0) nr W)

theorem gcm_seal_eq (g : gcm.Gcm) (J : Std.Array Std.U8 16#usize) (aad buffer : Slice Std.U8) :
    gcm.Gcm.seal g J aad buffer =
      sealFusedForm buffer (gcm.check_lengths buffer.len aad.len) (gcm.Gcm.fused g J aad buffer false)
        (fun b => gcm.Gcm.gctr g J b) (fun pad b => gcm.Gcm.tag g pad aad b) := by
  unfold gcm.Gcm.seal sealFusedForm
  simp only []
  congr 1
  funext r
  congr 1
  funext cf
  split <;> rfl

theorem gcm_open_eq (g : gcm.Gcm) (J : Std.Array Std.U8 16#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) (len : Std.Usize) :
    gcm.Gcm.open g J aad buffer tag len =
      openFusedForm aead_ciphers.error.Error.Unauthentic buffer tag len
        (gcm.check_lengths buffer.len aad.len) (gcm.Gcm.fused g J aad buffer true)
        (gcm.Gcm.gctr g J (Std.Array.to_slice (Std.Array.empty Std.U8)))
        (fun b => gcm.Gcm.gctr g J b) (fun pad b => gcm.Gcm.tag g pad aad b) := by
  unfold gcm.Gcm.open openFusedForm
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  congr 1
  funext r
  congr 1
  funext cf
  split <;> rfl

/-- `Gcm::seal(j0_96(nonce), A, P)` is Algorithm 4, `GCM-AE_K(IV, P, A)`, with a 128-bit tag. -/
theorem seal_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hg : GcmHolds g nr W)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    (do let j ← gcm.Gcm.j0_96 nonce; gcm.Gcm.seal g j aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  obtain ⟨hnr, hc, hk⟩ := hg
  step with j0_96_spec (Aes.cipher (ofInt 0) nr W) nonce as ⟨J, hJ⟩
  rw [gcm_seal_eq]
  exact seal_fused_form _ _ (fun B => Aes.cipher B nr W) (bytesOf nonce.val) (blk J)
    (by rw [bytesOf_size]; simp) hJ aad buffer _ _ _ _
    (by simpa using check_lengths_spec buffer.len aad.len)
    (fun hl => GcmFused.fused_seal_spec g nr W hnr hc hk J aad buffer hl)
    (Dispatch.gctr_spec g nr W hc hnr J buffer)
    (fun pad ct hA hC => tag_spec g _ hk pad aad ct hA hC)

/-- `Gcm::open(j0_96(nonce), A, C, T, 16)` is Algorithm 5, `GCM-AD_K(IV, C, A, T)`, with a
128-bit tag. -/
theorem open_spec (g : gcm.Gcm) (nr : Nat) (W : _root_.Array Aes.Word) (hg : GcmHolds g nr W)
    (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    (do let j ← gcm.Gcm.j0_96 nonce; gcm.Gcm.open g j aad buffer tag _root_.aead_ciphers.TAG_BYTES) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  obtain ⟨hnr, hc, hk⟩ := hg
  step with j0_96_spec (Aes.cipher (ofInt 0) nr W) nonce as ⟨J, hJ⟩
  rw [gcm_open_eq]
  exact open_fused_form _ _ _ (fun B => Aes.cipher B nr W) (bytesOf nonce.val) (blk J)
    (by rw [bytesOf_size]; simp) hJ aad buffer tag _root_.aead_ciphers.TAG_BYTES (by simp [_root_.aead_ciphers.TAG_BYTES]) _ _ _ _ _
    (by simpa using check_lengths_spec buffer.len aad.len)
    (fun hl => GcmFused.fused_open_spec g nr W hnr hc hk J aad buffer hl)
    (WP.spec_mono (Dispatch.gctr_spec g nr W hc hnr J _) (fun _ h => h.1))
    (Dispatch.gctr_spec g nr W hc hnr J buffer) (fun pad ct hA hC => tag_spec g _ hk pad aad ct hA hC)

/-- `Gcm::new(key, cipher, hash)` keys AES with `KEYEXPANSION(key)` and GHASH with
`H = CIPH_K(0^128)` (Algorithm 4 step 1), on every backend the CPU has. -/
theorem new_spec (key : Slice Std.U8) (h : key.length = 16 ∨ key.length = 32) (cb : aes.Backend)
    (hb : ghash.Backend) (hcb : cb = .Armv8 → cpuHasAes = true)
    (hhb : hb = .Pmull → cpuHasPmull = true) :
    gcm.Gcm.new key cb hb ⦃ g => ∃ nk nr,
      Params key.length nk nr ∧ GcmHolds g nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold gcm.Gcm.new
  step with Dispatch.aes_new_spec key h cb hcb as ⟨c, nk, nr, hp, hc⟩
  have hnr : nr = 10 ∨ nr = 12 ∨ nr = 14 := by unfold Params at hp; omega
  step with Dispatch.encrypt1_spec c nr _ hc hnr (Std.Array.repeat 16#usize 0#u8) as ⟨h1, hh1⟩
  step with Dispatch.key_new_spec h1 hb hhb as ⟨k, hk⟩
  step*
  refine ⟨nk, nr, hp, hnr, hc, ?_⟩
  have : blk h1 = Aes.cipher (ofInt 0) nr (Aes.keyExpansion nk nr (keyBytes key)) := by
    rw [← zero_block]; exact hh1
  rw [← this]; exact hk

/-- `Gcm::new(key, Portable, Portable)`, which also takes a 24-octet key. -/
theorem new_portable_spec (key : Slice Std.U8)
    (h : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    gcm.Gcm.new key aes.Backend.Portable ghash.Backend.Portable ⦃ g => ∃ nk nr,
      Params key.length nk nr ∧ GcmHolds g nr (Aes.keyExpansion nk nr (keyBytes key)) ⦄ := by
  unfold gcm.Gcm.new
  step with AesKey.new_portable_spec key h as ⟨c, nk, nr, hp, hc⟩
  have hnr : nr = 10 ∨ nr = 12 ∨ nr = 14 := by unfold Params at hp; omega
  step with encrypt1_portable_spec c nr _ hc hnr (Std.Array.repeat 16#usize 0#u8) as ⟨h1, hh1⟩
  step with key_new_spec GhashPortable.clmulSpec h1 as ⟨k, hk⟩
  step*
  refine ⟨nk, nr, hp, hnr, Or.inl hc, Or.inl ?_⟩
  have : blk h1 = Aes.cipher (ofInt 0) nr (Aes.keyExpansion nk nr (keyBytes key)) := by
    rw [← zero_block]; exact hh1
  rw [← this]; exact hk

/-- `Aes128Gcm::seal_in_place_detached` on any backends is `GCM-AE_K` with a 96-bit IV and a
128-bit tag. -/
theorem aes128_seal_spec (g : gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    gcm.Aes128Gcm.seal_in_place_detached g nonce aad buffer ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ :=
  seal_spec g.gcm nr W hg nonce aad buffer

/-- `Aes128Gcm::open_in_place_detached` on any backends is `GCM-AD_K` with a 96-bit IV and a
128-bit tag. -/
theorem aes128_open_spec (g : gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    gcm.Aes128Gcm.open_in_place_detached g nonce aad buffer tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  unfold gcm.Aes128Gcm.open_in_place_detached
  simp only [aes_gcm.aead_ciphers.TAG_BYTES, bind_ok]
  exact open_spec g.gcm nr W hg nonce aad buffer tag

/-- `Aes256Gcm::seal_in_place_detached` on any backends is `GCM-AE_K` with a 96-bit IV and a
128-bit tag. -/
theorem aes256_seal_spec (g : gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8) :
    gcm.Aes256Gcm.seal_in_place_detached g nonce aad buffer ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ :=
  seal_spec g.gcm nr W hg nonce aad buffer

/-- `Aes256Gcm::open_in_place_detached` on any backends is `GCM-AD_K` with a 96-bit IV and a
128-bit tag. -/
theorem aes256_open_spec (g : gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad buffer : Slice Std.U8)
    (tag : Std.Array Std.U8 16#usize) :
    gcm.Aes256Gcm.open_in_place_detached g nonce aad buffer tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  unfold gcm.Aes256Gcm.open_in_place_detached
  simp only [aes_gcm.aead_ciphers.TAG_BYTES, bind_ok]
  exact open_spec g.gcm nr W hg nonce aad buffer tag

/-! ## From the key -/

theorem aes128_new_spec (key : Std.Array Std.U8 16#usize) :
    gcm.Aes128Gcm.new key ⦃ g => GcmHolds g.gcm 10 (Aes.keyExpansion 4 10 (toBytes (key128 key))) ⦄ := by
  unfold gcm.Aes128Gcm.new
  simp only [lift, bind_ok]
  step with Dispatch.aes_detect_spec as ⟨cb, hcb⟩
  step with Dispatch.ghash_detect_spec as ⟨hb, hhb⟩
  have hl : (Std.Array.to_slice key).length = 16 := by simp
  step with new_spec (Std.Array.to_slice key) (Or.inl hl) cb hb hcb hhb as ⟨g, nk, nr, hp, hg⟩
  rw [hl] at hp
  obtain ⟨rfl, rfl⟩ : nk = 4 ∧ nr = 10 := by unfold Params at hp; omega
  rw [← keyBytes128]; exact hg

theorem aes256_new_spec (key : Std.Array Std.U8 32#usize) :
    gcm.Aes256Gcm.new key ⦃ g => GcmHolds g.gcm 14 (Aes.keyExpansion 8 14 (toBytes (key256 key))) ⦄ := by
  unfold gcm.Aes256Gcm.new
  simp only [lift, bind_ok]
  step with Dispatch.aes_detect_spec as ⟨cb, hcb⟩
  step with Dispatch.ghash_detect_spec as ⟨hb, hhb⟩
  have hl : (Std.Array.to_slice key).length = 32 := by simp
  step with new_spec (Std.Array.to_slice key) (Or.inr hl) cb hb hcb hhb as ⟨g, nk, nr, hp, hg⟩
  rw [hl] at hp
  obtain ⟨rfl, rfl⟩ : nk = 8 ∧ nr = 14 := by unfold Params at hp; omega
  rw [← keyBytes256]; exact hg

/-- `Aes128Gcm::new(K)` and `seal_in_place_detached`, on the backends the CPU has, are `GCM-AE_K`
under AES-128. -/
theorem aes128_seal (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) :
    (do let g ← gcm.Aes128Gcm.new key
        gcm.Aes128Gcm.seal_in_place_detached g nonce aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes128 (key128 key)) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_seal_spec g 10 _ hg nonce aad buffer

/-- `Aes128Gcm::new(K)` and `open_in_place_detached`, on the backends the CPU has, are `GCM-AD_K`
under AES-128. -/
theorem aes128_open (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize) :
    (do let g ← gcm.Aes128Gcm.new key
        gcm.Aes128Gcm.open_in_place_detached g nonce aad buffer tag) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (aesCiph Aes.aes128 (key128 key)) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_open_spec g 10 _ hg nonce aad buffer tag

/-- `Aes256Gcm::new(K)` and `seal_in_place_detached`, on the backends the CPU has, are `GCM-AE_K`
under AES-256. -/
theorem aes256_seal (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) :
    (do let g ← gcm.Aes256Gcm.new key
        gcm.Aes256Gcm.seal_in_place_detached g nonce aad buffer) ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes256 (key256 key)) 128
        (bytesOf nonce.val) (bytesOf buffer.val) (bytesOf aad.val)) buffer r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_seal_spec g 14 _ hg nonce aad buffer

/-- `Aes256Gcm::new(K)` and `open_in_place_detached`, on the backends the CPU has, are `GCM-AD_K`
under AES-256. -/
theorem aes256_open (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad buffer : Slice Std.U8) (tag : Std.Array Std.U8 16#usize) :
    (do let g ← gcm.Aes256Gcm.new key
        gcm.Aes256Gcm.open_in_place_detached g nonce aad buffer tag) ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (decrypt (aesCiph Aes.aes256 (key256 key)) 128 (bytesOf nonce.val) (bytesOf buffer.val)
          (bytesOf aad.val) (bytesOf tag.val)) aad buffer r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_open_spec g 14 _ hg nonce aad buffer tag

/-! ## The vector forms -/

/-- `Aes128Gcm::seal` is Algorithm 4: the ciphertext followed by its tag. -/
theorem aes128_seal_vec_spec (g : gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    gcm.Aes128Gcm.seal g nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  unfold gcm.Aes128Gcm.seal
  exact seal_vec_of_sealed _ _ pt hpt (fun B => Aes.cipher B nr W) (bytesOf nonce.val)
    (bytesOf aad.val) (fun s => gcm.Aes128Gcm.seal_in_place_detached g nonce aad s)
    (fun b => aes128_seal_spec g nr W hg nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem aes128_open_vec_eq (g : gcm.Aes128Gcm) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    gcm.Aes128Gcm.open g nonce aad sealed = AeadCiphers.VecForms.openVecForm aead_ciphers.error.Error.Unauthentic sealed
      (fun s t => gcm.Aes128Gcm.open_in_place_detached g nonce aad s t) := by
  unfold gcm.Aes128Gcm.open AeadCiphers.VecForms.openVecForm
  refine AeadCiphers.VecForms.bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p =>
    exact AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun cf => by
      cases cf <;> rfl

/-- `Aes128Gcm::open` is Algorithm 5 with the last 16 octets as the tag. -/
theorem aes128_open_vec_spec (g : gcm.Aes128Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    gcm.Aes128Gcm.open g nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  rw [aes128_open_vec_eq]
  exact open_vec_of_opened _ _ _ aad sealed _ _
    (fun b t => aes128_open_spec g nr W hg nonce aad b t)

/-- `Aes128Gcm::new(K)` and `seal`, on the backends the CPU has, are `GCM-AE_K` under
AES-128. -/
theorem aes128_seal_vec (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    (do let g ← gcm.Aes128Gcm.new key
        gcm.Aes128Gcm.seal g nonce aad pt) ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes128 (key128 key)) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_seal_vec_spec g 10 _ hg nonce aad pt hpt

/-- `Aes128Gcm::new(K)` and `open`, on the backends the CPU has, are `GCM-AD_K` under
AES-128. -/
theorem aes128_open_vec (key : Std.Array Std.U8 16#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    (do let g ← gcm.Aes128Gcm.new key
        gcm.Aes128Gcm.open g nonce aad sealed) ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (aesCiph Aes.aes128 (key128 key)) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  step with aes128_new_spec key as ⟨g, hg⟩
  exact aes128_open_vec_spec g 10 _ hg nonce aad sealed

/-- `Aes256Gcm::seal` is Algorithm 4: the ciphertext followed by its tag. -/
theorem aes256_seal_vec_spec (g : gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    gcm.Aes256Gcm.seal g nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (fun B => Aes.cipher B nr W) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  unfold gcm.Aes256Gcm.seal
  exact seal_vec_of_sealed _ _ pt hpt (fun B => Aes.cipher B nr W) (bytesOf nonce.val)
    (bytesOf aad.val) (fun s => gcm.Aes256Gcm.seal_in_place_detached g nonce aad s)
    (fun b => aes256_seal_spec g nr W hg nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem aes256_open_vec_eq (g : gcm.Aes256Gcm) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    gcm.Aes256Gcm.open g nonce aad sealed = AeadCiphers.VecForms.openVecForm aead_ciphers.error.Error.Unauthentic sealed
      (fun s t => gcm.Aes256Gcm.open_in_place_detached g nonce aad s t) := by
  unfold gcm.Aes256Gcm.open AeadCiphers.VecForms.openVecForm
  refine AeadCiphers.VecForms.bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p =>
    exact AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun _ => AeadCiphers.VecForms.bind_congr fun cf => by
      cases cf <;> rfl

/-- `Aes256Gcm::open` is Algorithm 5 with the last 16 octets as the tag. -/
theorem aes256_open_vec_spec (g : gcm.Aes256Gcm) (nr : Nat) (W : _root_.Array Aes.Word)
    (hg : GcmHolds g.gcm nr W) (nonce : Std.Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    gcm.Aes256Gcm.open g nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (fun B => Aes.cipher B nr W) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  rw [aes256_open_vec_eq]
  exact open_vec_of_opened _ _ _ aad sealed _ _
    (fun b t => aes256_open_spec g nr W hg nonce aad b t)

/-- `Aes256Gcm::new(K)` and `seal`, on the backends the CPU has, are `GCM-AE_K` under
AES-256. -/
theorem aes256_seal_vec (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad pt : Slice Std.U8) (hpt : pt.length + 32 ≤ Usize.max) :
    (do let g ← gcm.Aes256Gcm.new key
        gcm.Aes256Gcm.seal g nonce aad pt) ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong (encrypt (aesCiph Aes.aes256 (key256 key)) 128
        (bytesOf nonce.val) (bytesOf pt.val) (bytesOf aad.val)) pt.length r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_seal_vec_spec g 14 _ hg nonce aad pt hpt

/-- `Aes256Gcm::new(K)` and `open`, on the backends the CPU has, are `GCM-AD_K` under
AES-256. -/
theorem aes256_open_vec (key : Std.Array Std.U8 32#usize) (nonce : Std.Array Std.U8 12#usize)
    (aad sealed : Slice Std.U8) :
    (do let g ← gcm.Aes256Gcm.new key
        gcm.Aes256Gcm.open g nonce aad sealed) ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.AadTooLong aead_ciphers.error.Error.Unauthentic
        (fun C T => decrypt (aesCiph Aes.aes256 (key256 key)) 128 (bytesOf nonce.val) C
          (bytesOf aad.val) T) aad sealed r ⦄ := by
  step with aes256_new_spec key as ⟨g, hg⟩
  exact aes256_open_vec_spec g 14 _ hg nonce aad sealed

/-! ## Which backend a key holds -/

theorem aes_new_backend (key : Slice Std.U8) (b : aes.Backend) (c : aes.Aes)
    (h : aes.Aes.new key b = ok c) : aes.Aes.backend c = ok b := by
  unfold aes.Aes.new at h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  cases b with
  | Portable =>
    obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
    rw [← Result.ok_injective h]
    rfl
  | Armv8 =>
    obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
    rw [← Result.ok_injective h]
    rfl

theorem gcm_new_backend (key : Slice Std.U8) (cb : aes.Backend) (hb : ghash.Backend)
    (g : gcm.Gcm) (h : gcm.Gcm.new key cb hb = ok g) :
    aes.Aes.backend g.aes = ok cb := by
  unfold gcm.Gcm.new at h
  obtain ⟨c, hc, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  obtain ⟨_, -, h⟩ := AeadCiphers.VecForms.of_bind_ok h
  rw [← Result.ok_injective h]
  exact aes_new_backend key cb c hc

/-- A key for the backend `detect` names runs on the AES instructions when the CPU has them. -/
theorem detected_is_accelerated (cb : aes.Backend) (h : aes.Backend.detect = ok cb) :
    core.cmp.PartialEq.ne.trait_default aes.Backend.Insts.CoreCmpPartialEqBackend cb
      aes.Backend.Portable = ok cpuHasAes := by
  unfold aes.Backend.detect aes.armv8.available at h
  cases hcpu : cpuHasAes <;> simp [hcpu] at h <;> rw [← h] <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      aes.Backend.Insts.CoreCmpPartialEqBackend.eq, aes.Backend.read_discriminant]

/-- `Aes128Gcm::is_accelerated` reports whether the CPU has the AES instructions. -/
theorem aes128_is_accelerated (key : Std.Array Std.U8 16#usize) :
    (do let g ← gcm.Aes128Gcm.new key
        gcm.Aes128Gcm.is_accelerated g) ⦃ b => b = cpuHasAes ⦄ := by
  obtain ⟨g, hg, -⟩ := AeadCiphers.VecForms.exists_ok (aes128_new_spec key)
  rw [hg, bind_ok]
  unfold gcm.Aes128Gcm.new at hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨cb, hcb, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, hn, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  rw [← Result.ok_injective hg]
  unfold gcm.Aes128Gcm.is_accelerated
  rw [gcm_new_backend _ _ _ _ hn, bind_ok, detected_is_accelerated cb hcb]
  simp

/-- `Aes256Gcm::is_accelerated` reports whether the CPU has the AES instructions. -/
theorem aes256_is_accelerated (key : Std.Array Std.U8 32#usize) :
    (do let g ← gcm.Aes256Gcm.new key
        gcm.Aes256Gcm.is_accelerated g) ⦃ b => b = cpuHasAes ⦄ := by
  obtain ⟨g, hg, -⟩ := AeadCiphers.VecForms.exists_ok (aes256_new_spec key)
  rw [hg, bind_ok]
  unfold gcm.Aes256Gcm.new at hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨cb, hcb, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, -, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  obtain ⟨_, hn, hg⟩ := AeadCiphers.VecForms.of_bind_ok hg
  rw [← Result.ok_injective hg]
  unfold gcm.Aes256Gcm.is_accelerated
  rw [gcm_new_backend _ _ _ _ hn, bind_ok, detected_is_accelerated cb hcb]
  simp

end AesGcm.GcmAead
