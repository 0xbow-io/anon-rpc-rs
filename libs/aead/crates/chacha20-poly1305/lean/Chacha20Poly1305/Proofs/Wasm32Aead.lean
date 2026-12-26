import Chacha20Poly1305.Proofs.Wasm32Mac

/-!
# ChaCha20-Poly1305 and XChaCha20-Poly1305 on wasm32

The WebAssembly extraction's public functions, in place and returning a vector, against RFC 8439
and draft-irtf-cfrg-xchacha-03. The simd128 keystream is `Wasm32.lean`'s, the MAC on 26-bit limbs
is `Wasm32Mac.lean`'s, and the code around them is the shapes of `AeadForms.lean`. `h32` says that
a `usize` has wasm32's 32 bits.
-/

open Aeneas Aeneas.Std Result
open chacha20_poly1305
open AeadCiphers.VecForms
open Chacha20Poly1305.ChaCha20 Chacha20Poly1305.Poly1305 Chacha20Poly1305.Keystream Chacha20Poly1305.Encrypt
  Chacha20Poly1305.Aead

namespace Chacha20Poly1305.Wasm32Aead

/-! ## The keystream -/

/-- `apply_keystream`: RFC 8439 section 2.4.1's `chacha20_encrypt` of the buffer, or
`CounterExhausted` with the buffer untouched where the spec has no encryption. -/
theorem apply_keystream_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (counter : Std.U32) (nonce : Array Std.U8 12#usize) (buf : Slice Std.U8) :
    wasm32.chacha20.apply_keystream key counter nonce buf ⦃ r =>
      match Aead.Spec.ChaCha20.encrypt (octVec key) (wd counter) (octVec nonce)
          (bytesOf buf.val) with
      | some out => r.1 = .Ok () ∧ bytesOf r.2.val = out
      | none => r.1 = .Err aead_ciphers.error.Error.CounterExhausted ∧ r.2 = buf ⦄ := by
  unfold wasm32.chacha20.apply_keystream
  step as ⟨b, hb⟩
  have hl : (Slice.len buf).val = buf.length := by simp
  rw [hl] at hb
  split
  · rename_i hbt
    have hfit : counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32 := by
      rw [hb] at hbt; simpa using hbt
    step as ⟨kw, hkw⟩
    step as ⟨nw, hnw⟩
    step with Wasm32.xor_keystream_spec h32 kw counter nw buf hfit as ⟨r, hrl, hr⟩
    rw [encrypt_bytes key nonce kw nw counter hkw hnw buf.val r.val hfit hrl hr]
  · rename_i hbf
    have hnf : ¬ (counter.val + (buf.length + 63) / 64 ≤ 2 ^ 32) := by
      rw [hb] at hbf; simpa using hbf
    simp only [WP.spec_ok]
    have hnone : Aead.Spec.ChaCha20.encrypt (octVec key) (wd counter) (octVec nonce)
        (bytesOf buf.val) = none := by
      unfold Aead.Spec.ChaCha20.encrypt
      rw [ite_eq_left (by rw [bytesOf_size, wd_toNat]; simp only [Slice.length] at hnf; omega)]
    rw [hnone]
    simp

/-! ## `seal` and `open` -/

theorem check_length_spec (len : Std.Usize) :
    wasm32.chacha20poly1305.check_length len ⦃ r => r = lengthResult aead_ciphers.error.Error.TooLong len.val ⦄ := by
  unfold wasm32.chacha20poly1305.check_length wasm32.chacha20poly1305.P_MAX wasm32.chacha20.BLOCKS
  have hBB : wasm32.chacha20.BLOCK_BYTES = 64#usize := by simp [wasm32.chacha20.BLOCK_BYTES]
  have hc64 : (UScalar.cast UScalarTy.U64 (64#usize)).val = 64 := by
    rw [UScalar.cast_val_eq]; simp
  simp only [hBB, lift, bind_ok]
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  step as ⟨p, hp⟩
  have hpv : p.val = Aead.Spec.ChaCha20Poly1305.pMax := by
    rw [hp, hb1, hc64, hb]; simp [U64.size, U64.numBits, Aead.Spec.ChaCha20Poly1305.pMax]
  unfold lengthResult
  split
  · rename_i hgt
    have h1 : (UScalar.cast UScalarTy.U64 len).val > p.val := hgt
    rw [cast64, hpv] at h1
    simp only [WP.spec_ok]
    rw [ite_eq_right (by omega)]
  · rename_i hgt
    have h1 : ¬ (UScalar.cast UScalarTy.U64 len).val > p.val := hgt
    rw [cast64, hpv] at h1
    simp only [WP.spec_ok]
    rw [ite_eq_left (by omega)]

/-- `one_time_key`: section 2.6's `poly1305_key_gen`, octets 0 to 31 of block 0. -/
theorem one_time_key_spec (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j)) :
    wasm32.chacha20poly1305.one_time_key kw nw ⦃ otk =>
      keyVec otk = Aead.Spec.ChaCha20Poly1305.poly1305KeyGen (octVec key) (octVec nonce) ⦄ := by
  unfold wasm32.chacha20poly1305.one_time_key
  exact WP.spec_mono (Wasm32.first_half_block_spec kw 0#u32 nw)
    (fun otk hotk => one_time_key_octets key nonce kw nw hk hn otk hotk)

theorem seal_eq (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (aad buf : Slice Std.U8) :
    wasm32.chacha20poly1305.seal kw nw aad buf =
      sealForm buf (wasm32.chacha20poly1305.check_length buf.len)
        (wasm32.chacha20poly1305.one_time_key kw nw) (wasm32.chacha20.xor_keystream kw 1#u32 nw buf)
        (fun k b => wasm32.chacha20poly1305.tag k aad b) := by
  unfold wasm32.chacha20poly1305.seal sealForm
  simp only [wasm32.ct_wipe.secret.Secret.new,
    wasm32.ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_ok]
  exact bind_congr fun r => bind_congr fun cf => by cases cf <;> rfl

theorem open_eq (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (aad buf : Slice Std.U8) (expected : Array Std.U8 16#usize) :
    wasm32.chacha20poly1305.open kw nw aad buf expected =
      openForm aead_ciphers.error.Error.Unauthentic buf expected _root_.aead_ciphers.TAG_BYTES (wasm32.chacha20poly1305.check_length buf.len)
        (wasm32.chacha20poly1305.one_time_key kw nw) (wasm32.chacha20.xor_keystream kw 1#u32 nw buf)
        (fun k b => wasm32.chacha20poly1305.tag k aad b) := by
  unfold wasm32.chacha20poly1305.open openForm
  simp only [wasm32.ct_wipe.secret.Secret.new,
    wasm32.ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref, chacha20_poly1305.aead_ciphers.TAG_BYTES, bind_ok]
  exact bind_congr fun r => bind_congr fun cf => by cases cf <;> rfl

/-- `seal`: section 2.8.1's `chacha20_aead_encrypt`, the ciphertext in place and the tag, or
`TooLong` with the buffer untouched. -/
theorem seal_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (nonce : Array Std.U8 12#usize) (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j))
    (aad buf : Slice Std.U8) :
    wasm32.chacha20poly1305.seal kw nw aad buf ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong (Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce)
        (bytesOf aad.val) (bytesOf buf.val)) buf r ⦄ := by
  rw [seal_eq]
  refine seal_form _ (octVec key) (octVec nonce) aad buf _ _ _ _
    (by simpa using check_length_spec buf.len) (one_time_key_spec key nonce kw nw hk hn)
    (fun hp => ?_) (fun k b => Wasm32Mac.tag_spec k aad b)
  have hfit := pmax_fits buf.length hp
  refine WP.spec_mono (Wasm32.xor_keystream_spec h32 kw 1#u32 nw buf hfit) (fun b1 hb1 => ?_)
  rw [← encrypt_bytes key nonce kw nw 1#u32 hk hn buf.val b1.val hfit hb1.1 hb1.2, wd_one]

/-- `open`: section 2.8's decryption, the plaintext in place, or `TooLong` with the buffer
untouched, or `Unauthentic` with the buffer zeroed. -/
theorem open_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (nonce : Array Std.U8 12#usize) (kw : Array Std.U32 8#usize) (nw : Array Std.U32 3#usize)
    (hk : ∀ j < 8, wd kw.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (hn : ∀ j < 3, wd nw.val[j]! = Aead.Spec.le32At (bytesOf nonce.val) (4 * j))
    (aad buf : Slice Std.U8) (expected : Array Std.U8 16#usize) :
    wasm32.chacha20poly1305.open kw nw aad buf expected ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic (Aead.Spec.ChaCha20Poly1305.decrypt
        (octVec key) (octVec nonce) (bytesOf aad.val) (bytesOf buf.val) (tagVec expected)) buf r ⦄ := by
  rw [open_eq]
  refine open_form _ _ (octVec key) (octVec nonce) aad buf expected _root_.aead_ciphers.TAG_BYTES
    (by simp [_root_.aead_ciphers.TAG_BYTES]) _ _ _ _
    (by simpa using check_length_spec buf.len) (one_time_key_spec key nonce kw nw hk hn)
    (fun hp => ?_) (fun k b => Wasm32Mac.tag_spec k aad b)
  have hfit := pmax_fits buf.length hp
  refine WP.spec_mono (Wasm32.xor_keystream_spec h32 kw 1#u32 nw buf hfit) (fun b1 hb1 => ?_)
  rw [← encrypt_bytes key nonce kw nw 1#u32 hk hn buf.val b1.val hfit hb1.1 hb1.2, wd_one]

/-! ## `ChaCha20Poly1305` -/

theorem chacha_new_spec (key : Array Std.U8 32#usize) :
    wasm32.chacha20poly1305.ChaCha20Poly1305.new key ⦃ c =>
      ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j) ⦄ := by
  unfold wasm32.chacha20poly1305.ChaCha20Poly1305.new
  step with key_words_new_spec key as ⟨kw, hkw⟩
  exact hkw

/-- `ChaCha20Poly1305::seal_in_place_detached` from `new(key)`: RFC 8439 section 2.8. -/
theorem chacha_seal_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad buf : Slice Std.U8) :
    wasm32.chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached c nonce aad buf ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong (Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce)
        (bytesOf aad.val) (bytesOf buf.val)) buf r ⦄ := by
  unfold wasm32.chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached
  step with nonce_words_spec nonce as ⟨nw, hn⟩
  exact seal_spec h32 key nonce c.key nw hk hn aad buf

/-- `ChaCha20Poly1305::open_in_place_detached` from `new(key)`: RFC 8439 section 2.8. -/
theorem chacha_open_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad buf : Slice Std.U8)
    (tag : Array Std.U8 16#usize) :
    wasm32.chacha20poly1305.ChaCha20Poly1305.open_in_place_detached c nonce aad buf tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic (Aead.Spec.ChaCha20Poly1305.decrypt (octVec key)
        (octVec nonce) (bytesOf aad.val) (bytesOf buf.val) (tagVec tag)) buf r ⦄ := by
  unfold wasm32.chacha20poly1305.ChaCha20Poly1305.open_in_place_detached
  step with nonce_words_spec nonce as ⟨nw, hn⟩
  exact open_spec h32 key nonce c.key nw hk hn aad buf tag

/-- `ChaCha20Poly1305::seal`: the ciphertext followed by its tag. -/
theorem chacha_seal_vec_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    wasm32.chacha20poly1305.ChaCha20Poly1305.seal c nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong (Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce)
        (bytesOf aad.val) (bytesOf pt.val)) r ⦄ := by
  unfold wasm32.chacha20poly1305.ChaCha20Poly1305.seal
  exact seal_vec_of_sealed _ pt hpt
    (Aead.Spec.ChaCha20Poly1305.encrypt (octVec key) (octVec nonce) (bytesOf aad.val))
    (fun ct tag h => by
      rw [aead_encrypt_size _ _ _ _ _ _ h, bytesOf_size])
    (fun s => wasm32.chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached c nonce aad s)
    (fun b => chacha_seal_spec h32 key c hk nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem chacha_open_vec_eq (c : wasm32.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    wasm32.chacha20poly1305.ChaCha20Poly1305.open c nonce aad sealed =
      openVecForm aead_ciphers.error.Error.Unauthentic sealed (fun s t =>
        wasm32.chacha20poly1305.ChaCha20Poly1305.open_in_place_detached c nonce aad s t) := by
  unfold wasm32.chacha20poly1305.ChaCha20Poly1305.open openVecForm
  refine bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p => exact bind_congr fun _ => bind_congr fun _ => bind_congr fun cf => by cases cf <;> rfl

/-- `ChaCha20Poly1305::open`: the last 16 octets are the tag, and the rest opens with the decryption. -/
theorem chacha_open_vec_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.ChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 12#usize) (aad sealed : Slice Std.U8) :
    wasm32.chacha20poly1305.ChaCha20Poly1305.open c nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic
        (Aead.Spec.ChaCha20Poly1305.decrypt (octVec key) (octVec nonce) (bytesOf aad.val)) sealed r ⦄ := by
  rw [chacha_open_vec_eq]
  exact open_vec_of_opened _ _ sealed _ _ (fun b t => chacha_open_spec h32 key c hk nonce aad b t)

/-! ## `XChaCha20Poly1305` -/

theorem xchacha_new_spec (key : Array Std.U8 32#usize) :
    wasm32.chacha20poly1305.XChaCha20Poly1305.new key ⦃ c =>
      ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j) ⦄ := by
  unfold wasm32.chacha20poly1305.XChaCha20Poly1305.new
  step with key_words_new_spec key as ⟨kw, hkw⟩
  exact hkw

/-- `XChaCha20Poly1305::seal_in_place_detached` from `new(key)`: draft-irtf-cfrg-xchacha-03 section 2.3. -/
theorem xchacha_seal_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad buf : Slice Std.U8) :
    wasm32.chacha20poly1305.XChaCha20Poly1305.seal_in_place_detached c nonce aad buf ⦃ r =>
      Sealed aead_ciphers.error.Error.TooLong (Aead.Spec.XChaCha20.aeadEncrypt (octVec key) (octVec nonce)
        (bytesOf aad.val) (bytesOf buf.val)) buf r ⦄ := by
  unfold wasm32.chacha20poly1305.XChaCha20Poly1305.seal_in_place_detached
  step with xchacha_subkey_spec key c.key hk nonce as ⟨sk, hsk⟩
  step with xchacha_nonce_spec nonce as ⟨nw, hn⟩
  have h := seal_spec h32 _ _ sk nw hsk hn aad buf
  rw [octVec_arrOf, octVec_arrOf] at h
  exact h

/-- `XChaCha20Poly1305::open_in_place_detached` from `new(key)`: draft-irtf-cfrg-xchacha-03 section 2.3. -/
theorem xchacha_open_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad buf : Slice Std.U8)
    (tag : Array Std.U8 16#usize) :
    wasm32.chacha20poly1305.XChaCha20Poly1305.open_in_place_detached c nonce aad buf tag ⦃ r =>
      Opened aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic (Aead.Spec.XChaCha20.aeadDecrypt (octVec key)
        (octVec nonce) (bytesOf aad.val) (bytesOf buf.val) (tagVec tag)) buf r ⦄ := by
  unfold wasm32.chacha20poly1305.XChaCha20Poly1305.open_in_place_detached
  step with xchacha_subkey_spec key c.key hk nonce as ⟨sk, hsk⟩
  step with xchacha_nonce_spec nonce as ⟨nw, hn⟩
  have h := open_spec h32 _ _ sk nw hsk hn aad buf tag
  rw [octVec_arrOf, octVec_arrOf] at h
  exact h

/-- `XChaCha20Poly1305::seal`: the ciphertext followed by its tag. -/
theorem xchacha_seal_vec_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad pt : Slice Std.U8)
    (hpt : pt.length + 32 ≤ Usize.max) :
    wasm32.chacha20poly1305.XChaCha20Poly1305.seal c nonce aad pt ⦃ r =>
      SealedVec aead_ciphers.error.Error.TooLong (Aead.Spec.XChaCha20.aeadEncrypt (octVec key) (octVec nonce)
        (bytesOf aad.val) (bytesOf pt.val)) r ⦄ := by
  unfold wasm32.chacha20poly1305.XChaCha20Poly1305.seal
  exact seal_vec_of_sealed _ pt hpt
    (Aead.Spec.XChaCha20.aeadEncrypt (octVec key) (octVec nonce) (bytesOf aad.val))
    (fun ct tag h => by
      unfold Aead.Spec.XChaCha20.aeadEncrypt at h
      rw [aead_encrypt_size _ _ _ _ _ _ h, bytesOf_size])
    (fun s => wasm32.chacha20poly1305.XChaCha20Poly1305.seal_in_place_detached c nonce aad s)
    (fun b => xchacha_seal_spec h32 key c hk nonce aad b)
    aead_ciphers.vector.sealed_vec AeadCiphers.SealedVec.host_ok AeadCiphers.SealedVec.host_err

theorem xchacha_open_vec_eq (c : wasm32.chacha20poly1305.XChaCha20Poly1305)
    (nonce : Array Std.U8 24#usize) (aad sealed : Slice Std.U8) :
    wasm32.chacha20poly1305.XChaCha20Poly1305.open c nonce aad sealed =
      openVecForm aead_ciphers.error.Error.Unauthentic sealed (fun s t =>
        wasm32.chacha20poly1305.XChaCha20Poly1305.open_in_place_detached c nonce aad s t) := by
  unfold wasm32.chacha20poly1305.XChaCha20Poly1305.open openVecForm
  refine bind_congr fun o => ?_
  cases o with
  | none => rfl
  | some p => exact bind_congr fun _ => bind_congr fun _ => bind_congr fun cf => by cases cf <;> rfl

/-- `XChaCha20Poly1305::open`: the last 16 octets are the tag, and the rest opens with the decryption. -/
theorem xchacha_open_vec_spec (h32 : System.Platform.numBits = 32) (key : Array Std.U8 32#usize)
    (c : wasm32.chacha20poly1305.XChaCha20Poly1305)
    (hk : ∀ j < 8, wd c.key.val[j]! = Aead.Spec.le32At (bytesOf key.val) (4 * j))
    (nonce : Array Std.U8 24#usize) (aad sealed : Slice Std.U8) :
    wasm32.chacha20poly1305.XChaCha20Poly1305.open c nonce aad sealed ⦃ r =>
      OpenedVec aead_ciphers.error.Error.TooLong aead_ciphers.error.Error.Unauthentic
        (Aead.Spec.XChaCha20.aeadDecrypt (octVec key) (octVec nonce) (bytesOf aad.val)) sealed r ⦄ := by
  rw [xchacha_open_vec_eq]
  exact open_vec_of_opened _ _ sealed _ _ (fun b t => xchacha_open_spec h32 key c hk nonce aad b t)

end Chacha20Poly1305.Wasm32Aead
