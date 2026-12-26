import TlsClientFloor.Proofs.Bridge
import Chacha20Poly1305.Proofs.Aead
import AesGcm.Proofs.GcmAead

/-!
# The record AEADs

The floor's record keys are RFC 5116's AEAD_AES_128_GCM and AEAD_AES_256_GCM and RFC 8439's
AEAD_CHACHA20_POLY1305 under the key they were given, by aes-gcm's and chacha20-poly1305's
theorems: `KeyLaw` holds for `Floor<E>`.
-/

open Aeneas Aeneas.Std Result
open tls_client_floor

namespace TlsClientFloor

open Aead.Spec TlsClient TlsClient.MessageP TlsClient.CodecP TlsClient.SuiteP TlsClient.ProtectP
  TlsClient.SessionP

/-! ## The specification's algorithms on a record's lengths -/

theorem toVector_toBytes {n : Nat} (v : Vector UInt8 n) : toVector? (toBytes v) n = some v := by
  have h : (toBytes v).size = n := v.size_toArray
  unfold toVector?
  rw [dif_pos h]; rfl

theorem toBytes_size {n : Nat} (v : Vector UInt8 n) : (toBytes v).size = n := v.size_toArray

theorem slice_front (C T : ByteArray) (h : T.size = 16) :
    slice (C ++ T) 0 ((C ++ T).size - 16) = C := by
  unfold slice
  rw [ByteArray.size_append, h, Nat.add_sub_cancel]
  exact ByteArray.extract_append_eq_left rfl

theorem slice_back (C T : ByteArray) (h : T.size = 16) :
    slice (C ++ T) ((C ++ T).size - 16) (C ++ T).size = T := by
  unfold slice
  rw [ByteArray.size_append, h, Nat.add_sub_cancel]
  exact ByteArray.extract_append_eq_right rfl (by rw [h])

theorem gcm_encrypt (v : Aes.Variant) (k : Vector UInt8 (4 * v.Nk)) (N A P : ByteArray)
    (hN : N.size = 12) (hA : A.size ≤ 13) (hP : P.size ≤ 2 ^ 14 + 1) :
    (Rfc5116.gcm v).encrypt (toBytes k) N A P =
      (Gcm.encrypt (Gcm.aesCiph v k) 128 N P A).map fun x => x.1 ++ x.2 := by
  unfold Rfc5116.Algorithm.encrypt
  rw [if_neg (by simp only [Rfc5116.gcm, toBytes_size]; omega)]
  simp only [Rfc5116.gcm, toVector_toBytes, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  cases Gcm.encrypt (Gcm.aesCiph v k) 128 N P A <;> rfl

theorem gcm_decrypt (v : Aes.Variant) (k : Vector UInt8 (4 * v.Nk)) (N A C T : ByteArray)
    (hN : N.size = 12) (hA : A.size ≤ 13) (hC : C.size ≤ 2 ^ 14 + 256) (hT : T.size = 16) :
    (Rfc5116.gcm v).decrypt (toBytes k) N A (C ++ T) =
      Gcm.decrypt (Gcm.aesCiph v k) 128 N C A T := by
  unfold Rfc5116.Algorithm.decrypt
  rw [if_neg (by simp only [Rfc5116.gcm, toBytes_size, ByteArray.size_append]; omega)]
  simp only [Rfc5116.gcm, toVector_toBytes, Option.bind_eq_bind, Option.bind_some,
    slice_front _ _ hT, slice_back _ _ hT]

theorem chacha_encrypt (k : Vector UInt8 32) (n : Vector UInt8 12) (A P : ByteArray)
    (hA : A.size ≤ 13) (hP : P.size ≤ 2 ^ 14 + 1) :
    Rfc5116.chacha20Poly1305.encrypt (toBytes k) (toBytes n) A P =
      (ChaCha20Poly1305.encrypt k n A P).map fun x => x.1 ++ toBytes x.2 := by
  unfold Rfc5116.Algorithm.encrypt
  rw [if_neg (by simp only [Rfc5116.chacha20Poly1305, toBytes_size, ChaCha20Poly1305.pMax,
    ChaCha20Poly1305.aMax]; omega)]
  simp only [Rfc5116.chacha20Poly1305, toVector_toBytes, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  cases ChaCha20Poly1305.encrypt k n A P <;> rfl

theorem chacha_decrypt (k : Vector UInt8 32) (n : Vector UInt8 12) (A C : ByteArray)
    (t : Vector UInt8 16) (hA : A.size ≤ 13) (hC : C.size ≤ 2 ^ 14 + 256) :
    Rfc5116.chacha20Poly1305.decrypt (toBytes k) (toBytes n) A (C ++ toBytes t) =
      ChaCha20Poly1305.decrypt k n A C t := by
  have hT := toBytes_size t
  unfold Rfc5116.Algorithm.decrypt
  rw [if_neg (by simp only [Rfc5116.chacha20Poly1305, toBytes_size, ChaCha20Poly1305.pMax,
    ChaCha20Poly1305.aMax, ByteArray.size_append]; omega)]
  simp only [Rfc5116.chacha20Poly1305, toVector_toBytes, Option.bind_eq_bind, Option.bind_some,
    slice_front _ _ hT, slice_back _ _ hT]

theorem gcm_decrypt_size {ciph : Gcm.Block → Gcm.Block} {t : Nat} {IV C A T P : ByteArray}
    (h : Gcm.decrypt ciph t IV C A T = some P) : P.size = C.size := by
  unfold Gcm.decrypt at h
  simp only [Option.bind_eq_bind, Option.pure_def] at h
  split at h
  · simp at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨J, -, S, -, h1⟩ := h
    split at h1
    · cases h1; exact AesGcm.GcmForms.gctr_size _ _ _
    · cases h1

theorem chacha_decrypt_size {k : Vector UInt8 32} {n : Vector UInt8 12} {A C P : ByteArray}
    {t : Vector UInt8 16} (h : ChaCha20Poly1305.decrypt k n A C t = some P) : P.size = C.size := by
  by_cases hl : ChaCha20Poly1305.pMax < C.size ∨ ChaCha20Poly1305.aMax < A.size
  · unfold ChaCha20Poly1305.decrypt at h
    rw [if_pos hl] at h; cases h
  · rw [Chacha20Poly1305.Aead.decrypt_eq k n A C t (fun h => hl (.inl h)) (fun h => hl (.inr h))] at h
    split at h
    · exact Chacha20Poly1305.Aead.chacha_encrypt_size _ _ _ _ _ h
    · cases h

/-! ## What each cipher gives -/

/-- A cipher's sealing of `buf` is `E`: the ciphertext in place and the tag, or an error. -/
def Seals {ε : Type} (E : Option ByteArray) (buf : Slice Std.U8)
    (r : core.result.Result (Array Std.U8 16#usize) ε × Slice Std.U8) : Prop :=
  r.2.length = buf.length ∧ match r.1 with
    | .Ok t => E = some (bs r.2.val ++ bs t.val)
    | .Err _ => E = none

/-- A cipher's opening of `buf` is `D`: the plaintext in place, or an error. -/
def Opens {ε : Type} (D : Option ByteArray) (buf : Slice Std.U8)
    (r : core.result.Result Unit ε × Slice Std.U8) : Prop :=
  r.2.length = buf.length ∧ match r.1 with
    | .Ok _ => D = some (bs r.2.val)
    | .Err _ => D = none

theorem seals_gcm {v : Aes.Variant} {k : Vector UInt8 (4 * v.Nk)} {n : Array Std.U8 12#usize}
    {aad buf : Slice Std.U8} {ε : Type} {a b : ε}
    {r : core.result.Result (Array Std.U8 16#usize) ε × Slice Std.U8}
    (hA : aad.length ≤ 13) (hP : buf.length ≤ 2 ^ 14 + 1)
    (h : AesGcm.GcmForms.Sealed a b (Gcm.encrypt (Gcm.aesCiph v k) 128 (bs n.val) (bs buf.val)
      (bs aad.val)) buf r) :
    Seals ((Rfc5116.gcm v).encrypt (toBytes k) (bs n.val) (bs aad.val) (bs buf.val)) buf r := by
  rw [gcm_encrypt v k _ _ _ (by simp) (by simpa using hA) (by simpa using hP)]
  obtain ⟨r, o⟩ := r
  cases he : Gcm.encrypt (Gcm.aesCiph v k) 128 (bs n.val) (bs buf.val) (bs aad.val) with
  | none =>
    rw [he] at h
    obtain ⟨rfl, h⟩ := h
    have h : o = buf := h
    subst h
    exact ⟨rfl, rfl⟩
  | some x =>
    obtain ⟨C, T⟩ := x
    rw [he] at h
    obtain ⟨t, rfl, h1, h2⟩ := h
    have hs := AesGcm.GcmForms.encrypt_size _ _ _ _ _ _ _ he
    have h1 : bs o.val = C := h1
    have h2 : bs t.val = T := h2
    refine ⟨?_, ?_⟩
    · rw [← h1] at hs; simpa using hs
    · simp only [Option.map_some, h1, h2]

theorem opens_gcm {v : Aes.Variant} {k : Vector UInt8 (4 * v.Nk)} {n : Array Std.U8 12#usize}
    {aad buf : Slice Std.U8} {tag : Array Std.U8 16#usize} {ε : Type} {a b c : ε}
    {r : core.result.Result Unit ε × Slice Std.U8}
    (hA : aad.length ≤ 13) (hP : buf.length ≤ 2 ^ 14 + 256)
    (h : AesGcm.GcmForms.Opened a b c (Gcm.decrypt (Gcm.aesCiph v k) 128 (bs n.val) (bs
      buf.val)
      (bs aad.val) (bs tag.val)) aad buf r) :
    Opens ((Rfc5116.gcm v).decrypt (toBytes k) (bs n.val) (bs aad.val) (bs buf.val ++ bs tag.val))
      buf r := by
  rw [gcm_decrypt v k _ _ _ _ (by simp) (by simpa using hA) (by simpa using hP) (by simp)]
  obtain ⟨r, o⟩ := r
  cases he : Gcm.decrypt (Gcm.aesCiph v k) 128 (bs n.val) (bs buf.val) (bs aad.val) (bs tag.val)
    with
  | none =>
    rw [he] at h
    unfold AesGcm.GcmForms.Opened at h
    split at h
    · rename_i h1; cases h1
    · split at h
      · obtain ⟨rfl, h2⟩ := h
        exact ⟨by simp only at h2; simp [Slice.length, h2], rfl⟩
      · obtain ⟨rfl, h⟩ := h
        have h : o = buf := h
        subst h
        exact ⟨rfl, rfl⟩
  | some x =>
    rw [he] at h
    obtain ⟨rfl, h1⟩ := h
    have h1 : bs o.val = x := h1
    have hs := gcm_decrypt_size he
    refine ⟨?_, ?_⟩
    · rw [← h1] at hs; simpa using hs
    · simp only [h1]

theorem seals_chacha {k : Vector UInt8 32} {n : Vector UInt8 12} {aad buf : Slice Std.U8}
    {ε : Type} {a : ε} {r : core.result.Result (Array Std.U8 16#usize) ε × Slice Std.U8}
    (hA : aad.length ≤ 13) (hP : buf.length ≤ 2 ^ 14 + 1)
    (h : Chacha20Poly1305.Aead.Sealed a (ChaCha20Poly1305.encrypt k n (bs aad.val) (bs buf.val)) buf r) :
    Seals (Rfc5116.chacha20Poly1305.encrypt (toBytes k) (toBytes n) (bs aad.val) (bs buf.val))
      buf r := by
  rw [chacha_encrypt k n _ _ (by simpa using hA) (by simpa using hP)]
  obtain ⟨r, o⟩ := r
  cases hc : ChaCha20Poly1305.encrypt k n (bs aad.val) (bs buf.val) with
  | none =>
    rw [hc] at h
    obtain ⟨rfl, h⟩ := h
    have h : o = buf := h
    subst h
    exact ⟨rfl, rfl⟩
  | some x =>
    obtain ⟨C, T⟩ := x
    rw [hc] at h
    obtain ⟨t, rfl, h1, h2⟩ := h
    have hs := Chacha20Poly1305.Aead.aead_encrypt_size _ _ _ _ _ _ hc
    have h1 : bs o.val = C := h1
    have h2 : toBytes T = bs t.val := Chacha20Poly1305.Aead.toBytes_tag t T h2
    refine ⟨?_, ?_⟩
    · rw [← h1] at hs; simpa using hs
    · simp only [Option.map_some, h1, h2]

theorem opens_chacha {k : Vector UInt8 32} {n : Vector UInt8 12} {aad buf : Slice Std.U8}
    {t : Vector UInt8 16} {ε : Type} {a b : ε} {r : core.result.Result Unit ε × Slice Std.U8}
    (hA : aad.length ≤ 13) (hP : buf.length ≤ 2 ^ 14 + 256)
    (h : Chacha20Poly1305.Aead.Opened a b (ChaCha20Poly1305.decrypt k n (bs aad.val) (bs buf.val) t)
      buf r) :
    Opens (Rfc5116.chacha20Poly1305.decrypt (toBytes k) (toBytes n) (bs aad.val)
      (bs buf.val ++ toBytes t)) buf r := by
  rw [chacha_decrypt k n _ _ t (by simpa using hA) (by simpa using hP)]
  obtain ⟨r, o⟩ := r
  cases hc : ChaCha20Poly1305.decrypt k n (bs aad.val) (bs buf.val) t with
  | none =>
    rw [hc] at h
    unfold Chacha20Poly1305.Aead.Opened at h
    simp only at h
    split at h
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, h2⟩ := h
      exact ⟨by simp [Slice.length, h2], rfl⟩
  | some x =>
    rw [hc] at h
    obtain ⟨rfl, h1⟩ := h
    have h1 : bs o.val = x := h1
    have hs := chacha_decrypt_size hc
    refine ⟨?_, ?_⟩
    · rw [← h1] at hs; simpa using hs
    · simp only [h1]

/-- The cipher's own `seal_in_place_detached`. -/
def sealOf (k : record.Key) (n : Array Std.U8 12#usize) (aad buf : Slice Std.U8) :
    Result (core.result.Result (Array Std.U8 16#usize) _root_.aead_ciphers.error.Error ×
      Slice Std.U8) :=
  match k with
  | .Aes128Gcm k => aes_gcm.gcm.Aes128Gcm.seal_in_place_detached k n aad buf
  | .Aes256Gcm k => aes_gcm.gcm.Aes256Gcm.seal_in_place_detached k n aad buf
  | .ChaCha20Poly1305 k =>
    chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.seal_in_place_detached k n aad buf

/-- The cipher's own `open_in_place_detached`. -/
def openOf (k : record.Key) (n : Array Std.U8 12#usize) (aad buf : Slice Std.U8)
    (tag : Array Std.U8 16#usize) :
    Result (core.result.Result Unit _root_.aead_ciphers.error.Error × Slice Std.U8) :=
  match k with
  | .Aes128Gcm k => aes_gcm.gcm.Aes128Gcm.open_in_place_detached k n aad buf tag
  | .Aes256Gcm k => aes_gcm.gcm.Aes256Gcm.open_in_place_detached k n aad buf tag
  | .ChaCha20Poly1305 k =>
    chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.open_in_place_detached k n aad buf tag

/-- Each record key computes its suite's AEAD on the lengths of a TLS 1.3 or a TLS 1.2 record. -/
structure Ciphers (s : Tls.Spec.CipherSuite) (key : ByteArray) (k : record.Key) : Prop where
  seals : ∀ (n : Array Std.U8 12#usize) (aad buf : Slice Std.U8), aad.length ≤ 13 →
    buf.length ≤ 2 ^ 14 + 1 → sealOf k n aad buf ⦃ r =>
      Seals (s.aead.encrypt key (bs n.val) (bs aad.val) (bs buf.val)) buf r ⦄
  opens : ∀ (n : Array Std.U8 12#usize) (aad buf : Slice Std.U8) (tag : Array Std.U8 16#usize),
    aad.length ≤ 13 → buf.length ≤ 2 ^ 14 + 256 → openOf k n aad buf tag ⦃ r =>
      Opens (s.aead.decrypt key (bs n.val) (bs aad.val) (bs buf.val ++ bs tag.val)) buf r ⦄

theorem aes128_ciphers (key : Array Std.U8 16#usize) :
    aes_gcm.gcm.Aes128Gcm.new key ⦃ g =>
      Ciphers .aes128GcmSha256 (bs key.val) (.Aes128Gcm g) ⦄ := by
  apply WP.spec_mono (AesGcm.GcmAead.aes128_new_spec key)
  intro g hg
  constructor
  · intro n aad buf hA hP
    apply WP.spec_mono (AesGcm.GcmAead.aes128_seal_spec g 10 _ hg n aad buf)
    intro r hr
    exact seals_gcm (v := Aes.aes128) (k := AesGcm.GcmForms.key128 key) hA hP hr
  · intro n aad buf tag hA hP
    apply WP.spec_mono (AesGcm.GcmAead.aes128_open_spec g 10 _ hg n aad buf tag)
    intro r hr
    exact opens_gcm (v := Aes.aes128) (k := AesGcm.GcmForms.key128 key) hA hP hr

theorem aes256_ciphers (key : Array Std.U8 32#usize) :
    aes_gcm.gcm.Aes256Gcm.new key ⦃ g =>
      Ciphers .aes256GcmSha384 (bs key.val) (.Aes256Gcm g) ⦄ := by
  apply WP.spec_mono (AesGcm.GcmAead.aes256_new_spec key)
  intro g hg
  constructor
  · intro n aad buf hA hP
    apply WP.spec_mono (AesGcm.GcmAead.aes256_seal_spec g 14 _ hg n aad buf)
    intro r hr
    exact seals_gcm (v := Aes.aes256) (k := AesGcm.GcmForms.key256 key) hA hP hr
  · intro n aad buf tag hA hP
    apply WP.spec_mono (AesGcm.GcmAead.aes256_open_spec g 14 _ hg n aad buf tag)
    intro r hr
    exact opens_gcm (v := Aes.aes256) (k := AesGcm.GcmForms.key256 key) hA hP hr

theorem chacha_ciphers (key : Array Std.U8 32#usize) :
    chacha20_poly1305.chacha20poly1305.ChaCha20Poly1305.new key ⦃ g =>
      Ciphers .chacha20Poly1305Sha256 (bs key.val) (.ChaCha20Poly1305 g) ⦄ := by
  apply WP.spec_mono (Chacha20Poly1305.Aead.chacha_new_spec key)
  intro g hg
  constructor
  · intro n aad buf hA hP
    apply WP.spec_mono (Chacha20Poly1305.Aead.chacha_seal_spec key g hg n aad buf)
    intro r hr
    exact seals_chacha (k := Chacha20Poly1305.Encrypt.octVec key) (n := Chacha20Poly1305.Encrypt.octVec n)
      (a := aead_ciphers.error.Error.TooLong) hA hP hr
  · intro n aad buf tag hA hP
    apply WP.spec_mono (Chacha20Poly1305.Aead.chacha_open_spec key g hg n aad buf tag)
    intro r hr
    exact opens_chacha (k := Chacha20Poly1305.Encrypt.octVec key) (n := Chacha20Poly1305.Encrypt.octVec n)
      (t := Chacha20Poly1305.Aead.tagVec tag) (a := aead_ciphers.error.Error.TooLong)
      (b := aead_ciphers.error.Error.Unauthentic) hA hP hr

/-! ## `seal` and `open` -/

/-- The record key `k` computes `alg` under `key` on the lengths of a TLS 1.3 or a TLS 1.2 record:
at most 13 octets of additional data, and the plaintext of one record. -/
structure KeyRepAt {K : Type} (I : _root_.tls_client.provider.RecordKey K)
    (alg : Rfc5116.Algorithm) (key : ByteArray) (k : K) : Prop where
  seals : ∀ n aad buf tag, aad.length ≤ 13 → buf.length ≤ 2 ^ 14 + 1 →
    I.«seal» k n aad buf tag ⦃ x => x.2.1.length = buf.length ∧ match x.1 with
      | .Ok _ => alg.encrypt key (bs n.val) (bs aad.val) (bs buf.val) =
          some (bs x.2.1.val ++ bs x.2.2.val)
      | .Err _ => alg.encrypt key (bs n.val) (bs aad.val) (bs buf.val) = none ⦄
  opens : ∀ n aad buf, aad.length ≤ 13 → 16 ≤ buf.length → buf.length ≤ 2 ^ 14 + 256 →
    I.«open» k n aad buf ⦃ x => x.2.length = buf.length ∧ match x.1 with
      | .Ok _ => alg.decrypt key (bs n.val) (bs aad.val) (bs buf.val) =
          some (bs (x.2.val.take (buf.length - 16)))
      | .Err _ => alg.decrypt key (bs n.val) (bs aad.val) (bs buf.val) = none ⦄

theorem keyRepAt {E : Type} (e : Entropy E) {s : Tls.Spec.CipherSuite} {key : ByteArray}
    {k : record.Key} (h : Ciphers s key k) : KeyRepAt (floor e).RecordKeyInst s.aead key k where
  seals n aad buf tag hA hP := by
    change record.Key.Insts.Tls_clientProviderRecordKey.seal k n aad buf tag ⦃ _ ⦄
    have hs := h.seals n aad buf hA hP
    unfold record.Key.Insts.Tls_clientProviderRecordKey.seal
    cases k <;> simp only at hs ⊢ <;>
    · simp only [Aeneas.Std.bind_assoc, bind_tc_ok, bind_ok, uncurry_apply_pair]
      apply WP.spec_bind hs
      rintro ⟨r, o⟩ ⟨h1, h2⟩
      simp only at h1 h2
      cases r with
      | Ok t =>
        simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_ok, branch_ok, WP.spec_ok]
        exact ⟨h1, h2⟩
      | Err x =>
        simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_err,
          record.RecordKeyKey.seal.closure.Insts.CoreOpsFunctionFnOnceTupleErrorProviderError.call_once,
          branch_err, residual_err, WP.spec_ok]
        exact ⟨h1, h2⟩
  opens n aad buf hA h16 hP := by
    change record.Key.Insts.Tls_clientProviderRecordKey.open k n aad buf ⦃ _ ⦄
    unfold record.Key.Insts.Tls_clientProviderRecordKey.open
      tls_client_floor.tls_client.suite.TAG_LEN
    have hc := Usize.checked_sub_bv_spec (Slice.len buf) 16#usize
    cases hsub : Usize.checked_sub (Slice.len buf) 16#usize with
    | none => rw [hsub] at hc; simp at hc; simp [Slice.length] at h16; omega
    | some body =>
      rw [hsub] at hc
      have hbody : body.val = buf.length - 16 := by
        obtain ⟨-, hc, -⟩ := hc; simpa using hc
      simp only [lift, bind_tc_ok, bind_ok, uncurry_apply_pair, hsub, core.option.Option.ok_or,
        branch_ok]
      apply WP.spec_bind (core.slice.Slice.split_at_mut.spec buf body (by omega))
      rintro ⟨⟨b, t⟩, back⟩ ⟨h1, h2, h3, h4, h5⟩
      simp only at h1 h2 h3 h4 h5
      have htl : t.len = 16#usize := by scalar_tac
      simp only [core.array.TryFromSharedArraySlice.try_from, htl, ↓reduceDIte, bind_tc_ok, bind_ok,
        uncurry_apply_pair, map_err_ok,
        branch_ok]
      generalize htag : Array.from (n := 16#usize) t.val _ = tag
      have htv : tag.val = t.val := by rw [← htag]; simp
      have hs := h.opens n aad b tag hA (by omega)
      have hjoin : bs b.val ++ bs tag.val = bs buf.val := by
        rw [← bs_append, htv, h3, h4, List.take_append_drop]
      rw [hjoin] at hs
      cases k <;> simp only at hs ⊢ <;>
      · simp only [Aeneas.Std.bind_assoc, bind_tc_ok, bind_ok, uncurry_apply_pair]
        apply WP.spec_bind hs
        rintro ⟨r, o⟩ ⟨k1, k2⟩
        simp only at k1 k2
        obtain ⟨m1, m2⟩ := h5 o t (by omega) (by omega)
        have m3 : (back (o, t)).val.take (buf.length - 16) = o.val := by
          rw [m1, ← hbody, ← h1, ← k1, Slice.length, List.take_left]
        cases r with
        | Ok u =>
          simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_ok, WP.spec_ok]
          exact ⟨m2, by rw [m3]; exact k2⟩
        | Err x =>
          simp only [bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_err,
            record.RecordKeyKey.open.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorProviderError.call_once,
            WP.spec_ok]
          exact ⟨m2, k2⟩

theorem keyRep {E : Type} (e : Entropy E) {s : Tls.Spec.CipherSuite} {key : ByteArray}
    {k : record.Key} (h : Ciphers s key k) : KeyRep (floor e).RecordKeyInst s key k where
  seals n aad buf tag hA hP := (keyRepAt e h).seals n aad buf tag (by omega) hP
  opens n aad buf hA h16 hP := (keyRepAt e h).opens n aad buf (by omega) h16 hP

theorem array_spec (N : Std.Usize) (key : Slice Std.U8) (h : key.length = N.val) :
    record.array N key ⦃ r => ∃ a : Array Std.U8 N, r = .Ok a ∧ a.val = key.val ⦄ := by
  unfold record.array core.array.TryFromSharedArraySlice.try_from
  have hl : key.len = N := by scalar_tac
  simp only [hl, ↓reduceDIte, bind_tc_ok, bind_ok, uncurry_apply_pair, map_err_ok, WP.spec_ok]
  exact ⟨_, rfl, by simp⟩

theorem key_law {E : Type} (e : Entropy E) (p : Floor E) : KeyLaw (floor e) p where
  key cs a key ha hk := by
    change record.Key.new a key ⦃ _ ⦄
    have done : ∀ {s : Tls.Spec.CipherSuite} {x : ByteArray} {k : record.Key}, Ciphers s x k →
        ∀ y : ByteArray, x = y → ∀ j, (core.result.Result.Ok k : core.result.Result record.Key Unit)
          =
          .Ok j → KeyRep (floor e).RecordKeyInst s y j := by
      intro s x k h y hy j hj
      cases hj; subst hy; exact keyRep e h
    cases cs <;> obtain rfl := Result.ok_injective ha <;> unfold record.Key.new <;> simp only
    · step with array_spec 16#usize key hk as ⟨r, a, hr, ha⟩
      subst hr
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step with aes128_ciphers a as ⟨g, hg⟩
      exact done hg _ (by rw [ha])
    · step with array_spec 32#usize key hk as ⟨r, a, hr, ha⟩
      subst hr
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step with aes256_ciphers a as ⟨g, hg⟩
      exact done hg _ (by rw [ha])
    · step with array_spec 32#usize key hk as ⟨r, a, hr, ha⟩
      subst hr
      simp only [branch_ok, bind_tc_ok, bind_ok, uncurry_apply_pair]
      step with chacha_ciphers a as ⟨g, hg⟩
      exact done hg _ (by rw [ha])

end TlsClientFloor
