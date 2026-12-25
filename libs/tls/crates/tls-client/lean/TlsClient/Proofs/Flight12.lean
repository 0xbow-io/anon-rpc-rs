import TlsClient.Proofs.Offer12
import Tls.Spec.Flight12
import TlsClient.Proofs.Io

/-!
# The TLS 1.2 client's flight

`server_hello_done` against `Tls.Spec.Tls12.clientFlight`: the empty Certificate when the server
asked for one, the ClientKeyExchange around the client's point, the extended master secret from the
session hash, the key block, and the Finished, every message absorbed by the transcript. `finished`
against `Tls.Spec.Tls12.serverFinishedOk`.
-/

open Aeneas Aeneas.Std Result
open tls_client Sha2.Spec

namespace TlsClient.Flight12P

open TlsClient.CodecP TlsClient.SuiteP TlsClient.ScheduleP TlsClient.PrfP TlsClient.Hello12P
  TlsClient.RecordP

/-! ## The suite's key block -/

/-- RFC 5288 section 3 and RFC 7905 section 2: two write keys and two fixed IVs (4 octets for
AES-GCM, 12 for ChaCha20-Poly1305), and for AES-GCM the 8 octets the client draws its explicit
nonces from. -/
def keyLength12 : tls12.CipherSuite12 → Nat
  | .EcdheEcdsaAes256GcmSha384 | .EcdheRsaAes256GcmSha384 => 2 * 32 + 2 * 4 + 8
  | .EcdheEcdsaAes128GcmSha256 | .EcdheRsaAes128GcmSha256 => 2 * 16 + 2 * 4 + 8
  | .EcdheEcdsaChaCha20Poly1305Sha256 | .EcdheRsaChaCha20Poly1305Sha256 => 2 * 32 + 2 * 12

theorem key_block_len_spec (s : tls12.CipherSuite12) :
    tls12.CipherSuite12.key_block_len s ⦃ n => n.val = keyLength12 s ⦄ := by
  cases s <;> simp [tls12.CipherSuite12.key_block_len, tls12.CipherSuite12.aead,
    suite.Aead.key_len, tls12.CipherSuite12.fixed_iv_len, tls12.CipherSuite12.explicit_nonce_len,
    tls12.GCM_SALT_LEN, tls12.EXPLICIT_NONCE_LEN, suite.IV_LEN, keyLength12] <;> step*

theorem key_length_le (s : tls12.CipherSuite12) : keyLength12 s ≤ 88 := by
  cases s <;> decide

/-- The suite's hash, as `HashAlg`. -/
def alg12 : tls12.CipherSuite12 → suite.HashAlg
  | .EcdheEcdsaAes256GcmSha384 | .EcdheRsaAes256GcmSha384 => .Sha384
  | _ => .Sha256

theorem hash_eq (s : tls12.CipherSuite12) : tls12.CipherSuite12.hash s = ok (alg12 s) := by
  cases s <;> rfl

section Derive

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}

/-- `get_mut(..n)` within the slice: the prefix, and a write-back that puts a prefix of the same
length in front of the rest. -/
theorem get_mut_to_spec {T : Type} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := n }
      ⦃ o back => ∃ out, o = some out ∧ out.val = s.val.take n.val ∧
        ∀ out' : Slice T, out'.length = n.val → (back (some out')).val = out'.val ++ s.val.drop n.val ⦄ := by
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,
    if_pos h, WP.spec_ok]
  refine ⟨_, rfl, by simp [List.slice], fun out' hl => ?_⟩
  simp only [dif_pos hl, Slice.from_val, List.setSlice!]
  simp only [Slice.length] at hl h
  simp [hl, Nat.min_eq_left h]

/-- `key_block`: RFC 5246 section 6.3's key block for the suite. -/
theorem key_block_spec12 (law : PrfLaw inst p) (b : tls12.handshake.Base P H K E D)
    (master : Array Std.U8 48#usize) :
    tls12.handshake.key_block inst p b master ⦃ r => ∃ kb, r = .Ok kb ∧ kb.suite = b.suite ∧
      bs (kb.bytes.val.take (keyLength12 b.suite)) =
        Tls.Spec.Tls12.keyBlock (specHash (alg12 b.suite)) (bs master.val) (bs b.server_random.val)
          (bs b.client_random.val) (keyLength12 b.suite) ⦄ := by
  unfold tls12.handshake.key_block
  step with key_block_len_spec as ⟨len, hlen⟩
  have h88 := key_length_le b.suite
  step with Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
  have hsl : s.length = 88 := by simp [Slice.length, hs]
  step with get_mut_to_spec s len (by omega) as ⟨o, gback, out, ho, hout, hgback⟩
  subst ho
  simp only [hash_eq, bind_ok]
  have hol : out.length = len.val := by simp [Slice.length, hout, hs]; omega
  apply WP.spec_bind (key_block_spec law (alg12 b.suite) master b.server_random b.client_random out
    (by omega))
  rintro ⟨r, out1⟩ ⟨hr, hl, hv⟩
  subst hr
  simp only [core.result.Result.is_err, uncurry_apply_pair, bind_ok, Bool.false_eq_true,
    if_false, WP.spec_ok]
  refine ⟨_, rfl, rfl, ?_⟩
  have hw := hgback out1 (by omega)
  rw [hback, Array.from_slice_val _ _ (by rw [hw]; simp [Slice.length] at hl hol ⊢; simp [hs]; omega),
    hw, ← hlen]
  rw [List.take_left' (by simp [Slice.length] at hl hol ⊢; omega), hv, hol]

end Derive

/-! ## Message bytes -/

theorem finished_message_spec (vd : Array Std.U8 12#usize) :
    tls12.handshake.finished_message vd ⦃ m =>
      bs m.val = Tls.Spec.Tls12.finishedMessage (bs vd.val) ⦄ := by
  unfold tls12.handshake.finished_message
  step with Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
  have hsl : s.val.length = 16 := by simp [hs]
  step with core.slice.Slice.split_at_mut.spec s tls12.messages.HANDSHAKE_HEADER_LEN
    (by simp [Slice.length, hsl, tls12.messages.HANDSHAKE_HEADER_LEN]) as
    ⟨hd, bd, bk, h1, h2, h3, h4, h5⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ hd
    (Array.to_slice (Array.make 4#usize [messages.handshake_type.FINISHED, 0#u8, 0#u8, 12#u8]))
    (by rw [h1]; simp [tls12.messages.HANDSHAKE_HEADER_LEN, Array.to_slice, Slice.length]) as
    ⟨hd1, hhd1⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ bd vd.to_slice
    (by rw [h2]; simp [Slice.length, hsl, tls12.messages.HANDSHAKE_HEADER_LEN]) as ⟨bd1, hbd1⟩
  subst hhd1 hbd1
  obtain ⟨hbv, hbl⟩ := h5
    (Array.to_slice (Array.make 4#usize [messages.handshake_type.FINISHED, 0#u8, 0#u8, 12#u8]))
    vd.to_slice
    (by simp [tls12.messages.HANDSHAKE_HEADER_LEN, Array.to_slice, Slice.length])
    (by simp [Slice.length, hsl, tls12.messages.HANDSHAKE_HEADER_LEN])
  rw [hback, Array.from_slice_val _ _ (by simp [hbl, Slice.length, hsl]), hbv, Array.val_to_slice,
    bs_append]
  simp only [Array.to_slice, Array.make, Slice.from_val, messages.handshake_type.FINISHED,
    Tls.Spec.Tls12.finishedMessage, Tls.Spec.Tls12.handshake, bs_size]
  congr 1
  rw [show (vd.val).length = 12 by simp]
  decide +kernel


theorem w8_val (x : Std.U8) : w8 x = UInt8.ofNat x.val := by
  unfold w8; apply UInt8.toNat_inj.mp; simp [UInt8.toNat_ofBitVec]

theorem cke_bytes (pl i2 : Std.U8) (hi2 : i2.val = pl.val + 1) (pub : List Std.U8)
    (hl : pub.length = pl.val) (hp : pl.val < 255) :
    bs ([tls12.messages.handshake_type.CLIENT_KEY_EXCHANGE, 0#u8, 0#u8, i2, pl] ++ pub) =
      Tls.Spec.Tls12.clientKeyExchange (bs pub) := by
  apply ByteArray.ext
  simp only [Tls.Spec.Tls12.clientKeyExchange, Tls.Spec.Tls12.handshake, bs,
    ByteArray.data_append, tls12.messages.handshake_type.CLIENT_KEY_EXCHANGE]
  simp [Tls.Spec.u8, Tls.Spec.u24, Tls.Spec.uintBytes, Array.range_succ, ByteArray.size, hl,
    w8_val, hi2]
  rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  simp

theorem empty_cert12 : bs (Array.to_slice tls12.handshake.EMPTY_CERTIFICATE).val =
    Tls.Spec.Tls12.emptyCertificate := by
  simp only [tls12.handshake.EMPTY_CERTIFICATE]; decide +kernel

theorem wiped_get_spec {N : Std.Usize} (w : tls12.handshake.Wiped N) (h : w.len.val ≤ N.val) :
    tls12.handshake.Wiped.get w ⦃ s => s.val = w.bytes.val.take w.len.val ⦄ := by
  unfold tls12.handshake.Wiped.get
  simp only [lift, bind_ok]
  step with PrfP.get_range_to_spec (Array.to_slice w.bytes) w.len (by simp only [Slice.length, Array.to_slice, Slice.from_val]; scalar_tac) as
    ⟨o, t, ho, ht, _htl⟩
  subst ho
  simp only [core.option.Option.unwrap_or_default, WP.spec_ok, ht, Array.val_to_slice]


/-! ## The record keys -/

/-- The suite's AEAD key length: RFC 5288 section 3 and RFC 7905 section 2. -/
def keyLen12 : tls12.CipherSuite12 → Nat
  | .EcdheEcdsaAes128GcmSha256 | .EcdheRsaAes128GcmSha256 => 16
  | _ => 32

/-- The suite's fixed IV length: RFC 5288 section 3's 4-octet salt, RFC 7905 section 2's 12-octet
IV. -/
def ivLen12 : tls12.CipherSuite12 → Nat
  | .EcdheEcdsaChaCha20Poly1305Sha256 | .EcdheRsaChaCha20Poly1305Sha256 => 12
  | _ => 4

/-- The octets the client draws its explicit nonces from: 8 for AES-GCM, none for
ChaCha20-Poly1305. -/
def nonceLen12 : tls12.CipherSuite12 → Nat
  | .EcdheEcdsaChaCha20Poly1305Sha256 | .EcdheRsaChaCha20Poly1305Sha256 => 0
  | _ => 8

theorem key_length_split (s : tls12.CipherSuite12) :
    keyLength12 s = 2 * keyLen12 s + 2 * ivLen12 s + nonceLen12 s := by
  cases s <;> rfl

theorem range_get_unwrap (s : Slice Std.U8) (a b : Std.Usize) (h : a.val ≤ b.val)
    (hb : b.val ≤ s.length) :
    (do
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
        { start := a, «end» := b }
      core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o)
      ⦃ t => bs t.val = (bs s.val).extract a.val b.val ⦄ := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [if_pos ⟨by scalar_tac, by scalar_tac⟩]
  simp only [bind_ok, core.option.Option.unwrap_or_default, WP.spec_ok, Slice.from_val]
  have hs := bs_slice s.val a.val (b.val - a.val)
  rw [Nat.add_sub_cancel' h] at hs
  exact hs

/-- The last step of each part: the range within the 88-octet block. -/
macro "part_tac" : tactic => `(tactic| (
  apply WP.spec_mono (range_get_unwrap _ _ _ (by scalar_tac)
    (by simp only [Slice.length, Array.to_slice, Slice.from_val]; scalar_tac))
  intro t ht
  rw [ht, Array.val_to_slice]
  congr 1 <;> scalar_tac))

/-- `client_write_key`. -/
theorem client_key_spec (kb : tls12.handshake.KeyBlock) :
    tls12.handshake.KeyBlock.client_key kb ⦃ t =>
      bs t.val = (bs kb.bytes.val).extract (0) (keyLen12 kb.suite) ⦄ := by
  unfold tls12.handshake.KeyBlock.client_key tls12.handshake.KeyBlock.part
  cases h : kb.suite <;>
    simp only [tls12.CipherSuite12.aead, suite.Aead.key_len, tls12.CipherSuite12.fixed_iv_len,
      tls12.CipherSuite12.explicit_nonce_len, tls12.EXPLICIT_NONCE_LEN, tls12.GCM_SALT_LEN,
      suite.IV_LEN, bind_ok, keyLen12, ivLen12, nonceLen12, lift,
      show (0#usize : Std.Usize).val = 0 from rfl] <;>
    step* <;>
    part_tac

/-- `server_write_key`. -/
theorem server_key_spec (kb : tls12.handshake.KeyBlock) :
    tls12.handshake.KeyBlock.server_key kb ⦃ t =>
      bs t.val = (bs kb.bytes.val).extract (keyLen12 kb.suite) (2 * keyLen12 kb.suite) ⦄ := by
  unfold tls12.handshake.KeyBlock.server_key tls12.handshake.KeyBlock.part
  cases h : kb.suite <;>
    simp only [tls12.CipherSuite12.aead, suite.Aead.key_len, tls12.CipherSuite12.fixed_iv_len,
      tls12.CipherSuite12.explicit_nonce_len, tls12.EXPLICIT_NONCE_LEN, tls12.GCM_SALT_LEN,
      suite.IV_LEN, bind_ok, keyLen12, ivLen12, nonceLen12, lift,
      show (1#usize : Std.Usize).val = 1 from rfl] <;>
    step* <;>
    part_tac

/-- `client_write_IV`. -/
theorem client_iv_spec (kb : tls12.handshake.KeyBlock) :
    tls12.handshake.KeyBlock.client_iv kb ⦃ t =>
      bs t.val = (bs kb.bytes.val).extract (2 * keyLen12 kb.suite) (2 * keyLen12 kb.suite + ivLen12 kb.suite) ⦄ := by
  unfold tls12.handshake.KeyBlock.client_iv tls12.handshake.KeyBlock.part
  cases h : kb.suite <;>
    simp only [tls12.CipherSuite12.aead, suite.Aead.key_len, tls12.CipherSuite12.fixed_iv_len,
      tls12.CipherSuite12.explicit_nonce_len, tls12.EXPLICIT_NONCE_LEN, tls12.GCM_SALT_LEN,
      suite.IV_LEN, bind_ok, keyLen12, ivLen12, nonceLen12, lift,
      show (2#usize : Std.Usize).val = 2 from rfl] <;>
    step* <;>
    part_tac

/-- `server_write_IV`. -/
theorem server_iv_spec (kb : tls12.handshake.KeyBlock) :
    tls12.handshake.KeyBlock.server_iv kb ⦃ t =>
      bs t.val = (bs kb.bytes.val).extract (2 * keyLen12 kb.suite + ivLen12 kb.suite) (2 * keyLen12 kb.suite + 2 * ivLen12 kb.suite) ⦄ := by
  unfold tls12.handshake.KeyBlock.server_iv tls12.handshake.KeyBlock.part
  cases h : kb.suite <;>
    simp only [tls12.CipherSuite12.aead, suite.Aead.key_len, tls12.CipherSuite12.fixed_iv_len,
      tls12.CipherSuite12.explicit_nonce_len, tls12.EXPLICIT_NONCE_LEN, tls12.GCM_SALT_LEN,
      suite.IV_LEN, bind_ok, keyLen12, ivLen12, nonceLen12, lift,
      show (3#usize : Std.Usize).val = 3 from rfl] <;>
    step* <;>
    part_tac

/-- The explicit nonce base. -/
theorem explicit_nonce_base_spec (kb : tls12.handshake.KeyBlock) :
    tls12.handshake.KeyBlock.explicit_nonce_base kb ⦃ t =>
      bs t.val = (bs kb.bytes.val).extract (2 * keyLen12 kb.suite + 2 * ivLen12 kb.suite) (2 * keyLen12 kb.suite + 2 * ivLen12 kb.suite + nonceLen12 kb.suite) ⦄ := by
  unfold tls12.handshake.KeyBlock.explicit_nonce_base tls12.handshake.KeyBlock.part
  cases h : kb.suite <;>
    simp only [tls12.CipherSuite12.aead, suite.Aead.key_len, tls12.CipherSuite12.fixed_iv_len,
      tls12.CipherSuite12.explicit_nonce_len, tls12.EXPLICIT_NONCE_LEN, tls12.GCM_SALT_LEN,
      suite.IV_LEN, bind_ok, keyLen12, ivLen12, nonceLen12, lift,
      show (4#usize : Std.Usize).val = 4 from rfl] <;>
    step* <;>
    part_tac

theorem extract_take (l : List Std.U8) (a b c : Nat) (hab : a ≤ b) (h : b ≤ c) :
    (bs l).extract a b = (bs (l.take c)).extract a b := by
  apply ByteArray.ext
  simp only [bs, ByteArray.data_extract, List.map_take]
  rw [List.extract_toArray, List.extract_toArray]
  simp only [List.extract, List.take_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

/-- The record keys of a key block whose first `keyLength12` octets are `K`: RFC 5246 section
6.3's partition of `K`. -/
theorem record_keys_spec (kb : tls12.handshake.KeyBlock) (K : ByteArray)
    (hk : bs (kb.bytes.val.take (keyLength12 kb.suite)) = K) :
    let ks := Tls.Spec.Tls12.splitKeyBlock K (keyLen12 kb.suite) (ivLen12 kb.suite)
      (nonceLen12 kb.suite)
    tls12.handshake.KeyBlock.client_key kb ⦃ t => bs t.val = ks.clientKey ⦄ ∧
    tls12.handshake.KeyBlock.server_key kb ⦃ t => bs t.val = ks.serverKey ⦄ ∧
    tls12.handshake.KeyBlock.client_iv kb ⦃ t => bs t.val = ks.clientIv ⦄ ∧
    tls12.handshake.KeyBlock.server_iv kb ⦃ t => bs t.val = ks.serverIv ⦄ ∧
    tls12.handshake.KeyBlock.explicit_nonce_base kb ⦃ t => bs t.val = ks.nonceBase ⦄ := by
  have hs := key_length_split kb.suite
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  first
    | exact WP.spec_mono (client_key_spec kb) fun t ht => by
        rw [ht, extract_take _ _ _ (keyLength12 kb.suite) (by omega) (by omega), hk]; rfl
    | exact WP.spec_mono (server_key_spec kb) fun t ht => by
        rw [ht, extract_take _ _ _ (keyLength12 kb.suite) (by omega) (by omega), hk]; rfl
    | exact WP.spec_mono (client_iv_spec kb) fun t ht => by
        rw [ht, extract_take _ _ _ (keyLength12 kb.suite) (by omega) (by omega), hk]; rfl
    | exact WP.spec_mono (server_iv_spec kb) fun t ht => by
        rw [ht, extract_take _ _ _ (keyLength12 kb.suite) (by omega) (by omega), hk]; rfl
    | exact WP.spec_mono (explicit_nonce_base_spec kb) fun t ht => by
        rw [ht, extract_take _ _ _ (keyLength12 kb.suite) (by omega) (by omega), hk]; rfl

/-! ## The transcript as raw handshake messages -/

section Transcript

variable {P H K E D : Type} {inst : provider.Provider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

theorem tupdate_spec (law : HashLaw inst p Abs) {t : transcript.Transcript H} {m : List Std.U8}
    (h : Abs t.alg m t.hash) (msg : Slice Std.U8) (hl : m.length + msg.length < 2 ^ 64) :
    transcript.Transcript.update inst.TranscriptHashInst t msg ⦃ t' =>
      t'.alg = t.alg ∧ Abs t.alg (m ++ msg.val) t'.hash ⦄ := by
  unfold transcript.Transcript.update
  step with law.update t.alg m t.hash msg h hl as ⟨h', hh⟩
  exact hh

theorem tcurrent_spec (law : HashLaw inst p Abs) {t : transcript.Transcript H} {m : List Std.U8}
    (h : Abs t.alg m t.hash) :
    transcript.Transcript.current inst.TranscriptHashInst t ⦃ d =>
      d.len.val = (specHash t.alg).L ∧ d.len.val ≤ 48 ∧
        bs (d.bytes.val.take d.len.val) = (specHash t.alg).hash (bs m) ⦄ := by
  unfold transcript.Transcript.current
  step with law.current t.alg m t.hash _ h as ⟨n, b, hn, hb⟩
  step with len_spec as ⟨i, hi⟩
  rw [(massert_ok _).mpr (show n = i from by apply UScalar.val_eq_imp; rw [hi, hn])]
  simp only [bind_ok, WP.spec_ok]
  exact ⟨hn, by rw [hn]; exact (specHash_L t.alg).1, by rw [hn, hb]⟩

end Transcript

/-! ## ServerHelloDone and the client's flight -/

section Done

variable {P H K E D : Type} {inst : prf.PrfProvider P H K E D} {p : P}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}

/-- The specification's flight for a `WaitDone` whose transcript holds `m`, on ServerHelloDone
`msg`. -/
def flightOf (s : tls12.handshake.WaitDone P H K E D) (m : List Std.U8) (msg : Slice Std.U8) :
    Tls.Spec.Tls12.Flight :=
  Tls.Spec.Tls12.clientFlight (specHash (alg12 s.base.suite)) (bs (m ++ msg.val))
    s.certificate_requested (bs (s.public.val.take s.public_len.val))
    (bs (s.pre_master.bytes.val.take s.pre_master.len.val)) (bs s.base.server_random.val)
    (bs s.base.client_random.val) (keyLength12 s.base.suite)

/-- What `server_hello_done` leaves against `flightOf`. -/
def DoneOut (Abs : suite.HashAlg → List Std.U8 → H → Prop) (s : tls12.handshake.WaitDone P H K E D)
    (m : List Std.U8) (msg : Slice Std.U8) :
    core.result.Result (tls12.handshake.State12 P H K E D × tls12.handshake.Flight) error.Error →
      Prop
  | .Ok (.WaitChangeCipherSpec w, fl) =>
    msg.length = 4 ∧
    bs fl.before_ccs.val = (flightOf s m msg).beforeCcs ∧
    bs fl.finished.val = (flightOf s m msg).finished ∧
    fl.keys.suite = s.base.suite ∧
    bs (fl.keys.bytes.val.take (keyLength12 s.base.suite)) = (flightOf s m msg).keyBlock ∧
    bs w.master.bytes.val = (flightOf s m msg).master ∧ w.master.len.val = 48 ∧
    w.group = s.group ∧ w.base = { s.base with transcript := w.base.transcript } ∧
    w.base.transcript.alg = s.base.transcript.alg ∧
    Abs w.base.transcript.alg (m ++ msg.val ++ fl.before_ccs.val ++ fl.finished.val)
      w.base.transcript.hash
  | .Err e => msg.length ≠ 4 ∧ errAlert e = some .decodeError
  | _ => False

/-- `server_hello_done`: RFC 5246 section 7.4.5's empty ServerHelloDone, then the client's flight
of `Tls.Spec.Tls12.clientFlight`. -/
theorem server_hello_done_spec (hlaw : HashLaw inst.providerProviderInst p Abs)
    (plaw : PrfLaw inst p) (s : tls12.handshake.WaitDone P H K E D) (m : List Std.U8)
    (halg : s.base.transcript.alg = alg12 s.base.suite)
    (habs : Abs s.base.transcript.alg m s.base.transcript.hash)
    (hpub : s.public_len.val ≤ 97) (hpm : s.pre_master.len.val ≤ 80) (msg : Slice Std.U8)
    (hlen : m.length + msg.length + 256 < 2 ^ 64) :
    tls12.handshake.server_hello_done inst p s msg ⦃ r => DoneOut Abs s m msg r ⦄ := by
  unfold tls12.handshake.server_hello_done
  by_cases h4 : msg.length = 4
  · have h4' : (Slice.len msg != 4#usize) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.val_eq_imp; simpa using h4
    simp only [h4', Bool.false_eq_true, ite_false]
    step with tupdate_spec hlaw habs msg (by omega) as ⟨t, hta, htm⟩
    -- The empty Certificate, when requested.
    apply WP.spec_bind (Pₘ := fun (v : alloc.vec.Vec Std.U8) =>
      bs v.val = (if s.certificate_requested then Tls.Spec.Tls12.emptyCertificate
        else ByteArray.empty) ∧ v.val.length ≤ 7)
    · split
      · simp only [lift, bind_ok]
        apply WP.spec_mono (SessionP.extend_max _ _ (by
          simp [Array.to_slice, tls12.handshake.EMPTY_CERTIFICATE]; scalar_tac))
        intro v hv
        rw [hv]
        simp only [alloc.vec.Vec.new]
        exact ⟨empty_cert12, by simp [Array.to_slice]⟩
      · simp [alloc.vec.Vec.new]
    intro bc ⟨hbc, hbcl⟩
    simp only [lift, bind_ok]
    step with PrfP.get_range_to_spec (Array.to_slice s.public) s.public_len
      (by simp only [Slice.length, Array.to_slice, Slice.from_val]; scalar_tac) as
      ⟨o, pub, ho, hpv, hpl⟩
    subst ho
    simp only [core.option.Option.ok_or, bind_ok, MessageP.branch_ok]
    step with try_from_u8_spec as ⟨r1, hr1⟩
    rcases hr1 with ⟨pl, rfl, hplv, -⟩ | ⟨e, rfl, he⟩
    swap
    · simp only [Slice.len_val] at he; scalar_tac
    step as ⟨i2, hi2⟩
    try simp only [lift, bind_ok]
    have hpl' : pl.val < 255 := by scalar_tac
    step with SessionP.extend_max bc (Array.to_slice (Array.make 5#usize
        [tls12.messages.handshake_type.CLIENT_KEY_EXCHANGE, 0#u8, 0#u8, i2, pl]))
      (by simp [Array.to_slice, Array.make]; scalar_tac) as ⟨bc1, hbc1⟩
    step with SessionP.extend_max bc1 pub
      (by rw [hbc1]; simp [Array.to_slice, Array.make]; scalar_tac) as ⟨bc2, hbc2⟩
    have hbefore : bs bc2.val = (flightOf s m msg).beforeCcs := by
      rw [hbc2, hbc1, List.append_assoc, bs_append, hbc]
      have hk : (Array.to_slice (Array.make 5#usize
          [tls12.messages.handshake_type.CLIENT_KEY_EXCHANGE, 0#u8, 0#u8, i2, pl])).val ++ pub.val =
          [tls12.messages.handshake_type.CLIENT_KEY_EXCHANGE, 0#u8, 0#u8, i2, pl] ++ pub.val := rfl
      rw [hk, cke_bytes pl i2 (by scalar_tac) pub.val (by scalar_tac) hpl', hpv]
      simp [flightOf, Tls.Spec.Tls12.clientFlight]
    have hbc2l : bc2.val.length ≤ 7 + 5 + 97 := by
      rw [hbc2, hbc1]; simp [Array.to_slice, Array.make]; scalar_tac
    have hderef : (alloc.vec.Vec.deref bc2).val = bc2.val := by simp [alloc.vec.Vec.deref]
    step with tupdate_spec hlaw (m := m ++ msg.val) (by rw [hta]; exact htm) (alloc.vec.Vec.deref bc2)
      (by simp only [Slice.length, hderef, List.length_append]; simp only [Slice.length] at hlen;
          omega) as ⟨t1, ht1a, ht1m⟩
    have ht1m' : Abs t1.alg (m ++ msg.val ++ bc2.val) t1.hash := by
      rw [ht1a, ← hderef]; exact ht1m
    rw [hash_eq, bind_ok]
    step with tcurrent_spec hlaw ht1m' as ⟨sh, hshl, hsh48, hshv⟩
    step with wiped_get_spec s.pre_master (by simpa using hpm) as ⟨pm, hpmv⟩
    step with SessionP.digest_bytes hsh48 as ⟨s5, hs5l, hs5v⟩
    have hL : sh.len.val = (specHash (alg12 s.base.suite)).L := by
      rw [hshl, ht1a, hta, halg]
    step with extended_master_secret_spec plaw (alg12 s.base.suite) pm s5 (by rw [hs5l, hL]) as
      ⟨ms, hms⟩
    step with key_block_spec12 plaw as ⟨r2, kb, hr2, hkbs, hkbv⟩
    subst hr2
    simp only [MessageP.branch_ok, bind_ok]
    step with SessionP.digest_bytes hsh48 as ⟨s6, hs6l, hs6v⟩
    step with verify_data_spec plaw (alg12 s.base.suite) ms prf.CLIENT_FINISHED "client finished"
      client_finished_bs (by simp [prf.CLIENT_FINISHED, Slice.length, Array.to_slice, Array.make])
      s6 (by rw [hs6l, hL]) as ⟨vd, hvd⟩
    step with finished_message_spec as ⟨fin, hfin⟩
    try simp only [lift, bind_ok]
    step with tupdate_spec hlaw (m := m ++ msg.val ++ bc2.val) ht1m'
      (Array.to_slice fin)
      (by simp only [Slice.length, Array.val_to_slice, List.length_append]; simp
          simp only [Slice.length] at hlen; omega) as ⟨t2, ht2a, ht2m⟩
    simp only [DoneOut]
    have hshash : bs s5.val = (flightOf s m msg).sessionHash := by
      rw [hs5v, hshv, ht1a, hta, halg, bs_append, hbefore]
      simp [flightOf, Tls.Spec.Tls12.clientFlight]
    have hmaster : bs ms.val = (flightOf s m msg).master := by
      rw [hms, hpmv, hshash]
      simp [flightOf, Tls.Spec.Tls12.clientFlight]
    refine ⟨h4, hbefore, ?_, hkbs, ?_, hmaster, by simp [prf.MASTER_SECRET_LEN], trivial, trivial,
      by rw [ht2a, ht1a, hta], ?_⟩
    · rw [hfin, hvd, show s6.val = s5.val by rw [hs6v, hs5v], hshash, hmaster]
      simp [flightOf, Tls.Spec.Tls12.clientFlight]
    · rw [hkbv, hmaster]
      simp [flightOf, Tls.Spec.Tls12.clientFlight]
    · rw [ht2a]
      simpa [Array.val_to_slice] using ht2m
  · have h4' : (Slice.len msg != 4#usize) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; apply h4; rw [← Slice.len_val, e]; rfl
    simp only [h4', ite_true, error.Error.decode, bind_ok, WP.spec_ok, DoneOut]
    exact ⟨h4, rfl⟩

/-- `finished`: the server's Finished, RFC 5246 section 7.4.9, against
`Tls.Spec.Tls12.onServerFinished` over the transcript `m` through the client's Finished. The
client connects exactly when the specification accepts. -/
theorem finished_spec12 (hlaw : HashLaw inst.providerProviderInst p Abs) (plaw : PrfLaw inst p)
    (s : tls12.handshake.WaitFinished P H K E D) (m : List Std.U8)
    (halg : s.base.transcript.alg = alg12 s.base.suite)
    (habs : Abs s.base.transcript.alg m s.base.transcript.hash) (msg : Slice Std.U8)
    (hlen : m.length + msg.length < 2 ^ 64) :
    tls12.handshake.finished inst p s msg ⦃ r =>
      Agrees (fun st (_ : Unit) => st = .Connected
          { suite := s.base.suite, group := s.group, alpn := s.base.alpn }) r
        (Tls.Spec.Tls12.onServerFinished (specHash (alg12 s.base.suite)) (bs s.master.bytes.val)
          (bs m) (bs msg.val)) ⦄ := by
  unfold tls12.handshake.finished Tls.Spec.Tls12.onServerFinished
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get, bs_size]
  by_cases h4 : 4 ≤ msg.length
  · have h4' : (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_true, bind_ok]
    rw [ensure_true' (by simpa [Slice.length] using h4), ex_ok_bind]
    have hbody : (bs msg.val).extract 4 msg.val.length = bs (msg.drop 4#usize).val := by
      rw [show (msg.drop 4#usize).val = msg.val.drop 4 by simp [Slice.drop], bs_drop, bs_size]
    rw [hbody]
    step with MessageP.decode_finished_spec (msg.drop 4#usize) prf.VERIFY_DATA_LEN as ⟨r, hd⟩
    rw [show prf.VERIFY_DATA_LEN.val = Tls.Spec.Tls12.verifyDataLength by
      simp [prf.VERIFY_DATA_LEN, Tls.Spec.Tls12.verifyDataLength]] at hd
    cases r with
    | Err e =>
      rcases hd with ⟨de, hrun, he⟩ | ⟨hn, -⟩
      · question
        rw [hrun]
        exact he
      · exact absurd hn (by simp [MessageP.None_])
    | Ok received =>
    obtain ⟨rcv, hrun, hrcv⟩ := hd
    question
    rw [hrun]
    simp only [ex_ok_bind, pure, Except.pure]
    rw [hash_eq, bind_ok]
    step with tcurrent_spec hlaw habs as ⟨d, hdl, hd48, hdb⟩
    step with SessionP.digest_bytes hd48 as ⟨th, hthl, hth⟩
    step with verify_data_spec plaw (alg12 s.base.suite) s.master.bytes prf.SERVER_FINISHED
      "server finished" server_finished_bs
      (by simp [prf.SERVER_FINISHED, Slice.length, Array.to_slice, Array.make])
      th (by rw [hthl, hdl, halg]) as ⟨vd, hvd⟩
    simp only [lift, bind_ok]
    step with ScheduleP.ct_equal_spec (Array.to_slice vd) received as ⟨b, hb⟩
    have hb' : b = Tls.Spec.Tls12.serverFinishedOk (specHash (alg12 s.base.suite))
        (bs s.master.bytes.val) (bs m) rcv := by
      rw [halg] at hdb
      have hvd' : bs vd.val = Tls.Spec.Tls12.verifyData (specHash (alg12 s.base.suite))
          (bs s.master.bytes.val) "server finished" ((specHash (alg12 s.base.suite)).hash (bs m)) := by
        rw [hvd, hth, hdb]
      rw [hb, Tls.Spec.Tls12.serverFinishedOk, ← hrcv, ← hvd', ChecksP.bytesEq_bs,
        Array.val_to_slice]
      simp only [decide_eq_decide]
      exact eq_comm
    cases b with
    | false =>
      rw [← hb']
      simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      rfl
    | true =>
      rw [← hb']
      simp only [ite_true]
      step with tupdate_spec hlaw habs msg hlen as ⟨t2, _ht2a, _ht2m⟩
      first | rfl | (simp only [WP.spec_ok]; rfl) | simp [Agrees, Tls.Spec.ensure]
  · have h4' : ¬ (4#usize : Std.Usize) ≤ Slice.length msg := by simpa using h4
    simp only [h4', ite_false, bind_ok, tls12.handshake.unexpected, error.Error.unexpected,
      WP.spec_ok]
    rw [ensure_false' (by simpa [Slice.length] using h4), ex_err_bind]
    rfl

end Done

end TlsClient.Flight12P
