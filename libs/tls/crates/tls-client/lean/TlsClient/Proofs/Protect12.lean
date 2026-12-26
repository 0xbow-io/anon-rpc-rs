import TlsClient.Proofs.Protect
import TlsClient.Proofs.Flight12
import Tls.Spec.Record12

/-!
# TLS 1.2 record protection (RFC 5246 section 6.2.3.3, RFC 5288, RFC 7905)

`Protection12::new`, `seal` and `open` against `Tls.Spec.Tls12.protectRecord12` and
`Tls.Spec.Tls12.deprotectRecord12`, for any provider whose record key computes the AEAD.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.Protect12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ProtectP
open Tls.Spec.Tls12 (RecordAead)

/-! ## The AEAD and what a record key computes -/

/-- The record protection of each AEAD. -/
def specAead : suite.Aead → RecordAead
  | .Aes128Gcm => .aes128Gcm
  | .Aes256Gcm => .aes256Gcm
  | .ChaCha20Poly1305 => .chaCha20Poly1305

/-- The suite's record protection: RFC 5288 section 3 (AES-GCM) and RFC 7905 section 2. -/
def aead12 (cs : tls12.CipherSuite12) : RecordAead := specAead (match cs with
  | .EcdheEcdsaAes256GcmSha384 | .EcdheRsaAes256GcmSha384 => .Aes256Gcm
  | .EcdheEcdsaAes128GcmSha256 | .EcdheRsaAes128GcmSha256 => .Aes128Gcm
  | _ => .ChaCha20Poly1305)

theorem aead_eq (cs : tls12.CipherSuite12) :
    ∃ a, tls12.CipherSuite12.aead cs = ok a ∧ specAead a = aead12 cs := by
  cases cs <;> exact ⟨_, rfl, rfl⟩

theorem tag_len (a : RecordAead) : a.aead.tagLen = 16 := by cases a <;> rfl

/-- The record key `k` computes the AEAD of `a` under `key` (RFC 5246 section 6.2.3.3's
`AEADEncrypt` and `AEADDecrypt`), for the lengths a TLS 1.2 record has: 13 octets of additional
data and at most 2^14 octets of plaintext. -/
structure KeyRep12 {K : Type} (I : provider.RecordKey K) (a : RecordAead) (key : ByteArray)
    (k : K) : Prop where
  seals : ∀ n aad buf tag, aad.length = 13 → buf.length ≤ 2 ^ 14 →
    I.«seal» k n aad buf tag ⦃ x => x.2.1.length = buf.length ∧ match x.1 with
      | .Ok _ => a.aead.encrypt key (bs n.val) (bs aad.val) (bs buf.val) =
          some (bs x.2.1.val ++ bs x.2.2.val)
      | .Err _ => a.aead.encrypt key (bs n.val) (bs aad.val) (bs buf.val) = none ⦄
  opens : ∀ n aad buf, aad.length = 13 → 16 ≤ buf.length → buf.length ≤ 2 ^ 14 + 16 →
    I.«open» k n aad buf ⦃ x => x.2.length = buf.length ∧ match x.1 with
      | .Ok _ => a.aead.decrypt key (bs n.val) (bs aad.val) (bs buf.val) =
          some (bs (x.2.val.take (buf.length - 16)))
      | .Err _ => a.aead.decrypt key (bs n.val) (bs aad.val) (bs buf.val) = none ⦄

/-- The provider's `record_key` computes the AEAD under the key it was given, as a TLS 1.2 record
uses it. -/
structure KeyLaw12 {P H K E D : Type} (inst : provider.Provider P H K E D) (p : P) : Prop where
  key : ∀ a (key : Slice Std.U8), key.length = (specAead a).aead.kLen →
    inst.record_key p a key ⦃ r => ∀ k, r = .Ok k →
      KeyRep12 inst.RecordKeyInst (specAead a) (bs key.val) k ⦄

/-- `p` protects one direction under `key` and the fixed IV `iv`; its nonce octets past the fixed
IV are `base`; `seq` is the next record's sequence number, `2^64` once the last has been used. -/
structure ProtRep12 {K : Type} (I : provider.RecordKey K) (a : RecordAead)
    (key iv base : ByteArray) (seq : Nat) (p : tls12.record.Protection12 K) : Prop where
  rep : KeyRep12 I a key p.key
  ivEq : bs p.iv.val = iv ++ base
  ivLen : iv.size = a.fixedIvLength
  baseLen : base.size = a.recordIvLength
  explicit : p.explicit = decide (a.recordIvLength = 8)
  seq : seq = if p.exhausted then 2 ^ 64 else p.seq.val

theorem record_iv (a : RecordAead) : a.recordIvLength = 8 ∨ a.recordIvLength = 0 := by
  cases a <;> simp [RecordAead.recordIvLength]

theorem iv_sum (a : RecordAead) : a.fixedIvLength + a.recordIvLength = 12 := by
  cases a <;> rfl

theorem explicit_len_spec {K : Type} {I : provider.RecordKey K} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} {p : tls12.record.Protection12 K}
    (h : ProtRep12 I a key iv base seq p) :
    tls12.record.Protection12.explicit_len I p ⦃ n => n.val = a.recordIvLength ⦄ := by
  unfold tls12.record.Protection12.explicit_len
  rw [h.explicit]
  rcases record_iv a with e | e <;> simp [e, tls12.EXPLICIT_NONCE_LEN]

/-! ## The additional data and the sequence number -/

theorem be8 (seq : Std.U64) :
    bs (core.num.U64.to_be_bytes seq).val = Tls.Spec.uintBytes 8 seq.val := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [bs, List.toList_toArray]
  have hl : (core.num.U64.to_be_bytes seq).val.length = 8 := by simp
  apply List.ext_getElem
  · simp [Tls.Spec.uintBytes]
  · intro k h1 h2
    have hk : k < 8 := by simpa using h1
    simp only [List.getElem_map, Tls.Spec.uintBytes, Array.toList_map, Array.toList_range,
      List.getElem_range]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    have hb := be_byte seq k hk
    have e : (core.num.U64.to_be_bytes seq).val[k] =
        (seq.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8))[k]! := by
      rw [getElem!_pos _ _ (by simpa [core.num.U64.to_be_bytes] using hk)]
      simp [core.num.U64.to_be_bytes]
    rw [e, hb]

theorem header_eq (t : Std.U8) (v len : Std.U16) {a : Array Std.U8 5#usize}
    (h : bs a.val ++ Tls.Spec.zeros len.val =
      Tls.Spec.encodeRecord t.val v.val (Tls.Spec.zeros len.val)) :
    bs a.val = Tls.Spec.u8 t.val ++ Tls.Spec.u16 v.val ++ Tls.Spec.u16 len.val := by
  have hz : (Tls.Spec.zeros len.val).size = len.val := by
    simp [Tls.Spec.zeros, ByteArray.size]
  rw [Tls.Spec.encodeRecord, hz] at h
  exact append_cancel h

/-- `additional_data`: RFC 5246 section 6.2.3.3's `seq_num + type + version + length`. -/
theorem additional_data_spec (seq : Std.U64) (t : Std.U8) (v : Std.U16) (len : Std.Usize)
    (hl : len.val ≤ 2 ^ 14) :
    tls12.record.additional_data seq t v len ⦃ a =>
      bs a.val = Tls.Spec.Tls12.additionalData seq.val t.val v.val len.val ⦄ := by
  unfold tls12.record.additional_data
  step with max_plaintext_spec as ⟨m, hm⟩
  rw [(massert_ok _).mpr (show len ≤ m from by scalar_tac)]
  simp only [bind_ok]
  step with Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
  have hsl : s.val.length = 13 := by simp [hs]
  step with core.slice.Slice.split_at_mut.spec s 8#usize (by simp [Slice.length, hsl]) as
    ⟨s1, rest, bk, h1, h2, h3, h4, h5⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ s1
    (Array.to_slice (core.num.U64.to_be_bytes seq))
    (by rw [h1]; simp [Array.to_slice, Slice.length]) as ⟨s3, hs3⟩
  step with try_from_u16_spec len as ⟨r, hr⟩
  obtain ⟨l16, rfl, hl16, _⟩ | ⟨e, rfl, he⟩ := hr
  swap
  · exfalso; omega
  simp only [core.result.Result.unwrap_or, bind_ok]
  step with header_bytes_spec { content_type := t, version := v, len := l16 }
    (Tls.Spec.zeros l16.val) (by simp [Tls.Spec.zeros, ByteArray.size]) as ⟨a1, ha1⟩
  have hb := header_eq t v l16 ha1
  step with core.slice.Slice.copy_from_slice.step_spec _ rest (Array.to_slice a1)
    (by rw [h2]; simp [Array.to_slice, Slice.length, hsl]) as ⟨rest1, hr1⟩
  subst hs3 hr1
  obtain ⟨hbv, hbl⟩ := h5 (Array.to_slice (core.num.U64.to_be_bytes seq)) (Array.to_slice a1)
    (by simp [Array.to_slice, Slice.length]) (by simp [Array.to_slice, Slice.length, hsl])
  rw [hback, Array.from_slice_val _ _ (by simp [hbl, Slice.length, hsl]), hbv, Array.val_to_slice,
    Array.val_to_slice, bs_append, be8, hb, hl16]
  simp only [Tls.Spec.Tls12.additionalData, ByteArray.append_assoc]

/-- `next_sequence`: section 6.1's sequence number, which then advances; the record numbered
2^64 - 1 is the key's last, and every call after it returns nothing. -/
theorem next_sequence_spec {K : Type} {I : provider.RecordKey K} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} {p : tls12.record.Protection12 K}
    (h : ProtRep12 I a key iv base seq p) :
    tls12.record.Protection12.next_sequence I p ⦃ r => match r.1 with
      | some n => seq ≤ Tls.Spec.Tls12.maxSequenceNumber12 ∧ n.val = seq ∧
        ProtRep12 I a key iv base (seq + 1) r.2 ∧ r.2.iv = p.iv ∧ r.2.key = p.key
      | none => Tls.Spec.Tls12.maxSequenceNumber12 < seq ∧ r.2 = p ⦄ := by
  have hm : Tls.Spec.Tls12.maxSequenceNumber12 = 2 ^ 64 - 1 := rfl
  have hmax : record.MAX_SEQUENCE.val = 2 ^ 64 - 1 := by
    simp [record.MAX_SEQUENCE, U64.rMax]
  have := seq_lt p.seq
  unfold tls12.record.Protection12.next_sequence
  split
  · rename_i hx
    rw [WP.spec_ok]
    refine ⟨?_, rfl⟩
    rw [h.seq, hx, hm]; simp
  · rename_i hx
    have hx' : p.exhausted = false := by simpa using hx
    have hq : seq = p.seq.val := by rw [h.seq, hx']; simp
    split
    · rename_i he
      have hv : p.seq.val = 2 ^ 64 - 1 := by rw [he, hmax]
      rw [WP.spec_ok]
      refine ⟨by omega, hq.symm, ProtRep12.mk h.rep h.ivEq h.ivLen h.baseLen h.explicit ?_, rfl, rfl⟩
      simp only [if_true]; omega
    · rename_i he
      have hv : p.seq.val ≠ 2 ^ 64 - 1 := by
        intro hc; apply he; apply UScalar.val_eq_imp; rw [hc, hmax]
      have hlt : p.seq.val + 1 ≤ U64.max := by
        have := p.seq.hBounds
        simp [U64.max, U64.numBits] at *
        omega
      step as ⟨i, hi⟩
      refine ⟨by omega, hq.symm, ProtRep12.mk h.rep h.ivEq h.ivLen h.baseLen h.explicit ?_⟩
      simp [hx', hi, hq]

/-! ## The nonces -/

theorem numToBe_eq (seq : Nat) : Aead.Spec.numToBeBytes seq 8 = Tls.Spec.uintBytes 8 seq := by
  apply ByteArray.ext
  apply Array.ext
  · simp [Aead.Spec.numToBeBytes, Tls.Spec.uintBytes]
  · intro k h1 h2
    simp [Aead.Spec.numToBeBytes, Tls.Spec.uintBytes]

theorem xor_size (a k : ByteArray) : (Aead.Spec.xorBytes a k).size = a.size := by
  unfold Aead.Spec.xorBytes
  exact Array.size_ofFn

theorem xor_list (a k : ByteArray) (h : a.size ≤ k.size) :
    (Aead.Spec.xorBytes a k).data.toList =
      List.zipWith (· ^^^ ·) a.data.toList k.data.toList := by
  have hs := xor_size a k
  apply List.ext_getElem
  · simp only [Array.length_toList, List.length_zipWith]
    simp only [ByteArray.size] at hs h
    omega
  · intro i h1 h2
    simp only [Array.getElem_toList, List.getElem_zipWith]
    have hik : i < k.data.size := by
      simp only [Array.length_toList] at h1
      simp only [ByteArray.size] at hs h; omega
    unfold Aead.Spec.xorBytes
    simp only [Array.getElem_ofFn, ByteArray.get!]
    rw [getElem!_pos k.data i hik]
    rfl

theorem zeros_list (n : Nat) : (Aead.Spec.zeros n).data.toList = List.replicate n 0 := by
  simp [Aead.Spec.zeros]

/-- RFC 5288's nonce from section 5.3's construction: with a 4-octet salt and the 8 octets past
it, exclusive-oring the padded sequence number leaves the salt and makes the rest the explicit
nonce. -/
theorem gcm_nonce (iv base : ByteArray) (seq : Nat) (hi : iv.size = 4) (hb : base.size = 8)
    (hs : seq < 2 ^ 64) :
    Aead.Spec.Tls13.perRecordNonce (iv ++ base) (UInt64.ofNat seq) =
      iv ++ Tls.Spec.Tls12.explicitNonce base seq := by
  have hsz : (iv ++ base).size = 12 := by simp [hi, hb]
  have hseq : (UInt64.ofNat seq).toNat = seq := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs]
  have hn : (Tls.Spec.uintBytes 8 seq).size = 8 := Tls.Spec.Tls12.uintBytes_size 8 seq
  unfold Aead.Spec.Tls13.perRecordNonce Tls.Spec.Tls12.explicitNonce
  rw [hsz, hseq, numToBe_eq]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have hz : (Aead.Spec.zeros (12 - 8)).size = 4 := by simp [Aead.Spec.zeros, ByteArray.size]
  rw [xor_list _ _ (by rw [ByteArray.size_append, hz, hn, hsz])]
  simp only [ByteArray.data_append, Array.toList_append]
  rw [xor_list _ _ (by rw [hb, hn])]
  simp only [ByteArray.data_append, Array.toList_append, zeros_list]
  have hil : iv.data.toList.length = 4 := by simp only [Array.length_toList]; exact hi
  rw [List.zipWith_append (by simp [hil])]
  congr 1
  · apply List.ext_getElem
    · simp [hil]
    · intro k h1 h2
      simp only [List.getElem_zipWith, List.getElem_replicate, UInt8.zero_xor]
  · rw [List.zipWith_comm]
    congr
    funext x y
    exact UInt8.xor_comm y x

/-- The nonce of the record numbered `seq`, as `seal` computes it: section 5.3's construction over
the whole 12 octets, which is the specification's nonce with the explicit nonce drawn from
`base`. -/
theorem sealing_nonce_eq (a : RecordAead) (iv base : ByteArray) (seq : Nat) (hs : seq < 2 ^ 64)
    (hi : iv.size = a.fixedIvLength) (hb : base.size = a.recordIvLength) :
    Aead.Spec.Tls13.perRecordNonce (iv ++ base) (UInt64.ofNat seq) =
      Tls.Spec.Tls12.recordNonce a iv seq (Tls.Spec.Tls12.explicitNonce base seq) := by
  cases a with
  | chaCha20Poly1305 =>
    have : base = ByteArray.empty := by
      apply ByteArray.ext; apply Array.eq_empty_of_size_eq_zero; exact hb
    subst this
    rw [ByteArray.append_empty]; rfl
  | aes128Gcm => exact gcm_nonce iv base seq hi hb hs
  | aes256Gcm => exact gcm_nonce iv base seq hi hb hs

theorem explicit_size (base : ByteArray) (seq : Nat) :
    (Tls.Spec.Tls12.explicitNonce base seq).size = base.size := xor_size _ _

/-! ## Installing a key -/

theorem key_len_spec (a : suite.Aead) :
    suite.Aead.key_len a ⦃ n => n.val = (specAead a).aead.kLen ⦄ := by
  cases a <;> simp [suite.Aead.key_len, specAead, RecordAead.aead] <;> rfl

theorem fixed_iv_len_spec (cs : tls12.CipherSuite12) :
    tls12.CipherSuite12.fixed_iv_len cs ⦃ n => n.val = (aead12 cs).fixedIvLength ⦄ := by
  cases cs <;> simp [tls12.CipherSuite12.fixed_iv_len, tls12.CipherSuite12.aead, aead12,
    specAead, RecordAead.fixedIvLength, tls12.GCM_SALT_LEN, suite.IV_LEN]

theorem explicit_nonce_len_spec (cs : tls12.CipherSuite12) :
    tls12.CipherSuite12.explicit_nonce_len cs ⦃ n => n.val = (aead12 cs).recordIvLength ⦄ := by
  cases cs <;> simp [tls12.CipherSuite12.explicit_nonce_len, tls12.CipherSuite12.aead, aead12,
    specAead, RecordAead.recordIvLength, tls12.EXPLICIT_NONCE_LEN]

theorem append_left_eq {a b c d : ByteArray} (h : a ++ b = c ++ d) (hs : a.size = c.size) :
    a = c := by
  have e := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at e
  have := List.append_inj e (by simp only [Array.length_toList]; exact hs)
  apply ByteArray.ext; exact Array.toList_inj.mp this.1

/-- The nonce octets past the fixed IV that `new` installs: the explicit nonce base, or zeros
when none is given. -/
def baseOf (a : RecordAead) (nb : List Std.U8) : ByteArray :=
  bs (nb ++ List.replicate (a.recordIvLength - nb.length) 0#u8)

/-- `Protection12::new`: the suite's key, its fixed IV, and the nonce base after it, sequence
number 0. -/
theorem new_spec12 {P H K E D : Type} {inst : provider.Provider P H K E D} {p : P}
    (klaw : KeyLaw12 inst p) (cs : tls12.CipherSuite12) (key fixed nb : Slice Std.U8)
    (hk : key.length = (aead12 cs).aead.kLen) (hf : fixed.length = (aead12 cs).fixedIvLength)
    (hn : nb.length = 0 ∨ nb.length = (aead12 cs).recordIvLength) :
    tls12.record.Protection12.new inst.RecordKeyInst inst p cs key fixed nb ⦃ r => match r with
      | .Ok pr => ProtRep12 inst.RecordKeyInst (aead12 cs) (bs key.val) (bs fixed.val)
          (baseOf (aead12 cs) nb.val) 0 pr
      | .Err e => e = .Provider ∧ TlsClient.SessionP.ProviderFails inst p ⦄ := by
  obtain ⟨a, ha, hsa⟩ := aead_eq cs
  have hsum := iv_sum (aead12 cs)
  have hr := record_iv (aead12 cs)
  unfold tls12.record.Protection12.new
  rw [ha]
  simp only [bind_ok]
  step with key_len_spec a as ⟨i1, hi1⟩
  rw [(massert_ok _).mpr (show Slice.len key = i1 from by
    apply UScalar.val_eq_imp; rw [hi1, hsa, Slice.len_val, hk])]
  simp only [bind_ok]
  step with fixed_iv_len_spec cs as ⟨i3, hi3⟩
  rw [(massert_ok _).mpr (show Slice.len fixed = i3 from by
    apply UScalar.val_eq_imp; rw [hi3, Slice.len_val, hf])]
  simp only [bind_ok, core.slice.Slice.is_empty]
  have hpre : (if decide (nb.length = 0) = true then ok () else do
      let i5 ← tls12.CipherSuite12.explicit_nonce_len cs
      massert (Slice.len nb = i5)) = ok () := by
    by_cases h0 : nb.length = 0
    · simp [h0]
    · rw [if_neg (by simpa using h0)]
      have hnl : nb.length = (aead12 cs).recordIvLength := hn.resolve_left h0
      cases cs <;> simp [tls12.CipherSuite12.explicit_nonce_len, tls12.CipherSuite12.aead,
        tls12.EXPLICIT_NONCE_LEN, massert, Slice.len_val, aead12, specAead,
        RecordAead.recordIvLength] at hnl ⊢ <;> scalar_tac
  rw [hpre]
  simp only [bind_ok]
  apply WP.spec_bind (TlsClient.SessionP.self_spec (klaw.key a key (by rw [hk, ← hsa])))
  intro r ⟨hrk, hcall⟩
  cases r with
  | Err e =>
    simp only [WP.spec_ok]
    first
      | exact ⟨rfl, Or.inl ⟨_, _, _, hcall⟩⟩
      | exact ⟨trivial, Or.inl ⟨_, _, _, hcall⟩⟩
      | exact Or.inl ⟨_, _, _, hcall⟩
  | Ok k1 =>
    have hkr := hrk k1 rfl
    rw [hsa] at hkr
    simp only
    step with Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
    have hsl : s.val.length = 12 := by simp [hs]
    step with core.slice.Slice.split_at_mut.spec s (Slice.len fixed)
      (by simp [Slice.length, hsl, Slice.len_val, hf]; omega) as
      ⟨fx, tail, bk, h1, h2, h3, h4, h5⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ fx fixed
      (by rw [h1, Slice.len_val]) as ⟨fx1, hfx1⟩
    step with PrfP.copy_prefix_spec _ tail nb as ⟨m, tail1, hm, ht1⟩
    step with explicit_nonce_len_spec cs as ⟨i5, hi5⟩
    subst hfx1
    have hfl : fx1.val.length = (aead12 cs).fixedIvLength := hf
    have htl : tail.length = (aead12 cs).recordIvLength := by
      rw [h2]; simp only [Slice.len_val, Slice.length] at hsl ⊢; omega
    have hnb : nb.length ≤ (aead12 cs).recordIvLength := by omega
    have hmv : m.val = nb.length := by rw [hm, htl]; omega
    have ht1l : tail1.length = tail.length := by
      simp only [Slice.length, ht1, List.length_append, List.length_take, List.length_drop]
      simp only [Slice.length] at hmv htl ⊢; omega
    obtain ⟨hbv, hbl⟩ := h5 fx1 tail1 (Slice.len_val fx1).symm (by rw [ht1l, h2])
    have htv : tail1.val = nb.val ++ List.replicate ((aead12 cs).recordIvLength - nb.length) 0#u8 := by
      have hsv : s.val = List.replicate 12 0#u8 := by rw [hs]; simp [Array.repeat]
      rw [ht1, hmv, List.take_of_length_le (le_refl _), h4, hsv, Slice.len_val, List.drop_replicate,
        List.drop_replicate]
      congr 2
      omega
    refine ⟨hkr, ?_, by rw [bs_size]; exact hfl, ?_, ?_, by simp⟩
    · rw [hback, Array.from_slice_val _ _ (by simp [hbl, Slice.length, hsl]), hbv, bs_append, htv]
      rfl
    · rw [baseOf, bs_size, List.length_append, List.length_replicate]
      simp only [Slice.length] at hnb; omega
    · have h8 : tls12.EXPLICIT_NONCE_LEN.val = 8 := by simp [tls12.EXPLICIT_NONCE_LEN]
      simp only [decide_eq_decide]
      constructor
      · intro he; rw [← hi5, he, h8]
      · intro he; apply UScalar.val_eq_imp; rw [hi5, he, h8]

/-! ## Sealing -/

theorem append_eq_both {a b c d : ByteArray} (h : a ++ b = c ++ d) (hs : a.size = c.size) :
    a = c ∧ b = d := by
  have e := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at e
  have := List.append_inj e (by simp only [Array.length_toList]; exact hs)
  exact ⟨ByteArray.ext (Array.toList_inj.mp this.1), ByteArray.ext (Array.toList_inj.mp this.2)⟩

theorem empty_of_size {b : ByteArray} (h : b.size = 0) : b = ByteArray.empty := by
  apply ByteArray.ext; apply Array.eq_empty_of_size_eq_zero; exact h

/-- `sealing_nonce`: section 5.3's construction over the IV and the base after it. -/
theorem sealing_nonce_spec {K : Type} (I : provider.RecordKey K) (p : tls12.record.Protection12 K)
    (sq : Std.U64) :
    tls12.record.Protection12.sealing_nonce I p sq ⦃ nn =>
      bs nn.val = Aead.Spec.Tls13.perRecordNonce (bs p.iv.val) (UInt64.ofNat sq.val) ⦄ := by
  unfold tls12.record.Protection12.sealing_nonce
  exact nonce_spec p.iv sq

/-- The explicit nonce `seal` writes: the nonce's octets past the fixed IV. -/
theorem explicit_of_nonce (a : RecordAead) (iv base : ByteArray) (seq : Nat) (l : List Std.U8)
    (hs : seq < 2 ^ 64) (hi : iv.size = a.fixedIvLength) (hb : base.size = a.recordIvLength)
    (hl : bs l = Aead.Spec.Tls13.perRecordNonce (iv ++ base) (UInt64.ofNat seq)) :
    bs ((l.drop 4).take a.recordIvLength) = Tls.Spec.Tls12.explicitNonce base seq := by
  rcases record_iv a with e | e
  · have h4 : iv.size = 4 := by have := iv_sum a; omega
    have hg : Aead.Spec.Tls13.perRecordNonce (iv ++ base) (UInt64.ofNat seq) =
        iv ++ Tls.Spec.Tls12.explicitNonce base seq := gcm_nonce iv base seq h4 (by omega) hs
    rw [hg, ← List.take_append_drop 4 l, bs_append] at hl
    have hsz : (bs (l.take 4)).size = iv.size := by
      have := congrArg ByteArray.size hl
      rw [ByteArray.size_append, ByteArray.size_append, explicit_size, hb, e, h4] at this
      simp only [bs_size, List.length_take, List.length_drop] at this ⊢
      omega
    have h2 := (append_eq_both hl hsz).2
    rw [e, List.take_of_length_le, h2]
    have := congrArg ByteArray.size h2
    rw [explicit_size, hb, e] at this
    simpa using this.le
  · rw [e, List.take_zero]
    have : (Tls.Spec.Tls12.explicitNonce base seq).size = 0 := by rw [explicit_size, hb, e]
    rw [empty_of_size this]; rfl

/-- `protectRecord12` as a chain of refusals, for an IV and nonce base of the suite's lengths. -/
theorem protect_eq12 (a : RecordAead) (key iv base : ByteArray) (seq : Nat)
    (t : Tls.Spec.ContentType) (content : ByteArray) (hi : iv.size = a.fixedIvLength)
    (hb : base.size = a.recordIvLength) :
    Tls.Spec.Tls12.protectRecord12 a key iv seq (Tls.Spec.Tls12.explicitNonce base seq) t content =
      if Tls.Spec.Tls12.maxSequenceNumber12 < seq ∨ 2 ^ 14 < content.size then none
      else (a.aead.encrypt key
          (Tls.Spec.Tls12.recordNonce a iv seq (Tls.Spec.Tls12.explicitNonce base seq))
          (Tls.Spec.Tls12.additionalData seq t.code 0x0303 content.size) content).map
        (fun c => Tls.Spec.encodeRecord t.code 0x0303 (Tls.Spec.Tls12.explicitNonce base seq ++ c)) := by
  unfold Tls.Spec.Tls12.protectRecord12
  have he : (Tls.Spec.Tls12.explicitNonce base seq).size = a.recordIvLength := by
    rw [explicit_size, hb]
  by_cases h1 : Tls.Spec.Tls12.maxSequenceNumber12 < seq ∨ 2 ^ 14 < content.size
  · rw [ite_of_pos h1, ite_of_pos (show Tls.Spec.Tls12.maxSequenceNumber12 < seq ∨
      Tls.Spec.maxPlaintextLength < content.size ∨ _ from
      h1.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h)))]
  rw [ite_of_neg h1, ite_of_neg (by
    rintro (h | h | h | h)
    · exact h1 (Or.inl h)
    · exact h1 (Or.inr h)
    · exact h hi
    · exact h he)]
  cases a.aead.encrypt key
    (Tls.Spec.Tls12.recordNonce a iv seq (Tls.Spec.Tls12.explicitNonce base seq))
    (Tls.Spec.Tls12.additionalData seq t.code 0x0303 content.size) content <;> rfl

/-- `seal_spec12`, with the error of an exhausted sequence number: `Bound InternalError Sequence`
(RFC 5246 section 6.1). -/
theorem seal_seq_spec12 {K : Type} {I : provider.RecordKey K} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} {p : tls12.record.Protection12 K}
    (h : ProtRep12 I a key iv base seq p) (t : record.ContentType) (buf : Slice Std.U8)
    (n : Std.Usize) (hb : 5 + a.recordIvLength + n.val + 16 ≤ buf.length) :
    tls12.record.Protection12.seal I p t buf n ⦃ x =>
      x.2.2.length = buf.length ∧ match x.1 with
      | .Ok total => total.val = 5 + a.recordIvLength + n.val + 16 ∧
        ProtRep12 I a key iv base (seq + 1) x.2.1 ∧
        Tls.Spec.Tls12.protectRecord12 a key iv seq (Tls.Spec.Tls12.explicitNonce base seq)
          (specCT t) (bs ((buf.val.drop (5 + a.recordIvLength)).take n.val)) =
          some (bs (x.2.2.val.take total.val)) ∧
        x.2.2.val.drop total.val = buf.val.drop total.val
      | .Err e => Tls.Spec.Tls12.protectRecord12 a key iv seq
          (Tls.Spec.Tls12.explicitNonce base seq) (specCT t)
          (bs ((buf.val.drop (5 + a.recordIvLength)).take n.val)) = none ∧
        (∃ seq', ProtRep12 I a key iv base seq' x.2.1) ∧
        (2 ^ 14 < n.val ∨
          (Tls.Spec.Tls12.maxSequenceNumber12 < seq ∧ e = .Bound .InternalError .Sequence) ∨
          e = .Provider) ⦄ := by
  have hH : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  have hT : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  have hex8 : a.recordIvLength ≤ 8 := by rcases record_iv a with e | e <;> omega
  obtain ⟨hd, nx, c, tg, rest, hbuf, l1, l2, l3, l4⟩ : ∃ hd nx c tg rest,
      buf.val = hd ++ (nx ++ (c ++ (tg ++ rest))) ∧ hd.length = 5 ∧
      nx.length = a.recordIvLength ∧ c.length = n.val ∧ tg.length = 16 := by
    simp only [Slice.length] at hb
    refine ⟨buf.val.take 5, (buf.val.drop 5).take a.recordIvLength,
      (buf.val.drop (5 + a.recordIvLength)).take n.val,
      (buf.val.drop (5 + a.recordIvLength + n.val)).take 16,
      buf.val.drop (5 + a.recordIvLength + n.val + 16), ?_, ?_, ?_, ?_, ?_⟩
    · have q : ∀ (x y : Nat), buf.val.drop x = (buf.val.drop x).take y ++ buf.val.drop (x + y) := by
        intro x y; rw [← List.drop_drop, List.take_append_drop]
      conv_lhs => rw [← List.take_append_drop 5 buf.val, q 5 a.recordIvLength,
        q (5 + a.recordIvLength) n.val, q (5 + a.recordIvLength + n.val) 16]
    all_goals simp; try omega
  have hc : (buf.val.drop (5 + a.recordIvLength)).take n.val = c := by
    rw [hbuf, ← List.append_assoc, List.drop_left' (by simp [l1, l2]), List.take_left' l3]
  have hcs : (bs c).size = n.val := by simp [l3]
  rw [hc, protect_eq12 _ _ _ _ _ _ _ h.ivLen h.baseLen, hcs]
  have hbl : buf.length = 5 + a.recordIvLength + n.val + 16 + rest.length := by
    simp only [Slice.length, hbuf, List.length_append]; omega
  unfold tls12.record.Protection12.seal
  step with max_plaintext_spec as ⟨m, hm⟩
  by_cases hbig : 2 ^ 14 < n.val
  · rw [if_pos (show n > m from by scalar_tac)]
    simp only [tls12.record.overflow, bind_ok, WP.spec_ok]
    exact ⟨by simp, by rw [ite_of_pos (Or.inr hbig)], ⟨seq, h⟩, Or.inl hbig⟩
  rw [if_neg (show ¬ n > m from by scalar_tac)]
  step with explicit_len_spec h as ⟨exv, hexv⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨total, ht⟩
  rw [(massert_ok _).mpr (show Slice.len buf ≥ total from by scalar_tac)]
  simp only [bind_ok]
  apply WP.spec_bind (next_sequence_spec h)
  rintro ⟨o, p'⟩ hn
  cases o with
  | none =>
    obtain ⟨hx, hpp⟩ := hn
    have hpp : p' = p := hpp
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨by simp, by rw [ite_of_pos (Or.inl hx)], ⟨seq, by rw [hpp]; exact h⟩, Or.inr (Or.inl ⟨hx, trivial⟩)⟩
  | some sq =>
  obtain ⟨hx, hsq, hp, hiv', hkey'⟩ := hn
  have hslt : seq < 2 ^ 64 := by
    have : Tls.Spec.Tls12.maxSequenceNumber12 = 2 ^ 64 - 1 := rfl
    omega
  rw [ite_of_neg (by rintro (h' | h'); · omega
                     · exact hbig h')]
  simp only [uncurry_apply_pair]
  step with sealing_nonce_spec I p' sq as ⟨nn, hnn⟩
  rw [hiv', h.ivEq, hsq] at hnn
  have hnonce : bs nn.val = Tls.Spec.Tls12.recordNonce a iv seq
      (Tls.Spec.Tls12.explicitNonce base seq) := by
    rw [hnn, sealing_nonce_eq a iv base seq hslt h.ivLen h.baseLen]
  have hexp := explicit_of_nonce a iv base seq nn.val hslt h.ivLen h.baseLen hnn
  simp only [lift, bind_ok]
  step with UScalar.sub_spec (x := suite.IV_LEN) (y := tls12.EXPLICIT_NONCE_LEN)
    (by simp [suite.IV_LEN, tls12.EXPLICIT_NONCE_LEN]) as ⟨i4, hi4, _hle4⟩
  have hi4' : i4.val = 4 := by rw [hi4]; simp [suite.IV_LEN, tls12.EXPLICIT_NONCE_LEN]
  step with core.slice.Slice.split_at.spec (Array.to_slice nn) i4
    (by simp [Array.to_slice, Slice.length, hi4']) as ⟨s0, explicit, e1, e2, e3, e4⟩
  rw [hi4'] at e1 e2 e3 e4
  step with code_spec t as ⟨i5, hi5⟩
  step with additional_data_spec sq i5 messages.TLS12 n (by omega) as ⟨aad, haad⟩
  step as ⟨i6, hi6⟩
  step with try_from_u16_spec i6 as ⟨r, hr⟩
  obtain ⟨len, rfl, hlen, _⟩ | ⟨e, rfl, he⟩ := hr
  swap
  · exfalso; omega
  simp only
  step with core.slice.Slice.split_at_mut.spec buf record.HEADER_LEN (by omega) as
    ⟨head, body, bk0, g1, g2, g3, g4, g5⟩
  step with header_bytes_spec { content_type := i5, version := messages.TLS12, len := len }
    (Tls.Spec.zeros len.val) (by simp [Tls.Spec.zeros, ByteArray.size]) as ⟨ha, hha⟩
  have hhead := header_eq i5 messages.TLS12 len hha
  step with core.slice.Slice.copy_from_slice.step_spec _ head (Array.to_slice ha)
    (by rw [g1, hH]; simp [Array.to_slice, Slice.length]) as ⟨head1, hh1⟩
  subst hh1
  step with core.slice.Slice.split_at_mut.spec body exv (by rw [g2, hexv, hH]; omega) as
    ⟨nout, rest1, bk1, k1, k2, k3, k4, k5⟩
  step with PrfP.get_range_to_spec explicit exv (by rw [e2, hexv]; simp [Slice.length, Array.to_slice]; omega)
    as ⟨o1, t1, ho1, ht1, htl1⟩
  subst ho1
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ nout t1
    (by rw [k1, htl1]) as ⟨nout1, hn1⟩
  subst hn1
  step with core.slice.Slice.split_at_mut.spec rest1 n (by rw [k2, g2, hexv, hH]; omega) as
    ⟨content, tail, bk2, m1, m2, m3, m4, m5⟩
  have hcv : content.val = c := by
    rw [m3, k4, g4, hH, hexv, hbuf, List.drop_left' l1, List.drop_left' l2, List.take_left' l3]
  have hcl : content.length = n.val := by rw [m1]
  have htv : tail.val = tg ++ rest := by
    rw [m4, k4, g4, hH, hexv, hbuf, List.drop_left' l1, List.drop_left' l2, List.drop_left' l3]
  have hta : (Array.to_slice aad).val = aad.val := by simp [Array.to_slice]
  apply WP.spec_bind (hp.rep.seals nn (Array.to_slice aad) content (Array.repeat 16#usize 0#u8)
    (by simp [Array.to_slice]) (by rw [hcl]; omega))
  rintro ⟨r1, content1, tag⟩ ⟨hc1l, hseal⟩
  simp only [uncurry_apply_pair]
  have ea : bs (Array.to_slice aad).val = Tls.Spec.Tls12.additionalData seq (specCT t).code 0x0303
      (bs c).size := by
    have h12 : messages.TLS12.val = 0x0303 := by simp [messages.TLS12]
    rw [hta, haad, hi5, hsq, hcs, h12]
  have ec : bs content.val = bs c := by rw [hcv]
  have hc1 : content1.length = n.val := by rw [hc1l, hcl]
  have hbk2 := m5 content1 tail hc1 (by rw [m2])
  have hbk1 := k5 nout1 (bk2 (content1, tail)) (by rw [htl1]; try rw [k1]) (by rw [hbk2.2, k2])
  have hbk0 := g5 (Array.to_slice ha) (bk1 (nout1, bk2 (content1, tail)))
    (by simp [Array.to_slice, Slice.length, g1, hH]) (by rw [hbk1.2, g2])
  cases r1 with
  | Err pe =>
    simp only [core.result.Result.is_err, bind_ok, if_true, WP.spec_ok]
    refine ⟨by rw [hbk0.2], ?_, ⟨_, hp⟩, by simp⟩
    have hs' : a.aead.encrypt key (bs nn.val) (bs (Array.to_slice aad).val) (bs content.val) =
      none := hseal
    rw [hnonce, ea, ec, hcs] at hs'
    rw [hs']; rfl
  | Ok u =>
    have hs' : a.aead.encrypt key (bs nn.val) (bs (Array.to_slice aad).val) (bs content.val) =
      some (bs content1.val ++ bs tag.val) := hseal
    rw [hnonce, ea, ec, hcs] at hs'
    simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, if_false]
    step with Flight12P.get_mut_to_spec tail suite.TAG_LEN (by
      rw [hT]; simp only [Slice.length, htv, List.length_append]; omega) as
      ⟨o2, gback, tout, ho2, htout, hgback⟩
    subst ho2
    simp only
    step with core.slice.Slice.copy_from_slice.step_spec _ tout (Array.to_slice tag)
      (by simp only [Slice.length, htout, htv, hT, Array.to_slice]; simp [l4]) as ⟨tout1, ht1'⟩
    subst ht1'
    have hg := hgback (Array.to_slice tag) (by simp [Slice.length, Array.to_slice, hT])
    have hbk2' := m5 content1 (gback (some (Array.to_slice tag))) hc1 (by
      have := m2; simp only [Slice.length] at this ⊢; rw [hg]
      simp [htv, Array.to_slice, l4] at this ⊢ <;> omega)
    have hbk1' := k5 nout1 (bk2 (content1, gback (some (Array.to_slice tag)))) (by rw [htl1]; try rw [k1])
      (by rw [hbk2'.2, k2])
    have hbk0' := g5 (Array.to_slice ha) (bk1 (nout1, bk2 (content1, gback (some (Array.to_slice tag)))))
      (by simp [Array.to_slice, Slice.length, g1, hH]) (by rw [hbk1'.2, g2])
    have hfinal : (bk0 (Array.to_slice ha, bk1 (nout1, bk2 (content1,
        gback (some (Array.to_slice tag)))))).val =
        (ha.val ++ nout1.val ++ content1.val ++ tag.val) ++ rest := by
      rw [hbk0'.1, hbk1'.1, hbk2'.1, hg, htv, hT, List.drop_left' l4]
      simp [Array.to_slice]
    have ht1v : nout1.val.length = a.recordIvLength := by
      have := htl1; simp only [Slice.length] at this; rw [this, hexv]
    have htot : total.val = (ha.val ++ nout1.val ++ content1.val ++ tag.val).length := by
      simp only [List.length_append, ht1v]
      simp only [Slice.length] at hc1
      simp; omega
    refine ⟨by rw [hbk0'.2], by omega, hp, ?_, ?_⟩
    · rw [hs', hfinal, List.take_left' htot.symm]
      simp only [Option.map_some]
      congr 1
      have ht1b : bs nout1.val = Tls.Spec.Tls12.explicitNonce base seq := by
        rw [ht1, e4, hexv]; simpa [Array.to_slice] using hexp
      rw [bs_append, bs_append, bs_append, hhead, ht1b, hi5]
      simp only [Tls.Spec.encodeRecord, ByteArray.append_assoc]
      congr 2
      · simp [messages.TLS12]
      · congr 1
        simp only [ByteArray.size_append, explicit_size, h.baseLen, bs_size]
        simp only [Slice.length] at hc1
        apply congrArg Tls.Spec.u16
        have htg : tag.val.length = 16 := by simp
        have e1 : len.val = a.recordIvLength + n.val + 16 := by
          have := hlen
          simp only [hi6, ht, hi2, hi1, hexv, hH, hT] at this ⊢
          omega
        rw [htg, hc1, e1, Nat.add_assoc]
    · rw [hfinal, List.drop_left' htot.symm, hbuf]
      have : hd ++ (nx ++ (c ++ (tg ++ rest))) = (hd ++ nx ++ c ++ tg) ++ rest := by
        simp only [List.append_assoc]
      rw [this, List.drop_left' (by simp; omega)]

/-- `Protection12::seal`: `protectRecord12` of the content in the buffer, after the header and the
explicit nonce's room, written over the first octets of the buffer with the explicit nonce drawn
from the base. It refuses what the specification does, a plaintext over 2^14 octets or an
exhausted sequence number, or what the provider refuses. -/
theorem seal_spec12 {K : Type} {I : provider.RecordKey K} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} {p : tls12.record.Protection12 K}
    (h : ProtRep12 I a key iv base seq p) (t : record.ContentType) (buf : Slice Std.U8)
    (n : Std.Usize) (hb : 5 + a.recordIvLength + n.val + 16 ≤ buf.length) :
    tls12.record.Protection12.seal I p t buf n ⦃ x =>
      x.2.2.length = buf.length ∧ match x.1 with
      | .Ok total => total.val = 5 + a.recordIvLength + n.val + 16 ∧
        ProtRep12 I a key iv base (seq + 1) x.2.1 ∧
        Tls.Spec.Tls12.protectRecord12 a key iv seq (Tls.Spec.Tls12.explicitNonce base seq)
          (specCT t) (bs ((buf.val.drop (5 + a.recordIvLength)).take n.val)) =
          some (bs (x.2.2.val.take total.val)) ∧
        x.2.2.val.drop total.val = buf.val.drop total.val
      | .Err e => Tls.Spec.Tls12.protectRecord12 a key iv seq
          (Tls.Spec.Tls12.explicitNonce base seq) (specCT t)
          (bs ((buf.val.drop (5 + a.recordIvLength)).take n.val)) = none ∧
        (∃ seq', ProtRep12 I a key iv base seq' x.2.1) ∧
        (2 ^ 14 < n.val ∨ Tls.Spec.Tls12.maxSequenceNumber12 < seq ∨ e = .Provider) ⦄ := by
  refine WP.spec_mono (seal_seq_spec12 h t buf n hb) fun x hx => ?_
  rcases x with ⟨r, p', b'⟩
  cases r with
  | Ok total => exact hx
  | Err e =>
    obtain ⟨h1, h2, h3, h4⟩ := hx
    refine ⟨h1, h2, h3, ?_⟩
    rcases h4 with h4 | ⟨h4, -⟩ | h4
    · exact Or.inl h4
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr h4)

/-! ## Opening -/

theorem bs_drop (l : List Std.U8) (n : Nat) : bs (l.drop n) = (bs l).extract n (bs l).size := by
  apply ByteArray.ext
  simp [bs, List.map_drop, ByteArray.size]

/-- `opening_nonce`: RFC 5288's salt followed by the record's explicit nonce, or RFC 7905's
construction. -/
theorem opening_nonce_spec {K : Type} {I : provider.RecordKey K} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} {p : tls12.record.Protection12 K}
    (h : ProtRep12 I a key iv base seq p) (sq : Std.U64) (explicit : Slice Std.U8)
    (hl : explicit.length = a.recordIvLength) :
    tls12.record.Protection12.opening_nonce I p sq explicit ⦃ nn =>
      bs nn.val = Tls.Spec.Tls12.recordNonce a iv sq.val (bs explicit.val) ⦄ := by
  unfold tls12.record.Protection12.opening_nonce
  rw [h.explicit]
  rcases record_iv a with e | e
  · have h4 : iv.size = 4 := by have := iv_sum a; have := h.ivLen; omega
    have hgcm : a ≠ .chaCha20Poly1305 := by intro hc; subst hc; simp [RecordAead.recordIvLength] at e
    simp only [e, decide_true, if_true]
    step with Array.to_slice_mut_spec as ⟨s, back, hs, hback⟩
    have hsl : s.val.length = 12 := by simp [hs]
    step with UScalar.sub_spec (x := suite.IV_LEN) (y := tls12.EXPLICIT_NONCE_LEN)
      (by simp [suite.IV_LEN, tls12.EXPLICIT_NONCE_LEN]) as ⟨i4, hi4, _hle4⟩
    have hi4' : i4.val = 4 := by rw [hi4]; simp [suite.IV_LEN, tls12.EXPLICIT_NONCE_LEN]
    step with core.slice.Slice.split_at_mut.spec s i4 (by simp [Slice.length, hsl, hi4']) as
      ⟨s1, tail, bk, h1, h2, h3, h4'', h5⟩
    rw [hi4'] at h1 h2 h3 h4''
    have h5 : ∀ s0' s1' : Slice Std.U8, s0'.length = 4 → s1'.length = s.length - 4 →
        (bk (s0', s1')).val = s0'.val ++ s1'.val ∧ (bk (s0', s1')).length = s.length := by
      intro s0' s1' a1 a2; exact h5 s0' s1' (by rw [a1, hi4']) (by rw [a2, hi4'])
    step with PrfP.copy_prefix_spec _ tail explicit as ⟨m, tail1, hm, ht1⟩
    have htl : tail.length = 8 := by rw [h2]; simp [Slice.length, hsl]
    have hmv : m.val = 8 := by rw [hm, htl, hl, e]; rfl
    have ht1v : tail1.val = explicit.val := by
      rw [ht1, hmv, List.take_of_length_le (by simp only [Slice.length] at hl; omega)]
      have : tail.val.length = 8 := htl
      rw [List.drop_of_length_le (by omega), List.append_nil]
    obtain ⟨hbv, hbl⟩ := h5 s1 tail1 (by rw [h1]) (by
      simp only [Slice.length, ht1v] at hl ⊢; rw [hl, e]; omega)
    rw [hback, Array.from_slice_val _ _ (by simp [hbl, Slice.length, hsl]), hbv, bs_append, ht1v]
    have hiv := h.ivEq
    rw [← List.take_append_drop 4 p.iv.val, bs_append] at hiv
    have hsz : (bs (p.iv.val.take 4)).size = iv.size := by simp [h4]
    have hpre := (append_eq_both hiv hsz).1
    rw [h3, hs, hpre]
    cases a with
    | chaCha20Poly1305 => exact absurd rfl hgcm
    | aes128Gcm => rfl
    | aes256Gcm => rfl
  · have hch : a = .chaCha20Poly1305 := by
      cases a <;> simp [RecordAead.recordIvLength] at e ⊢
    subst hch
    simp only [e, show (0 = 8) = False from by simp, decide_false, Bool.false_eq_true, if_false]
    apply WP.spec_mono (sealing_nonce_spec I p sq)
    intro nn hnn
    rw [hnn, h.ivEq, empty_of_size (show base.size = 0 by rw [h.baseLen]; rfl),
      ByteArray.append_empty]
    rfl

theorem contentType_eq (c : Nat) : Tls.Spec.Tls12.contentType? c =
    (Tls.Spec.ContentType.ofCode? c).filter (· ≠ .invalid) := by
  rcases Nat.lt_or_ge c 24 with hc | hc
  · interval_cases c <;> rfl
  · have n0 : ¬ (0 = c) := by omega
    have n20 : ¬ (20 = c) := by omega
    have n21 : ¬ (21 = c) := by omega
    have n22 : ¬ (22 = c) := by omega
    have n23 : ¬ (23 = c) := by omega
    simp [Tls.Spec.Tls12.contentType?, Tls.Spec.ContentType.ofCode?, List.find?,
      Tls.Spec.ContentType.code, n0, n20, n21, n22, n23]

/-- `deprotectRecord12` as a chain of refusals. -/
theorem deprotect_eq12 (a : RecordAead) (key iv : ByteArray) (seq : Nat) (r : Tls.Spec.Record) :
    Tls.Spec.Tls12.deprotectRecord12 a key iv seq r =
      match Tls.Spec.Tls12.contentType? r.type with
      | none => .error .unexpectedMessage
      | some t =>
        if r.fragment.size < a.recordIvLength + 16 then .error .badRecordMac
        else if Tls.Spec.maxPlaintextLength < r.fragment.size - a.recordIvLength - 16 then
          .error .recordOverflow
        else if Tls.Spec.Tls12.maxSequenceNumber12 < seq ∨ iv.size ≠ a.fixedIvLength then
          .error .badRecordMac
        else match a.aead.decrypt key
            (Tls.Spec.Tls12.recordNonce a iv seq (r.fragment.extract 0 a.recordIvLength))
            (Tls.Spec.Tls12.additionalData seq r.type r.version
              (r.fragment.size - a.recordIvLength - 16))
            (r.fragment.extract a.recordIvLength r.fragment.size) with
          | some c => .ok (t, c)
          | none => .error .badRecordMac := by
  unfold Tls.Spec.Tls12.deprotectRecord12
  rw [tag_len]
  rcases Tls.Spec.Tls12.contentType? r.type with _ | t
  · rfl
  · dsimp only
    by_cases h1 : r.fragment.size < a.recordIvLength + 16
    · simp only [h1, ite_true]; rfl
    simp only [h1, ite_false]
    by_cases h2 : Tls.Spec.maxPlaintextLength < r.fragment.size - a.recordIvLength - 16
    · simp only [h2, ite_true]; rfl
    simp only [h2, ite_false]
    by_cases h3 : Tls.Spec.Tls12.maxSequenceNumber12 < seq ∨ iv.size ≠ a.fixedIvLength
    · simp only [h3, ite_true]; rfl
    simp only [h3, ite_false]
    cases a.aead.decrypt key
      (Tls.Spec.Tls12.recordNonce a iv seq (r.fragment.extract 0 a.recordIvLength))
      (Tls.Spec.Tls12.additionalData seq r.type r.version (r.fragment.size - a.recordIvLength - 16))
      (r.fragment.extract a.recordIvLength r.fragment.size) <;> rfl

/-- `Protection12::open`: `deprotectRecord12` of the one record in the buffer, with its alert on
a refusal, for a record whose length `take` has already bounded by `2^14 + 256`. The plaintext is
in place, after the header and the explicit nonce. -/
theorem open_spec12 {K : Type} {I : provider.RecordKey K} {a : RecordAead}
    {key iv base : ByteArray} {seq : Nat} {p : tls12.record.Protection12 K}
    (h : ProtRep12 I a key iv base seq p) (rec : Slice Std.U8) (h5 : 5 ≤ rec.length)
    (hl : (rec.val[3]!).val * 256 + (rec.val[4]!).val = rec.length - 5)
    (hmax : rec.length - 5 ≤ 2 ^ 14 + 256) :
    tls12.record.Protection12.open I p rec ⦃ x =>
      (∃ seq', ProtRep12 I a key iv base seq' x.2.1 ∧ ∀ v, x.1 = .Ok v → seq' = seq + 1) ∧
      x.2.2.length = rec.length ∧
      Agrees (fun (r : record.ContentType × Std.Usize × Std.Usize)
          (tc : Tls.Spec.ContentType × ByteArray) =>
        specCT r.1 = tc.1 ∧ r.2.1.val = 5 + a.recordIvLength ∧
          bs ((x.2.2.val.drop r.2.1.val).take r.2.2.val) = tc.2 ∧ r.2.2.val ≤ 2 ^ 14 ∧
          r.2.1.val + r.2.2.val + 16 = rec.length) x.1
        (Tls.Spec.Tls12.deprotectRecord12 a key iv seq (recordOf rec.val)) ⦄ := by
  have hH : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  have hT : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  have hfs : (recordOf rec.val).fragment.size = rec.length - 5 := by simp [recordOf]
  have hab := tag_len a
  have hex8 : a.recordIvLength ≤ 8 := by rcases record_iv a with e | e <;> omega
  unfold tls12.record.Protection12.open
  step with header_read_spec rec h5 as ⟨hd, ht, hv, hlen⟩
  simp only [lift, bind_ok]
  have hlv : (core.convert.num.FromUsizeU16.from hd.len).val = rec.length - 5 := by
    simp only [← hl, ← hlen]; simp
  generalize core.convert.num.FromUsizeU16.from hd.len = len at hlv ⊢
  step as ⟨i1, hi1⟩
  rw [(massert_ok _).mpr (show Slice.len rec = i1 from by
    apply UScalar.val_eq_imp; rw [hi1, hH, hlv]; simp only [Slice.length] at h5 ⊢; simp; omega)]
  simp only [bind_ok]
  step with max_ciphertext_spec as ⟨i2, hi2⟩
  rw [if_neg (show ¬ len > i2 from by scalar_tac)]
  rw [deprotect_eq12]
  have htv : (recordOf rec.val).type = hd.content_type.val := by rw [ht]; rfl
  step with from_code_spec hd.content_type as ⟨o, ho⟩
  rw [htv, contentType_eq, ← ho]
  cases o with
  | none =>
    simp only [Option.map_none, WP.spec_ok]
    exact ⟨⟨seq, h, by intro v hv; simp at hv⟩, by simp, rfl⟩
  | some t =>
  simp only [Option.map_some]
  step with explicit_len_spec h as ⟨exv, hexv⟩
  step as ⟨i3, hi3⟩
  rw [hfs]
  by_cases hshort : rec.length - 5 < a.recordIvLength + 16
  · rw [if_pos (show len < i3 from by scalar_tac)]
    simp only [tls12.record.mac, bind_ok, WP.spec_ok]
    refine ⟨⟨seq, h, by intro v hv; simp at hv⟩, by simp, ?_⟩
    rw [ite_of_pos hshort]; rfl
  rw [if_neg (show ¬ len < i3 from by scalar_tac), ite_of_neg hshort]
  step as ⟨i4, hi4⟩
  step as ⟨pl, hpl⟩
  step with max_plaintext_spec as ⟨i5, hi5⟩
  have hplv : pl.val = rec.length - 5 - a.recordIvLength - 16 := by omega
  by_cases hbig : Tls.Spec.maxPlaintextLength < rec.length - 5 - a.recordIvLength - 16
  · have : 2 ^ 14 < pl.val := by rw [hplv]; exact hbig
    rw [if_pos (show pl > i5 from by scalar_tac)]
    simp only [tls12.record.overflow, bind_ok, WP.spec_ok]
    refine ⟨⟨seq, h, by intro v hv; simp at hv⟩, by simp, ?_⟩
    rw [ite_of_pos hbig]; rfl
  have hbig' : pl.val ≤ 2 ^ 14 := by
    have : Tls.Spec.maxPlaintextLength = 2 ^ 14 := rfl
    omega
  rw [if_neg (show ¬ pl > i5 from by scalar_tac), ite_of_neg hbig]
  apply WP.spec_bind (next_sequence_spec h)
  rintro ⟨o1, p'⟩ hn
  cases o1 with
  | none =>
    obtain ⟨hx, hpp⟩ := hn
    have hpp : p' = p := hpp
    simp only [uncurry_apply_pair, WP.spec_ok]
    refine ⟨⟨seq, by rw [hpp]; exact h, by intro v hv; simp at hv⟩, by simp, ?_⟩
    rw [ite_of_pos (Or.inl hx)]; rfl
  | some sq =>
  obtain ⟨hx, hsq, hp, hiv', hkey'⟩ := hn
  simp only [uncurry_apply_pair]
  rw [if_neg (by scalar_tac)]
  rw [ite_of_neg (by rintro (h' | h'); · omega
                     · exact h' h.ivLen)]
  step with core.slice.Slice.split_at_mut.spec rec record.HEADER_LEN (by omega) as
    ⟨hs, body, bk0, g1, g2, g3, g4, g5⟩
  step with core.slice.Slice.split_at_mut.spec body exv (by rw [g2, hexv, hH]; omega) as
    ⟨explicit, sealed, bk1, k1, k2, k3, k4, k5⟩
  step with opening_nonce_spec hp sq explicit (by rw [k1, hexv]) as ⟨nn, hnn⟩
  step with additional_data_spec sq hd.content_type hd.version pl hbig' as ⟨aad, haad⟩
  have hsl : sealed.length = rec.length - 5 - a.recordIvLength := by
    rw [k2, g2, hexv, hH]
  apply WP.spec_bind (hp.rep.opens nn (Array.to_slice aad) sealed (by simp [Array.to_slice])
    (by omega) (by omega))
  rintro ⟨r, sealed1⟩ ⟨hs1l, hop⟩
  simp only [uncurry_apply_pair]
  have hfrag : (recordOf rec.val).fragment = bs (rec.val.drop 5) := rfl
  have hex : (recordOf rec.val).fragment.extract 0 a.recordIvLength = bs explicit.val := by
    rw [hfrag, bs_extract, k3, g4, hH, hexv]
  have hsd : (recordOf rec.val).fragment.extract a.recordIvLength (rec.length - 5) =
      bs sealed.val := by
    rw [k4, g4, hH, hexv, hfrag]
    apply ByteArray.ext
    simp only [bs, ByteArray.data_extract, List.extract_toArray, List.extract, List.drop_drop,
      List.map_drop]
    rw [List.take_of_length_le (by simp [Slice.length]; omega)]
  have hver : (recordOf rec.val).version = hd.version.val := by simp [recordOf, hv]
  have haad' : bs (Array.to_slice aad).val = Tls.Spec.Tls12.additionalData seq
      (recordOf rec.val).type (recordOf rec.val).version
      (rec.length - 5 - a.recordIvLength - 16) := by
    simp only [Array.to_slice, Slice.from_val]
    rw [haad, hsq, htv, hver, hplv]
  have hnn' : bs nn.val = Tls.Spec.Tls12.recordNonce a iv seq
      ((recordOf rec.val).fragment.extract 0 a.recordIvLength) := by rw [hnn, hsq, hex]
  have hbk1 := k5 explicit sealed1 (by rw [k1]) (by rw [hs1l, k2])
  have hbk0 := g5 hs (bk1 (explicit, sealed1)) (by rw [g1]) (by rw [hbk1.2, g2])
  cases r with
  | Err e =>
    have hop' : a.aead.decrypt key (bs nn.val) (bs (Array.to_slice aad).val) (bs sealed.val) =
      none := hop
    rw [hnn', haad', ← hsd, htv] at hop'
    simp only [core.result.Result.is_err, tls12.record.mac, bind_ok, if_true, WP.spec_ok]
    refine ⟨⟨seq + 1, hp, by intro v hv; simp at hv⟩, by rw [hbk0.2], ?_⟩
    rw [hop']; rfl
  | Ok u =>
    have hop' : a.aead.decrypt key (bs nn.val) (bs (Array.to_slice aad).val) (bs sealed.val) =
      some (bs (sealed1.val.take (sealed.length - 16))) := hop
    rw [hnn', haad', ← hsd, htv] at hop'
    simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, if_false]
    step as ⟨i7, hi7⟩
    refine ⟨⟨seq + 1, hp, fun _ _ => rfl⟩, by rw [hbk0.2], ?_⟩
    rw [hop']
    show _ ∧ _
    refine ⟨rfl, by rw [hi7, hH, hexv], ?_, hbig', by rw [hi7, hH, hexv, hplv]; omega⟩
    rw [hbk0.1, hbk1.1, hi7, hH, hexv, ← List.append_assoc,
      List.drop_left' (by simp only [List.length_append]; rw [show hs.val.length = 5 from by rw [show hs.val.length = hs.length from rfl, g1, hH],
        show explicit.val.length = a.recordIvLength from by rw [show explicit.val.length =
          explicit.length from rfl, k1, hexv]])]
    congr 2
    rw [hsl, hplv]

end TlsClient.Protect12P
