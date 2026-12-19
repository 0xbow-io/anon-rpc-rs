import TlsClient.Proofs.Label
import Tls.Spec.Record

/-!
# The record layer

`record.rs` against `Tls.Spec.Record`, sections 5.1 to 5.4: the content types, the receiver's
checks on a plaintext record and on a decrypted `TLSInnerPlaintext`, each with the alert the
specification raises.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.RecordP

/-- The specification's alert for the Rust's; `Unknown` has no specification name. -/
def specAlert : error.AlertDescription → Option Tls.Spec.AlertDescription
  | .CloseNotify => some .closeNotify
  | .UnexpectedMessage => some .unexpectedMessage
  | .BadRecordMac => some .badRecordMac
  | .RecordOverflow => some .recordOverflow
  | .HandshakeFailure => some .handshakeFailure
  | .BadCertificate => some .badCertificate
  | .UnsupportedCertificate => some .unsupportedCertificate
  | .CertificateRevoked => some .certificateRevoked
  | .CertificateExpired => some .certificateExpired
  | .CertificateUnknown => some .certificateUnknown
  | .IllegalParameter => some .illegalParameter
  | .UnknownCa => some .unknownCa
  | .AccessDenied => some .accessDenied
  | .DecodeError => some .decodeError
  | .DecryptError => some .decryptError
  | .ProtocolVersion => some .protocolVersion
  | .InsufficientSecurity => some .insufficientSecurity
  | .InternalError => some .internalError
  | .InappropriateFallback => some .inappropriateFallback
  | .UserCanceled => some .userCanceled
  | .MissingExtension => some .missingExtension
  | .UnsupportedExtension => some .unsupportedExtension
  | .UnrecognizedName => some .unrecognizedName
  | .BadCertificateStatusResponse => some .badCertificateStatusResponse
  | .UnknownPskIdentity => some .unknownPskIdentity
  | .CertificateRequired => some .certificateRequired
  | .GeneralError => some .generalError
  | .NoApplicationProtocol => some .noApplicationProtocol
  | .Unknown _ => none

/-- The alert an error sends, as `Error::alert` reads it. -/
def errAlert : error.Error → Option Tls.Spec.AlertDescription
  | .Local a _ => specAlert a
  | .Certificate a _ => specAlert a
  | .Bound a _ => specAlert a
  | .Provider => some .internalError
  | _ => none

/-- A Rust result agrees with the specification's: both succeed with related values, or the
Rust's error sends the alert the specification raises. -/
def Agrees {α β : Type} (rel : α → β → Prop) :
    core.result.Result α error.Error → Except Tls.Spec.AlertDescription β → Prop
  | .Ok a, .ok b => rel a b
  | .Err e, .error x => errAlert e = some x
  | _, _ => False

def specCT : record.ContentType → Tls.Spec.ContentType
  | .ChangeCipherSpec => .changeCipherSpec
  | .Alert => .alert
  | .Handshake => .handshake
  | .ApplicationData => .applicationData

theorem code_spec (t : record.ContentType) :
    record.ContentType.code t ⦃ c => c.val = (specCT t).code ⦄ := by
  cases t <;> simp [record.ContentType.code, specCT, Tls.Spec.ContentType.code]

/-- `from_code`: section 5.1's types without `invalid(0)`, which section 5 refuses. -/
theorem from_code_spec (c : Std.U8) :
    record.ContentType.from_code c ⦃ o =>
      o.map specCT = (Tls.Spec.ContentType.ofCode? c.val).filter (· ≠ .invalid) ⦄ := by
  unfold record.ContentType.from_code
  split
  · rw [WP.spec_ok]; rfl
  · rw [WP.spec_ok]; rfl
  · rw [WP.spec_ok]; rfl
  · rw [WP.spec_ok]; rfl
  · rename_i h1 h2 h3 h4
    have n20 : c.val ≠ 20 := fun h => h1 (UScalar.val_eq_imp _ _ (by rw [h]; rfl))
    have n21 : c.val ≠ 21 := fun h => h2 (UScalar.val_eq_imp _ _ (by rw [h]; rfl))
    have n22 : c.val ≠ 22 := fun h => h3 (UScalar.val_eq_imp _ _ (by rw [h]; rfl))
    have n23 : c.val ≠ 23 := fun h => h4 (UScalar.val_eq_imp _ _ (by rw [h]; rfl))
    rw [WP.spec_ok]
    simp [Tls.Spec.ContentType.ofCode?, Tls.Spec.ContentType.code, List.find?, n20, n21, n22,
      n23]
    split <;> rfl

theorem max_plaintext_spec : record.MAX_PLAINTEXT ⦃ m => m.val = 2 ^ 14 ⦄ := by
  unfold record.MAX_PLAINTEXT
  step as ⟨m, hm⟩
  case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
  case a =>
    rw [hm, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    · rfl
    · rw [Usize.size]
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]

theorem overflow_spec :
    record.overflow ⦃ e => e = .Local .RecordOverflow .RecordOverflow ⦄ := by
  simp [record.overflow]

theorem throw_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (throw e >>= f : Except ε β) = throw e := rfl

theorem unexpected_spec :
    record.unexpected_record ⦃ e => e = .Local .UnexpectedMessage .UnexpectedRecord ⦄ := by
  simp [record.unexpected_record]

/-- `check_plaintext_record`: section 5.1's receiver check on a `TLSPlaintext` header, for the
record whose type and length the header carries. -/
theorem check_plaintext_record_spec (h : record.Header) (r : Tls.Spec.Record)
    (ht : r.type = h.content_type.val) (hl : r.fragment.size = h.len.val) :
    record.check_plaintext_record h ⦃ res =>
      Agrees (fun t t' => specCT t = t') res (Tls.Spec.checkPlaintextRecord r) ⦄ := by
  unfold record.check_plaintext_record
  have hl' : r.fragment.size = (core.convert.num.FromUsizeU16.from h.len).val := by rw [hl]; simp
  simp only [lift, bind_tc_ok]
  step with max_plaintext_spec as ⟨m, hm⟩
  split
  · rename_i hgt
    have : r.fragment.size > Tls.Spec.maxPlaintextLength := by
      rw [hl', Tls.Spec.maxPlaintextLength, ← hm]; scalar_tac
    simp [record.overflow, Tls.Spec.checkPlaintextRecord, this, throw_bind]
    rfl
  · rename_i hle
    have : ¬ r.fragment.size > Tls.Spec.maxPlaintextLength := by
      rw [hl', Tls.Spec.maxPlaintextLength, ← hm]; scalar_tac
    step with from_code_spec h.content_type as ⟨o, ho⟩
    have hspec : Tls.Spec.checkPlaintextRecord r =
        (match Tls.Spec.ContentType.ofCode? r.type with
          | some t => if t = .invalid then throw .unexpectedMessage else pure t
          | none => throw .unexpectedMessage) := by
      simp only [Tls.Spec.checkPlaintextRecord, this, ite_false]
      rfl
    rw [hspec]
    rw [← ht] at ho
    generalize Tls.Spec.ContentType.ofCode? r.type = c at ho ⊢
    cases o with
    | some t =>
      simp only [WP.spec_ok]
      cases c with
      | none => simp at ho
      | some t' =>
        by_cases hi : t' = .invalid
        · simp [Option.filter, hi] at ho
        · simp [Option.filter, hi] at ho
          simp only [hi, ite_false]
          exact ho
    | none =>
      step with unexpected_spec as ⟨e, he⟩
      rw [he]
      cases c with
      | none => rfl
      | some t' =>
        by_cases hi : t' = .invalid
        · simp only [hi, ite_true]; rfl
        · simp [Option.filter, hi] at ho

theorem bs_getElem! (l : List Std.U8) (n : Nat) (h : n < l.length) :
    (bs l)[n]! = w8 l[n] := by
  rw [getElem!_pos (bs l) n (by simp; exact h), ByteArray.getElem_eq_getElem_data]
  simp [bs]

theorem lastNonzero_eq (l : List Std.U8) (j : Nat) :
    ∀ n, j ≤ n → n ≤ l.length → (∀ k, j ≤ k → k < n → l[k]! = 0#u8) →
      (j = 0 ∨ l[j - 1]! ≠ 0#u8) →
      Tls.Spec.lastNonzero (bs l) n = if j = 0 then none else some (j - 1) := by
  intro n
  induction n with
  | zero =>
    intro hj _ _ _
    have : j = 0 := by omega
    simp [Tls.Spec.lastNonzero, this]
  | succ n ih =>
    intro hjn hn hz hj
    have hb := bs_getElem! l n (by omega)
    simp only [Tls.Spec.lastNonzero]
    by_cases hjn' : j = n + 1
    · have hne : l[n]! ≠ 0#u8 := by
        rcases hj with h | h
        · omega
        · rw [hjn'] at h; simpa using h
      have : (bs l)[n]! ≠ 0 := by
        rw [hb]; intro h0; apply hne
        rw [getElem!_pos l n (by omega)]
        apply w8_inj; rw [h0]; rfl
      simp [this, hjn']
    · have hz' : l[n]! = 0#u8 := hz n (by omega) (by omega)
      have : ¬ (bs l)[n]! ≠ 0 := by
        rw [hb, ← getElem!_pos l n (by omega), hz']; simp; rfl
      simp only [this, ite_false]
      exact ih (by omega) (by omega) (fun k h1 h2 => hz k h1 (by omega)) hj

/-- The scan of section 5.4: the end of the content type's position, after which every octet is
padding. -/
theorem scan_spec (inner : Slice Std.U8) :
    record.parse_inner_plaintext_loop inner (Slice.len inner) ⦃ j =>
      j.val ≤ inner.val.length ∧ (∀ k, j.val ≤ k → k < inner.val.length → inner.val[k]! = 0#u8) ∧
      (j.val = 0 ∨ inner.val[j.val - 1]! ≠ 0#u8) ⦄ := by
  unfold record.parse_inner_plaintext_loop
  apply loop.spec_decr_nat (fun i : Std.Usize => i.val)
    (fun i => i.val ≤ inner.val.length ∧
      ∀ k, i.val ≤ k → k < inner.val.length → inner.val[k]! = 0#u8)
  · intro i ⟨hi, hz⟩
    unfold record.parse_inner_plaintext_loop.body
    split
    · rename_i hpos
      have hpos' : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step with Slice.index_usize_spec inner i1 (by simp [Slice.length]; omega) as ⟨x, hx⟩
      split
      · rename_i hx0
        simp only [WP.spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        intro k hk1 hk2
        by_cases hk : k = i1.val
        · rw [hk, getElem!_pos inner.val i1.val (by omega), ← hx, hx0]
        · exact hz k (by omega) hk2
      · rename_i hx0
        simp only [WP.spec_ok]
        refine ⟨hi, hz, Or.inr ?_⟩
        have : i.val - 1 = i1.val := by omega
        rw [this, getElem!_pos inner.val i1.val (by omega), ← hx]
        exact hx0
    · rename_i hz0
      simp only [WP.spec_ok]
      exact ⟨hi, hz, Or.inl (by scalar_tac)⟩
  · refine ⟨by simp [Slice.len], fun k h1 h2 => ?_⟩
    simp [Slice.len] at h1; omega

/-- `parse_inner_plaintext_spec` below, with the content's length inside the input and the
limit. -/
theorem parse_inner_plaintext_within (inner : Slice Std.U8) :
    record.parse_inner_plaintext inner ⦃ res =>
      Agrees (fun (tl : record.ContentType × Std.Usize) (tc : Tls.Spec.ContentType × ByteArray) =>
        (specCT tl.1 = tc.1 ∧ bs (inner.val.take tl.2.val) = tc.2) ∧
          tl.2.val < inner.val.length ∧ tl.2.val ≤ 2 ^ 14) res
        (Tls.Spec.parseInnerPlaintext (bs inner.val)) ⦄ := by
  unfold record.parse_inner_plaintext
  step with scan_spec inner as ⟨j, hj1, hj2, hj3⟩
  have hl := lastNonzero_eq inner.val j.val inner.val.length hj1 le_rfl hj2 hj3
  have hsz : (bs inner.val).size = inner.val.length := by simp
  unfold Tls.Spec.parseInnerPlaintext
  rw [hsz, hl]
  split
  · rename_i hj0
    have : j.val = 0 := by scalar_tac
    simp only [this, ite_true, WP.spec_ok]
    rfl
  · rename_i hj0
    have hj0' : j.val ≠ 0 := by scalar_tac
    simp only [hj0', ite_false]
    step as ⟨len, hlen⟩
    step with max_plaintext_spec as ⟨m, hm⟩
    have hin : len.val < inner.val.length := by omega
    have hcs : ((bs inner.val).extract 0 (j.val - 1)).size = len.val := by
      rw [bs_extract]; simp; omega
    split
    · rename_i hgt
      have : ((bs inner.val).extract 0 (j.val - 1)).size > Tls.Spec.maxPlaintextLength := by
        rw [hcs, Tls.Spec.maxPlaintextLength, ← hm]; scalar_tac
      simp only [this, ite_true, throw_bind]
      step with overflow_spec as ⟨e, he⟩
      rw [he]
      rfl
    · rename_i hle
      have : ¬ ((bs inner.val).extract 0 (j.val - 1)).size > Tls.Spec.maxPlaintextLength := by
        rw [hcs, Tls.Spec.maxPlaintextLength, ← hm]; scalar_tac
      have hmax : len.val ≤ 2 ^ 14 := by rw [← hm]; scalar_tac
      simp only [this, ite_false]
      step with Slice.index_usize_spec inner len (by simp [Slice.length]; omega) as ⟨x, hx⟩
      step with from_code_spec x as ⟨o, ho⟩
      have hxb : ((bs inner.val)[j.val - 1]!).toNat = x.val := by
        rw [bs_getElem! inner.val (j.val - 1) (by omega), w8_toNat, hx]
        congr 2; omega
      rw [hxb]
      have hcontent : (bs inner.val).extract 0 (j.val - 1) = bs (inner.val.take len.val) := by
        rw [bs_extract, hlen]
      have hcl : (bs (inner.val.take len.val)).size = len.val := by simp; omega
      rw [hcontent, hcl]
      generalize Tls.Spec.ContentType.ofCode? x.val = c at ho ⊢
      cases o with
      | some t =>
        cases c with
        | none => simp at ho
        | some t' =>
          by_cases hi : t' = .invalid
          · simp [Option.filter, hi] at ho
          · simp [Option.filter, hi] at ho
            subst ho
            simp only [hi, ite_false]
            by_cases hz : len = 0#usize
            · have hz' : len.val = 0 := by rw [hz]; rfl
              have hin' : 0 < inner.val.length := by omega
              cases t <;> simp [hz, specCT, Agrees] <;>
                first | rfl | exact ⟨rfl, by simp, by simpa using hin', by simp⟩
            · have hz' : len.val ≠ 0 := fun h => hz (UScalar.val_eq_imp _ _ (by rw [h]; rfl))
              cases t <;> simp [hz, hz', specCT, Agrees] <;> exact ⟨rfl, rfl, hin, by simpa using hmax⟩
      | none =>
        step with unexpected_spec as ⟨e, he⟩
        rw [he]
        cases c with
        | none => rfl
        | some t' =>
          by_cases hi : t' = .invalid
          · simp only [hi, ite_true]; rfl
          · simp [Option.filter, hi] at ho

/-- `parse_inner_plaintext`: section 5.4's `TLSInnerPlaintext` scan with every refusal and its
alert. The content is the first `len` octets. -/
theorem parse_inner_plaintext_spec (inner : Slice Std.U8) :
    record.parse_inner_plaintext inner ⦃ res =>
      Agrees (fun (tl : record.ContentType × Std.Usize) (tc : Tls.Spec.ContentType × ByteArray) =>
        specCT tl.1 = tc.1 ∧ bs (inner.val.take tl.2.val) = tc.2) res
        (Tls.Spec.parseInnerPlaintext (bs inner.val)) ⦄ := by
  apply WP.spec_mono (parse_inner_plaintext_within inner)
  intro res h
  cases res <;> cases hp : Tls.Spec.parseInnerPlaintext (bs inner.val) <;> rw [hp] at h
  · exact h
  · exact h.1
  · exact h
  · exact h

/-! ## The per-record nonce (section 5.3) -/

theorem toLEBytes_toNat (v : BitVec 64) (i : Nat) :
    (v.toLEBytes[i]!).toNat = v.toNat / 256 ^ i % 256 := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · have h := BitVec.toLEBytes_getElem!_testBit v i j hj
    simp only [Byte.testBit] at h
    rw [h, BitVec.getElem!_eq_testBit_toNat]
    have h256 : (256 : Nat) = 2 ^ 8 := rfl
    rw [h256, ← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [hj, Nat.add_comm, Nat.mul_comm]
  · have h1 : (v.toLEBytes[i]!).toNat < 2 ^ 8 := (v.toLEBytes[i]!).isLt
    have h2 : v.toNat / 256 ^ i % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The octet `k` of `to_be_bytes`, most significant first. -/
theorem be_byte (seq : Std.U64) (k : Nat) (hk : k < 8) :
    (w8 ((seq.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8))[k]!)).toNat =
      seq.val / 256 ^ (7 - k) % 256 := by
  have hlen : seq.bv.toLEBytes.length = 8 := by rw [BitVec.toLEBytes_length]
  have hlen' : (seq.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)).length = 8 := by
    simp [BitVec.toBEBytes, hlen]
  rw [getElem!_pos _ k (by rw [hlen']; exact hk)]
  simp only [List.getElem_map, BitVec.toBEBytes, List.getElem_reverse, w8_toNat]
  have e : ∀ h, seq.bv.toLEBytes[seq.bv.toLEBytes.length - 1 - k]'h = seq.bv.toLEBytes[7 - k]! := by
    intro h
    rw [getElem!_pos _ _ (by omega)]
    congr 1; omega
  show (seq.bv.toLEBytes[seq.bv.toLEBytes.length - 1 - k]'_).toNat = _
  rw [e, toLEBytes_toNat]
  rfl

theorem nonce_loop_spec (iv : Array Std.U8 12#usize) (s : Array Std.U8 8#usize) :
    record.nonce_loop iv s 0#usize ⦃ n => ∀ k, k < 12 →
      n.val[k]! = if 4 ≤ k then iv.val[k]! ^^^ s.val[k - 4]! else iv.val[k]! ⦄ := by
  have hivl : iv.val.length = 12 := by simp
  have hsl : s.val.length = 8 := by simp
  unfold record.nonce_loop
  apply loop.spec_decr_nat (fun x : Array Std.U8 12#usize × Std.Usize => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ ∀ k, k < 12 →
      x.1.val[k]! = if 4 ≤ k ∧ k < 4 + x.2.val then iv.val[k]! ^^^ s.val[k - 4]! else iv.val[k]!)
  · rintro ⟨n, i⟩ ⟨hi, hn⟩
    simp only at hi hn ⊢
    unfold record.nonce_loop.body
    split
    · rename_i hlt
      have hlt' : i.val < 8 := by scalar_tac
      step with Array.index_usize_spec s i (by simp; omega) as ⟨x, hx⟩
      simp only [suite.IV_LEN]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with Array.index_usize_spec n i3 (by simp; omega) as ⟨y, hy⟩
      simp only [lift]
      step with Array.update_spec n i3 (y ^^^ x) (by simp; omega) as ⟨a, ha⟩
      step as ⟨i6, hi6⟩
      refine ⟨by omega, ?_, by omega⟩
      intro k hk
      rw [ha, Array.set_val_eq]
      by_cases hki : k = i3.val
      · rw [hki, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hy, hx,
          ← getElem!_pos n.val i3.val (by simp; omega), hn i3.val (by omega)]
        have h1 : ¬ (4 ≤ i3.val ∧ i3.val < 4 + i.val) := by omega
        have h2 : 4 ≤ i3.val ∧ i3.val < 4 + i6.val := by omega
        rw [ite_of_neg h1, ite_of_pos h2, ← getElem!_pos s.val i.val (by omega)]
        congr 2; omega
      · rw [getElem!_set_ne' _ _ _ _ (Ne.symm hki), hn k hk]
        by_cases hk4 : 4 ≤ k ∧ k < 4 + i.val
        · rw [ite_of_pos hk4, ite_of_pos (by omega)]
        · rw [ite_of_neg hk4, ite_of_neg (by omega)]
    · rename_i hge
      have : i.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      intro k hk
      rw [hn k hk]
      by_cases hk4 : 4 ≤ k
      · rw [ite_of_pos ⟨hk4, by omega⟩, ite_of_pos hk4]
      · rw [ite_of_neg (by omega), ite_of_neg hk4]
  · refine ⟨by simp, fun k hk => ?_⟩
    rw [ite_of_neg (by simp)]

/-- `nonce`: section 5.3's per-record nonce, the sequence number left-padded to `iv_length` and
exclusive-ored with the IV. -/
theorem nonce_spec (iv : Array Std.U8 12#usize) (seq : Std.U64) :
    record.nonce iv seq ⦃ n =>
      bs n.val = Aead.Spec.Tls13.perRecordNonce (bs iv.val) (UInt64.ofNat seq.val) ⦄ := by
  unfold record.nonce
  step as ⟨s, hs⟩
  apply WP.spec_mono (nonce_loop_spec iv s)
  intro n hn
  apply ByteArray.ext
  apply Array.ext
  · simp only [bs, Aead.Spec.Tls13.perRecordNonce, Aead.Spec.xorBytes, Array.size_ofFn,
      List.size_toArray, List.length_map]
    simp [ByteArray.size, Aead.Spec.zeros, Aead.Spec.numToBeBytes, ByteArray.data_append]
  · intro k h1 h2
    have hk : k < 12 := by simpa [bs] using h1
    have hnk : n.val[k]'(by simp; omega) = n.val[k]! := (getElem!_pos _ _ _).symm
    have hivk : iv.val[k]! = iv.val[k]'(by simp; omega) := getElem!_pos _ _ _
    have hsk := be_byte seq (k - 4)
    rw [← hs] at hsk
    have hw : ∀ x y : Std.U8, w8 (x ^^^ y) = w8 x ^^^ w8 y := fun _ _ => rfl
    simp only [bs, Aead.Spec.Tls13.perRecordNonce, Aead.Spec.xorBytes, Array.getElem_ofFn,
      List.getElem_toArray, List.getElem_map, hnk, hn k hk]
    have hivs : (⟨(List.map w8 iv.val).toArray⟩ : ByteArray).size = 12 := by
      simp [ByteArray.size]
    have hget : (⟨(List.map w8 iv.val).toArray⟩ : ByteArray).get! k = w8 iv.val[k]! := by
      show ((List.map w8 iv.val).toArray)[k]! = _
      rw [getElem!_pos _ _ (by simp; omega), hivk]
      simp
    have hzs : (Aead.Spec.zeros 4).size = 4 := by simp [Aead.Spec.zeros, ByteArray.size]
    have hpre : ∀ h, (Aead.Spec.zeros ((⟨(List.map w8 iv.val).toArray⟩ : ByteArray).size - 8) ++
        Aead.Spec.numToBeBytes (UInt64.ofNat seq.val).toNat 8).get k h =
        if 4 ≤ k then UInt8.ofNat (seq.val / 256 ^ (7 - (k - 4))) else 0 := by
      intro h
      show (Aead.Spec.zeros _ ++ Aead.Spec.numToBeBytes _ 8)[k] = _
      simp only [hivs]
      have hseq : (UInt64.ofNat seq.val).toNat = seq.val := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac)]
      simp only [hseq]
      by_cases h4 : 4 ≤ k
      · rw [ByteArray.getElem_append_right (by rw [hzs]; omega), ite_of_pos h4]
        simp [Aead.Spec.numToBeBytes, hzs, ByteArray.getElem_eq_getElem_data]
      · rw [ByteArray.getElem_append_left (by rw [hzs]; omega), ite_of_neg h4]
        simp [Aead.Spec.zeros, ByteArray.getElem_eq_getElem_data]
    rw [hpre, hget]
    by_cases h4 : 4 ≤ k
    · rw [ite_of_pos h4, ite_of_pos h4, hw, UInt8.xor_comm]
      congr 1
      apply UInt8.toNat_inj.mp
      rw [hsk (by omega), UInt8.toNat_ofNat']
    · rw [ite_of_neg h4, ite_of_neg h4, UInt8.zero_xor]

/-! ## Framing and the sequence number (sections 5.1 to 5.3) -/

theorem w8_bv (x : BitVec 8) : w8 (UScalar.mk (ty := .U8) x) = UInt8.ofNat x.toNat := by
  rw [w8_ofNat]; rfl

theorem u16_bytes (x : Std.U16) :
    (core.num.U16.to_be_bytes x).val.map w8 = (Tls.Spec.u16 x.val).data.toList := by
  rw [Tls.Spec.u16, TlsClient.LabelP.uintBytes_two]
  simp only [core.num.U16.to_be_bytes, Array.from_val, TlsClient.LabelP.u16_be, List.map_cons,
    List.map_nil, w8_bv]
  simp only [BitVec.toNat_ofNat, List.cons.injEq, and_true]
  constructor <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;> omega

/-- `Header::bytes`: section 5.1's record header, the first five octets of `encodeRecord`. -/
theorem header_bytes_spec (h : record.Header) (frag : ByteArray) (hf : frag.size = h.len.val) :
    record.Header.bytes h ⦃ a =>
      bs a.val ++ frag = Tls.Spec.encodeRecord h.content_type.val h.version.val frag ⦄ := by
  unfold record.Header.bytes
  simp only [lift]
  have hv := u16_bytes h.version
  have hlb := u16_bytes h.len
  have hvl : (core.num.U16.to_be_bytes h.version).val.length = 2 := by simp
  have hil : (core.num.U16.to_be_bytes h.len).val.length = 2 := by simp
  step with Array.index_usize_spec (core.num.U16.to_be_bytes h.version) 0#usize (by simp)
    as ⟨i1, hi1⟩
  step with Array.index_usize_spec (core.num.U16.to_be_bytes h.version) 1#usize (by simp)
    as ⟨i2, hi2⟩
  step with Array.index_usize_spec (core.num.U16.to_be_bytes h.len) 0#usize (by simp) as ⟨i3, hi3⟩
  step with Array.index_usize_spec (core.num.U16.to_be_bytes h.len) 1#usize (by simp) as ⟨i4, hi4⟩
  have hv' : (Tls.Spec.u16 h.version.val).data.toList = [w8 i1, w8 i2] := by
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hvl
    rw [← hv, hi1, hi2]
    simp [hab]
  have hi' : (Tls.Spec.u16 frag.size).data.toList = [w8 i3, w8 i4] := by
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hil
    rw [hf, ← hlb, hi3, hi4]
    simp [hab]
  apply ByteArray.ext
  apply Array.ext'
  simp only [Tls.Spec.encodeRecord, ByteArray.toList_data_append, hv', hi', Tls.Spec.u8,
    TlsClient.LabelP.uintBytes_one, bs, Array.make, ← w8_ofNat]
  simp

/-- `next_nonce`: section 5.3's nonce for the current sequence number, which then advances; the
record numbered 2^64 - 1 is the key's last ("If a TLS implementation would need to wrap a sequence
number, it MUST either rekey (Section 4.7.3) or terminate the connection"), and every call after
it returns nothing. -/
theorem next_nonce_spec {K : Type} (inst : provider.RecordKey K) (self : record.Protection K) :
    record.Protection.next_nonce inst self ⦃ r =>
      match r.1 with
      | some n => self.exhausted = false ∧
        bs n.val = Aead.Spec.Tls13.perRecordNonce (bs self.iv.val) (UInt64.ofNat self.seq.val) ∧
        r.2.key = self.key ∧ r.2.iv = self.iv ∧
        (if self.seq.val = Tls.Spec.maxSequenceNumber then r.2.exhausted = true ∧ r.2.seq = self.seq
          else r.2.exhausted = false ∧ r.2.seq.val = self.seq.val + 1)
      | none => self.exhausted = true ∧ r.2 = self ⦄ := by
  have hmax : record.MAX_SEQUENCE.val = Tls.Spec.maxSequenceNumber := by
    simp [record.MAX_SEQUENCE, Tls.Spec.maxSequenceNumber, U64.rMax]
  unfold record.Protection.next_nonce
  split
  · rename_i hx
    rw [WP.spec_ok]
    exact ⟨hx, rfl⟩
  · rename_i hx
    have hx' : self.exhausted = false := by simpa using hx
    step with nonce_spec self.iv self.seq as ⟨n, hn⟩
    split
    · rename_i hm
      have : self.seq.val = Tls.Spec.maxSequenceNumber := by
        rw [hm, hmax]
      rw [WP.spec_ok]
      exact ⟨hx', hn, rfl, rfl, by rw [ite_of_pos this]; exact ⟨rfl, rfl⟩⟩
    · rename_i hm
      have : self.seq.val ≠ Tls.Spec.maxSequenceNumber := by
        intro h; apply hm; apply UScalar.val_eq_imp; rw [h, hmax]
      have hlt : self.seq.val + 1 ≤ U64.max := by
        have := self.seq.hBounds
        simp [Tls.Spec.maxSequenceNumber, U64.max, U64.numBits] at *
        omega
      step as ⟨i, hi⟩
      exact ⟨hx', hn, by rw [ite_of_neg this]; exact ⟨hx', hi⟩⟩

end TlsClient.RecordP
