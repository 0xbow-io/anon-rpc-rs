import TlsClient.Proofs.Record
import TlsClient.Proofs.Extensions

/-!
# Record protection (RFC 9846 sections 5.2 to 5.4)

`Protection::seal` and `Protection::open` against `Tls.Spec.protectRecord` and
`Tls.Spec.deprotectRecord`, for any provider whose record key computes the suite's AEAD.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.ProtectP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP

/-! ## Segments of a buffer -/

theorem append_cancel {a b z : ByteArray} (h : a ++ z = b ++ z) : a = b := by
  have h := congrArg (fun x : ByteArray => x.data.toList) h
  simp only [ByteArray.data_append, Array.toList_append] at h
  exact ByteArray.ext (Array.toList_inj.mp (List.append_cancel_right h))

theorem setSlice_mid {α : Type} (a m c m' : List α) (o : Nat) (ho : o = a.length)
    (hm : m.length = m'.length) : (a ++ m ++ c).setSlice! o m' = a ++ m' ++ c := by
  subst ho
  simp only [List.setSlice!, List.append_assoc]
  rw [List.take_left, Nat.min_eq_left (by simp; omega), List.take_of_length_le (le_refl _), ← hm,
    ← List.drop_drop, List.drop_left, List.drop_left]

theorem slice_mid {α : Type} (a m c : List α) (o e : Nat) (ho : o = a.length)
    (he : e = a.length + m.length) : (a ++ m ++ c).slice o e = m := by
  subst ho he
  simp only [List.slice, List.append_assoc]
  rw [List.drop_left, Nat.add_sub_cancel_left, List.take_left]

/-! ## What a provider's record key computes -/

/-- The record key `k` computes the AEAD of suite `s` under `key` (section 5.2), for the lengths a
record has. A provider states this for each key its `record_key` returns. -/
structure KeyRep {K : Type} (I : provider.RecordKey K) (s : Tls.Spec.CipherSuite)
    (key : ByteArray) (k : K) : Prop where
  seals : ∀ n aad buf tag, aad.length = 5 → buf.length ≤ 2 ^ 14 + 1 →
    I.«seal» k n aad buf tag ⦃ x => x.2.1.length = buf.length ∧ match x.1 with
      | .Ok _ => s.aead.encrypt key (bs n.val) (bs aad.val) (bs buf.val) =
          some (bs x.2.1.val ++ bs x.2.2.val)
      | .Err _ => s.aead.encrypt key (bs n.val) (bs aad.val) (bs buf.val) = none ⦄
  opens : ∀ n aad buf, aad.length = 5 → 16 ≤ buf.length → buf.length ≤ 2 ^ 14 + 256 →
    I.«open» k n aad buf ⦃ x => x.2.length = buf.length ∧ match x.1 with
      | .Ok _ => s.aead.decrypt key (bs n.val) (bs aad.val) (bs buf.val) =
          some (bs (x.2.val.take (buf.length - 16)))
      | .Err _ => s.aead.decrypt key (bs n.val) (bs aad.val) (bs buf.val) = none ⦄

/-- `p` protects one direction under `key` and `iv`, and `seq` is the next record's sequence
number: `2^64` once the last has been used. -/
structure ProtRep {K : Type} (I : provider.RecordKey K) (s : Tls.Spec.CipherSuite)
    (key iv : ByteArray) (seq : Nat) (p : record.Protection K) : Prop where
  key : KeyRep I s key p.key
  iv : bs p.iv.val = iv
  seq : seq = if p.exhausted then 2 ^ 64 else p.seq.val

theorem seq_lt (x : Std.U64) : x.val < 2 ^ 64 := by
  have := x.hBounds; simpa using this

/-- `next_nonce` uses the next sequence number, or finds that none is left. -/
theorem next_spec {K : Type} {I : provider.RecordKey K} {s : Tls.Spec.CipherSuite}
    {key iv : ByteArray} {seq : Nat} {p : record.Protection K} (h : ProtRep I s key iv seq p) :
    record.Protection.next_nonce I p ⦃ r => match r.1 with
      | some n => seq ≤ Tls.Spec.maxSequenceNumber ∧
        bs n.val = Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq) ∧
        ProtRep I s key iv (seq + 1) r.2
      | none => Tls.Spec.maxSequenceNumber < seq ∧ r.2 = p ⦄ := by
  have hm : Tls.Spec.maxSequenceNumber = 2 ^ 64 - 1 := rfl
  apply WP.spec_mono (next_nonce_spec I p)
  rintro ⟨o, p'⟩ hn
  cases o with
  | none =>
    obtain ⟨hx, hp⟩ := hn
    refine ⟨?_, hp⟩
    rw [h.seq, hx, hm]; simp
  | some n =>
    obtain ⟨hx, hb, hk, hi, hs⟩ := hn
    have hq : seq = p.seq.val := by rw [h.seq, hx]; simp
    have := seq_lt p.seq
    refine ⟨by omega, by rw [hb, h.iv, hq], ⟨by rw [hk]; exact h.key, by rw [hi]; exact h.iv, ?_⟩⟩
    split at hs
    · rename_i he
      obtain ⟨h1, h2⟩ := hs
      simp only at h1; rw [h1]; simp; omega
    · obtain ⟨h1, h2⟩ := hs
      simp only at h1 h2; rw [h1, hq, h2]; simp

/-! ## The header -/

/-- A record's octets, as the specification reads them. -/
def recordOf (l : List Std.U8) : Tls.Spec.Record :=
  { type := (l[0]!).val
    version := (l[1]!).val * 256 + (l[2]!).val
    fragment := bs (l.drop 5) }

theorem header_read_spec (b : Slice Std.U8) (h : 5 ≤ b.length) :
    record.Header.read b ⦃ h => h.content_type = b.val[0]! ∧
      h.version.val = (b.val[1]!).val * 256 + (b.val[2]!).val ∧
      h.len.val = (b.val[3]!).val * 256 + (b.val[4]!).val ⦄ := by
  unfold record.Header.read
  simp only [lift, bind_ok]
  step as ⟨i, h0⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  simp only [Slice.length] at h
  have g : ∀ n (hn : n < b.val.length), b.val[n] = b.val[n]! := fun n hn => by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl
  have e1 := from_be2 i1 i2 (by simp)
  have e2 := from_be2 i4 i5 (by simp)
  refine ⟨by rw [h0]; exact g _ _, ?_, ?_⟩
  · rw [e1, h1, h2, Nat.mul_comm]; simp only [g]
  · rw [e2, h4, h5, Nat.mul_comm]; simp only [g]

theorem u8_octet (a : Std.U8) : Tls.Spec.u8 a.val = bs [a] := by
  apply Eq.symm; apply bs_eq_of_data; rw [Tls.Spec.u8, TlsClient.LabelP.uintBytes_one]
  simp [w8_ofNat]

theorem u16_octets (x y : Std.U8) : Tls.Spec.u16 (x.val * 256 + y.val) = bs [x, y] := by
  have hx := x.hBounds; have hy := y.hBounds
  simp at hx hy
  apply Eq.symm; apply bs_eq_of_data
  rw [Tls.Spec.u16, TlsClient.LabelP.uintBytes_two]
  simp only [List.map_cons, List.map_nil, w8_ofNat, List.cons.injEq, and_true]
  constructor <;> apply UInt8.toNat_inj.mp <;> simp only [UInt8.toNat_ofNat'] <;> omega

/-- The five header octets are the specification's, so the additional data is what section 5.2
authenticates. -/
theorem header_octets (l : List Std.U8) (h : 5 ≤ l.length)
    (hl : (l[3]!).val * 256 + (l[4]!).val = l.length - 5) :
    Tls.Spec.u8 (recordOf l).type ++ Tls.Spec.u16 (recordOf l).version ++
      Tls.Spec.u16 (recordOf l).fragment.size = bs (l.take 5) := by
  obtain ⟨a, b, c, d, e, t, rfl⟩ : ∃ a b c d e t, l = a :: b :: c :: d :: e :: t := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
    all_goals first
      | exact ⟨_, _, _, _, _, _, rfl⟩
      | (exfalso; simp only [List.length_cons, List.length_nil] at h; omega)
  have hf : (recordOf (a :: b :: c :: d :: e :: t)).fragment.size = d.val * 256 + e.val := by
    simp [recordOf] at hl ⊢; omega
  rw [hf, u16_octets]
  simp only [recordOf, List.getElem!_cons_zero, List.getElem!_cons_succ, u16_octets]
  rw [u8_octet, ← bs_append, ← bs_append]; rfl

/-! ## Opening -/

theorem max_ciphertext_spec : record.MAX_CIPHERTEXT ⦃ m => m.val = 2 ^ 14 + 256 ⦄ := by
  unfold record.MAX_CIPHERTEXT
  step as ⟨a, ha⟩
  case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have : a.val = 2 ^ 14 := by
    rw [ha, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    · rfl
    · rw [Usize.size]
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
  step as ⟨m, hm⟩
  omega

/-- `deprotectRecord` as a chain of refusals. -/
theorem deprotect_eq (s : Tls.Spec.CipherSuite) (key iv : ByteArray) (seq : Nat)
    (r : Tls.Spec.Record) : Tls.Spec.deprotectRecord s key iv seq r =
      if 2 ^ 14 + 256 < r.fragment.size then .error .recordOverflow
      else if r.type ≠ 23 then .error .unexpectedMessage
      else if seq > Tls.Spec.maxSequenceNumber ∨ iv.size ≠ s.ivLength then .error .badRecordMac
      else match s.aead.decrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq))
          (Tls.Spec.u8 r.type ++ Tls.Spec.u16 r.version ++ Tls.Spec.u16 r.fragment.size)
          r.fragment with
        | some inner => Tls.Spec.parseInnerPlaintext inner
        | none => .error .badRecordMac := by
  unfold Tls.Spec.deprotectRecord
  by_cases h1 : 2 ^ 14 + 256 < r.fragment.size
  · rw [ite_of_pos (show r.fragment.size > Aead.Spec.Tls13.maxCiphertextLength from h1),
      ite_of_pos h1]; rfl
  rw [ite_of_neg (show ¬ r.fragment.size > Aead.Spec.Tls13.maxCiphertextLength from h1),
    ite_of_neg h1]
  by_cases h2 : r.type ≠ 23
  · rw [ite_of_pos (show r.type ≠ Tls.Spec.ContentType.applicationData.code from h2),
      ite_of_pos h2]; rfl
  rw [ite_of_neg (show ¬ r.type ≠ Tls.Spec.ContentType.applicationData.code from h2),
    ite_of_neg h2]
  by_cases h3 : seq > Tls.Spec.maxSequenceNumber ∨ iv.size ≠ s.ivLength
  · rw [ite_of_pos h3, ite_of_pos h3]; rfl
  rw [ite_of_neg h3, ite_of_neg h3]
  show (match s.aead.decrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq))
      (Tls.Spec.u8 r.type ++ Tls.Spec.u16 r.version ++ Tls.Spec.u16 r.fragment.size)
      r.fragment with
    | some inner => Tls.Spec.parseInnerPlaintext inner
    | _ => throw Tls.Spec.AlertDescription.badRecordMac) = _
  cases s.aead.decrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq))
      (Tls.Spec.u8 r.type ++ Tls.Spec.u16 r.version ++ Tls.Spec.u16 r.fragment.size)
      r.fragment <;> rfl

/-- `Protection::open`: `deprotectRecord` of the one record in the buffer, with its alert on a
refusal. The content is the octets after the header, in place. -/
theorem open_spec {K : Type} {I : provider.RecordKey K} {s : Tls.Spec.CipherSuite}
    {key iv : ByteArray} {seq : Nat} {p : record.Protection K} (h : ProtRep I s key iv seq p)
    (hiv : iv.size = s.ivLength) (rec : Slice Std.U8) (h5 : 5 ≤ rec.length)
    (hl : (rec.val[3]!).val * 256 + (rec.val[4]!).val = rec.length - 5) :
    record.Protection.open I p rec ⦃ x =>
      (∃ seq', ProtRep I s key iv seq' x.2.1 ∧ ∀ a, x.1 = .Ok a → seq' = seq + 1) ∧
      x.2.2.length = rec.length ∧
      Agrees (fun (tl : record.ContentType × Std.Usize) (tc : Tls.Spec.ContentType × ByteArray) =>
        specCT tl.1 = tc.1 ∧ bs ((x.2.2.val.drop 5).take tl.2.val) = tc.2 ∧
          tl.2.val + 22 ≤ rec.length ∧ tl.2.val ≤ 2 ^ 14) x.1
        (Tls.Spec.deprotectRecord s key iv seq (recordOf rec.val)) ⦄ := by
  have hH : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  have hT : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  have hfs : (recordOf rec.val).fragment.size = rec.length - 5 := by simp [recordOf]
  have hoct := header_octets rec.val h5 hl
  unfold record.Protection.open
  step with header_read_spec rec h5 as ⟨hd, ht, hv, hlen⟩
  simp only [lift, bind_ok]
  have hlv : (core.convert.num.FromUsizeU16.from hd.len).val = rec.length - 5 := by
    simp only [← hl, ← hlen]; simp
  generalize core.convert.num.FromUsizeU16.from hd.len = len at hlv ⊢
  step as ⟨i1, hi1⟩
  rw [(massert_ok _).mpr (show Slice.len rec = i1 from by apply UScalar.val_eq_imp; rw [hi1, hH, hlv]; simp only [Slice.length] at h5 ⊢; simp; omega)]
  simp only [bind_ok]
  step with max_ciphertext_spec as ⟨i2, hi2⟩
  rw [deprotect_eq, hoct, hfs]
  have htv : (recordOf rec.val).type = hd.content_type.val := by rw [ht]; rfl
  have hab : s.aead.tagLen = 16 := by cases s <;> rfl
  by_cases hbig : 2 ^ 14 + 256 < rec.length - 5
  · rw [ite_of_pos (show len > i2 from by scalar_tac), ite_of_pos hbig]
    step with overflow_spec as ⟨e, he⟩
    subst he
    exact ⟨⟨seq, h, by intro a ha; simp at ha⟩, rfl⟩
  rw [ite_of_neg (show ¬ len > i2 from by scalar_tac), ite_of_neg hbig]
  step with code_spec as ⟨i3, hi3⟩
  have hi3 : i3.val = 23 := hi3
  by_cases htype : hd.content_type = i3
  swap
  · have hne : (recordOf rec.val).type ≠ 23 := by
      rw [htv]; intro hc; apply htype; apply UScalar.val_eq_imp; rw [hi3, hc]
    rw [ite_of_pos (show (hd.content_type != i3) = true from by simp [htype]), ite_of_pos hne]
    step with unexpected_spec as ⟨e, he⟩
    subst he
    exact ⟨⟨seq, h, by intro a ha; simp at ha⟩, rfl⟩
  have heq : ¬ (recordOf rec.val).type ≠ 23 := by rw [htv, htype, hi3]; simp
  rw [ite_of_neg (show ¬ (hd.content_type != i3) = true from by simp [htype]), ite_of_neg heq]
  by_cases hshort : rec.length - 5 < 16
  · rw [ite_of_pos (show len < suite.TAG_LEN from by scalar_tac)]
    simp only [WP.spec_ok]
    refine ⟨⟨seq, h, by intro a ha; simp at ha⟩, trivial, ?_⟩
    split
    · rfl
    · have : s.aead.decrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq))
          (bs (rec.val.take 5)) (recordOf rec.val).fragment = none := by
        unfold Aead.Spec.Rfc5116.Algorithm.decrypt
        rw [ite_of_pos]; rw [hab, hfs]; omega
      rw [this]; rfl
  rw [ite_of_neg (show ¬ len < suite.TAG_LEN from by scalar_tac)]
  step with next_spec h as ⟨o, p', hn⟩
  cases o with
  | none =>
    obtain ⟨hx, hp⟩ := hn
    show ok _ ⦃ _ ⦄
    rw [WP.spec_ok]
    refine ⟨⟨seq, by rw [hp]; exact h, by intro a ha; simp at ha⟩, rfl, ?_⟩
    rw [ite_of_pos (Or.inl hx)]; rfl
  | some n =>
    obtain ⟨hx, hb, hp⟩ := hn
    rw [ite_of_neg (by rintro (hc | hc); · exact absurd hc (by omega)
                       · exact hc hiv)]
    step as ⟨aad, rest, back, ha1, ha2, ha3, ha4, hback⟩
    rw [hH] at ha1 ha2 ha3 ha4
    simp only [hH] at hback
    step with hp.key.opens n aad rest ha1 (by omega) (by omega) as ⟨res, rest1, hr, hop⟩
    have hrb : bs rest.val = (recordOf rec.val).fragment := by rw [ha4]; rfl
    have hop' : match res with
        | .Ok _ => s.aead.decrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq))
            (bs (rec.val.take 5)) (recordOf rec.val).fragment =
            some (bs (rest1.val.take (rest.length - 16)))
        | .Err _ => s.aead.decrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq))
            (bs (rec.val.take 5)) (recordOf rec.val).fragment = none := by
      rw [← hrb, ← ha3, ← hb]
      cases res <;> exact hop
    obtain ⟨hbk, hbl⟩ := hback aad rest1 ha1 (by rw [hr]; exact ha2)
    cases res with
    | Err pe =>
      simp only at hop'
      rw [hop']
      simp only [core.result.Result.map_err,
        record.Protection.open.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once]
      question
      exact ⟨⟨seq + 1, hp, by intro a ha; simp at ha⟩, hbl, rfl⟩
    | Ok u =>
      simp only at hop'
      rw [hop']
      simp only [core.result.Result.map_err_ok]
      question
      step as ⟨i4, hi4⟩
      step as ⟨t, ht'⟩
      step with parse_inner_plaintext_within t as ⟨r2, hr2⟩
      refine ⟨⟨seq + 1, hp, fun _ _ => rfl⟩, hbl, ?_⟩
      have htl : t.val = rest1.val.take (rest.length - 16) := by
        rw [ht', List.slice]; simp only [List.drop_zero]; congr 1; omega
      have hd5 : (back (aad, rest1)).val.drop 5 = rest1.val := by
        rw [hbk, List.drop_left' ha1]
      rw [hd5, ← htl]
      cases r2 with
      | Err e =>
        cases hpi : Tls.Spec.parseInnerPlaintext (bs t.val) <;> rw [hpi] at hr2 <;> exact hr2
      | Ok a =>
        cases hpi : Tls.Spec.parseInnerPlaintext (bs t.val) with
        | error e => rw [hpi] at hr2; exact hr2
        | ok b =>
          rw [hpi] at hr2
          obtain ⟨h1, h2, h3, h4⟩ := hr2
          rw [htl, List.length_take] at h3
          refine ⟨h1, ?_, by omega, h4⟩
          rw [← h2, htl, List.take_take]
          congr 2
          omega

/-! ## Sealing -/

theorem fill_u8 (s : Slice Std.U8) (v : Std.U8) :
    core.slice.Slice.fill core.clone.CloneU8 s v ⦃ t => t.val = List.replicate s.length v ⦄ := by
  apply WP.spec_mono (core.slice.Slice.fill.spec core.clone.CloneU8 s v (by
    simp [core.clone.CloneU8]))
  intro t ht; exact ht.2

theorem inner_size (content : ByteArray) (x : UInt8) (padding : Nat) :
    (Aead.Spec.Tls13.innerPlaintext content x padding).size = content.size + 1 + padding := by
  unfold Aead.Spec.Tls13.innerPlaintext
  rw [ByteArray.size_append, ByteArray.size_push]
  congr 1
  exact Array.size_replicate

/-- `protectRecord` as a chain of refusals. -/
theorem protect_eq (s : Tls.Spec.CipherSuite) (key iv : ByteArray) (seq : Nat)
    (t : Tls.Spec.ContentType) (content : ByteArray) (padding : Nat) (hiv : iv.size = s.ivLength) :
    Tls.Spec.protectRecord s key iv seq t content padding =
      if Tls.Spec.maxSequenceNumber < seq ∨ 2 ^ 14 < content.size + padding then none
      else
        let inner := Aead.Spec.Tls13.innerPlaintext content (UInt8.ofNat t.code) padding
        let header := Aead.Spec.Tls13.additionalData (inner.size + 16)
        (s.aead.encrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq)) header
          inner).map (header ++ ·) := by
  have hsz : (Aead.Spec.Tls13.innerPlaintext content (UInt8.ofNat t.code) padding).size =
      content.size + 1 + padding := inner_size _ _ _
  have hab : s.aeadSuite.aead.tagLen = 16 := by cases s <;> rfl
  have hi : iv.size = Aead.Spec.Tls13.ivLength s.aeadSuite.aead := hiv
  have hm : Aead.Spec.Tls13.maxInnerPlaintextLength = 2 ^ 14 + 1 := rfl
  unfold Tls.Spec.protectRecord Aead.Spec.Tls13.protect
  simp only [hsz, hab, hm]
  by_cases h1 : Tls.Spec.maxSequenceNumber < seq
  · rw [ite_of_pos h1, ite_of_pos (Or.inl h1)]
  rw [ite_of_neg h1]
  by_cases h2 : 2 ^ 14 < content.size + padding
  · rw [ite_of_pos (Or.inr (by omega)), ite_of_pos (Or.inr h2)]; rfl
  rw [ite_of_neg (by rintro (h | h); · exact h hi
                     · omega), ite_of_neg (by rintro (h | h); · exact h1 h
                                              · exact h2 h)]
  show _ = Option.map _ (s.aeadSuite.aead.encrypt _ _ _ _)
  cases s.aeadSuite.aead.encrypt key (Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq))
    (Aead.Spec.Tls13.additionalData (content.size + 1 + padding + 16))
    (Aead.Spec.Tls13.innerPlaintext content (UInt8.ofNat t.code) padding) <;> rfl

theorem additional_eq (n : Nat) : Aead.Spec.Tls13.additionalData n =
    Tls.Spec.u8 23 ++ Tls.Spec.u16 0x0303 ++ Tls.Spec.u16 n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [ByteArray.data_append, Array.toList_append, Tls.Spec.u8, Tls.Spec.u16,
    TlsClient.LabelP.uintBytes_one, TlsClient.LabelP.uintBytes_two, Aead.Spec.Tls13.additionalData]
  rfl

/-- `Protection::seal`: `protectRecord` of the content in the buffer, written over the first octets
of the buffer. It refuses what the specification does, an inner plaintext over the limit or an
exhausted sequence number. -/
theorem seal_spec {K : Type} {I : provider.RecordKey K} {s : Tls.Spec.CipherSuite}
    {key iv : ByteArray} {seq : Nat} {p : record.Protection K} (h : ProtRep I s key iv seq p)
    (hiv : iv.size = s.ivLength) (t : record.ContentType) (buf : Slice Std.U8)
    (n padding : Std.Usize) (hb : n.val + padding.val + 22 ≤ buf.length) :
    record.Protection.seal I p t buf n padding ⦃ x =>
      x.2.2.length = buf.length ∧ match x.1 with
      | .Ok total => total.val = n.val + padding.val + 22 ∧
        ProtRep I s key iv (seq + 1) x.2.1 ∧
        Tls.Spec.protectRecord s key iv seq (specCT t) (bs ((buf.val.drop 5).take n.val))
          padding.val = some (bs (x.2.2.val.take total.val)) ∧
        x.2.2.val.drop total.val = buf.val.drop total.val
      | .Err e => Tls.Spec.protectRecord s key iv seq (specCT t)
          (bs ((buf.val.drop 5).take n.val)) padding.val = none ∧
        (∃ seq', ProtRep I s key iv seq' x.2.1) ∧
        (2 ^ 14 < n.val + padding.val ∨ Tls.Spec.maxSequenceNumber < seq ∨ e = .Provider) ⦄ := by
  have hH : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
  have hT : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  obtain ⟨hd, c, z, pad, tg, rest, hbuf, l1, l2, l3, l4, l5⟩ : ∃ hd c z pad tg rest,
      buf.val = hd ++ (c ++ (z ++ (pad ++ (tg ++ rest)))) ∧ hd.length = 5 ∧ c.length = n.val ∧
      z.length = 1 ∧ pad.length = padding.val ∧ tg.length = 16 := by
    simp only [Slice.length] at hb
    refine ⟨buf.val.take 5, (buf.val.drop 5).take n.val, (buf.val.drop (5 + n.val)).take 1,
      (buf.val.drop (6 + n.val)).take padding.val,
      (buf.val.drop (6 + n.val + padding.val)).take 16,
      buf.val.drop (22 + n.val + padding.val), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have q : ∀ (a b : Nat), buf.val.drop a = (buf.val.drop a).take b ++ buf.val.drop (a + b) := by
        intro a b; rw [← List.drop_drop, List.take_append_drop]
      conv_lhs => rw [← List.take_append_drop 5 buf.val, q 5 n.val, q (5 + n.val) 1,
        show 5 + n.val + 1 = 6 + n.val from by omega, q (6 + n.val) padding.val,
        q (6 + n.val + padding.val) 16,
        show 6 + n.val + padding.val + 16 = 22 + n.val + padding.val from by omega]
    all_goals simp; try omega
  have hc : (buf.val.drop 5).take n.val = c := by
    rw [hbuf, List.drop_left' l1, List.take_left' l2]
  have hcs : (bs c).size = n.val := by simp [l2]
  rw [hc, protect_eq _ _ _ _ _ _ _ hiv, hcs]
  have hbl : buf.length = n.val + padding.val + 22 + rest.length := by
    simp only [Slice.length, hbuf, List.length_append]; omega
  unfold record.Protection.seal
  step as ⟨i, hi⟩
  step as ⟨il, hil⟩
  step with max_plaintext_spec as ⟨m, hm⟩
  step as ⟨m1, hm1⟩
  by_cases hbig : 2 ^ 14 < n.val + padding.val
  · rw [ite_of_pos (show il > m1 from by scalar_tac), ite_of_pos (Or.inr hbig)]
    step with overflow_spec as ⟨e, he⟩
    exact ⟨⟨seq, h⟩, Or.inl hbig⟩
  rw [ite_of_neg (show ¬ il > m1 from by scalar_tac)]
  step as ⟨i3, hi3⟩
  step as ⟨total, ht⟩
  rw [(massert_ok _).mpr (show Slice.len buf ≥ total from by scalar_tac)]
  simp only [bind_ok]
  step with code_spec t as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨buf1, hb1⟩
  step as ⟨i7, hi7⟩
  step as ⟨s0, back0, hs0, hs0l, hback0⟩
  step with fill_u8 as ⟨s1, hs1⟩
  step as ⟨i8, hi8⟩
  have v1 : buf1.val = (hd ++ c ++ [i5]) ++ pad ++ (tg ++ rest) := by
    obtain ⟨z0, rfl⟩ := List.length_eq_one_iff.mp l3
    rw [hb1, Slice.set_val_eq, hbuf, show i6.val = (hd ++ c).length from by simp; omega,
      ← List.append_assoc hd c, List.set_append_right _ _ (le_refl _), Nat.sub_self]
    simp
  have v2 : (back0 s1).val = (hd ++ c ++ [i5]) ++ List.replicate padding.val 0#u8 ++ (tg ++ rest) := by
    rw [hback0, Slice.setSlice!_val, v1, hs1]
    rw [show s0.length = padding.val from by omega]
    exact setSlice_mid _ _ _ _ _ (by simp; omega) (by simp [l4])
  have vl : (back0 s1).length = buf.length := by
    simp only [Slice.length, v2, hbuf, List.length_append, List.length_replicate]
    simp only [List.length_cons, List.length_nil]; omega
  step with try_from_u16_spec i8 as ⟨r, hr⟩
  obtain ⟨len, rfl, hlen, _⟩ | ⟨e, rfl, he⟩ := hr
  swap
  · exfalso; omega
  simp only
  step with code_spec as ⟨i9, hi9⟩
  have hi9 : i9.val = 23 := hi9
  have h12 : messages.TLS12.val = 0x0303 := by simp [messages.TLS12]
  set inner := Aead.Spec.Tls13.innerPlaintext (bs c) (UInt8.ofNat (specCT t).code) padding.val
    with hinner
  have hisz : inner.size = n.val + 1 + padding.val := by rw [hinner, inner_size, hcs]
  have hv5 : bs (c ++ [i5] ++ List.replicate padding.val 0#u8) = inner := by
    rw [hinner, Aead.Spec.Tls13.innerPlaintext, ← hi5, ← w8_ofNat]
    apply bs_eq_of_data
    simp [Aead.Spec.zeros, bs]
    exact Or.inr (by rw [w8_ofNat]; rfl)
  step with header_bytes_spec { content_type := i9, version := messages.TLS12, len := len }
    (Aead.Spec.zeros len.val) (by simp [Aead.Spec.zeros, ByteArray.size]) as ⟨aad, haad⟩
  have hadd : bs aad.val = Aead.Spec.Tls13.additionalData (inner.size + 16) := by
    have hz : (Aead.Spec.zeros len.val).size = len.val := by simp [Aead.Spec.zeros, ByteArray.size]
    rw [Tls.Spec.encodeRecord, hz, hi9, h12] at haad
    rw [additional_eq, append_cancel haad]
    congr 2; omega
  have haal : aad.val.length = 5 := by simp
  step as ⟨s2, back1, hs2, hs2l, hback1⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s2 (Array.to_slice aad)
    (by rw [hs2l, hH]; simp [Slice.length, Array.to_slice]) as ⟨s4, hs4⟩
  have v3 : (back1 s4).val = aad.val ++ (c ++ [i5] ++ List.replicate padding.val 0#u8) ++ (tg ++ rest) := by
    rw [hback1, v2, hs4]
    have := setSlice_mid [] hd (c ++ [i5] ++ List.replicate padding.val 0#u8 ++ (tg ++ rest))
      (Array.to_slice aad).val 0 rfl (by simp [Array.to_slice]; omega)
    simp only [List.nil_append, List.append_assoc] at this ⊢
    rw [this]; simp [Array.to_slice]
  have v3l : (back1 s4).length = buf.length := by
    simp only [Slice.length, v3, hbuf, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]
    omega
  apply WP.spec_bind (next_spec h)
  rintro ⟨o, p'⟩ hn
  cases o with
  | none =>
    obtain ⟨hx, hpp⟩ := hn
    have hpp : p' = p := hpp
    rw [uncurry_apply_pair]
    show ok _ ⦃ _ ⦄
    rw [WP.spec_ok]
    exact ⟨v3l, by rw [ite_of_pos (Or.inl hx)], ⟨seq, by rw [hpp]; exact h⟩, Or.inr (Or.inl hx)⟩
  | some nn =>
  obtain ⟨hx, hnn, hp⟩ := hn
  rw [ite_of_neg (by rintro (h | h); · omega
                     · exact hbig h)]
  step as ⟨s6, back2, hs6, hs6l, hback2⟩
  have v6 : s6.val = c ++ [i5] ++ List.replicate padding.val 0#u8 := by
    rw [hs6, v3]
    exact slice_mid _ _ _ _ _ (by omega) (by simp; omega)
  have hs6l' : s6.length = n.val + 1 + padding.val := by simp [Slice.length, v6]; omega
  apply WP.spec_bind (hp.key.seals nn (Array.to_slice aad) s6 (Array.repeat 16#usize 0#u8)
    (by simp [Array.to_slice, Slice.length]) (by omega))
  rintro ⟨r1, s7, tag⟩ ⟨hs7l, hseal⟩
  have hta : (Array.to_slice aad).val = aad.val := by simp [Array.to_slice]
  have hs7l : s7.val.length = n.val + 1 + padding.val := by
    have : s7.length = s6.length := hs7l
    rw [hs6l'] at this; exact this
  have e1 : bs nn.val = Aead.Spec.Tls13.perRecordNonce iv (UInt64.ofNat seq) := hnn
  have e2 : bs (Array.to_slice aad).val = Aead.Spec.Tls13.additionalData (inner.size + 16) := by
    rw [hta, hadd]
  have e3 : bs s6.val = inner := by rw [v6, hv5]
  have v7 : (back2 s7).val = aad.val ++ s7.val ++ (tg ++ rest) := by
    rw [hback2, Slice.setSlice!_val, v3]
    exact setSlice_mid _ _ _ _ _ (by omega) (by simp; omega)
  have v7l : (back2 s7).length = buf.length := by
    simp only [Slice.length, v7, hbuf, List.length_append]; omega
  rw [uncurry_apply_pair, uncurry_apply_pair]
  cases r1 with
  | Err pe =>
    simp only [core.result.Result.map_err,
      record.Protection.seal.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once]
    question
    refine ⟨v7l, ?_, ⟨_, hp⟩, Or.inr (Or.inr trivial)⟩
    have hseal : s.aead.encrypt key (bs nn.val) (bs (Array.to_slice aad).val) (bs s6.val) = none :=
      hseal
    rw [e1, e2, e3] at hseal
    rw [hseal]; rfl
  | Ok u =>
    simp only [core.result.Result.map_err_ok]
    question
    have hseal : s.aead.encrypt key (bs nn.val) (bs (Array.to_slice aad).val) (bs s6.val) =
      some (bs s7.val ++ bs tag.val) := hseal
    rw [e1, e2, e3] at hseal
    step as ⟨s8, back3, hs8, hs8l, hback3⟩
    have htg : (Array.to_slice tag).val = tag.val := by simp [Array.to_slice]
    have htl : tag.val.length = 16 := by simp
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s8 (Array.to_slice tag)
      (by rw [hs8l]; simp only [Slice.length, htg]; omega) as ⟨s10, hs10⟩
    have v8 : (back3 s10).val = (aad.val ++ s7.val ++ tag.val) ++ rest := by
      rw [hback3, Slice.setSlice!_val, v7, hs10, htg, ← List.append_assoc]
      exact setSlice_mid _ _ _ _ _ (by simp; omega) (by omega)
    have htot : total.val = (aad.val ++ s7.val ++ tag.val).length := by simp; omega
    refine ⟨?_, by omega, hp, ?_, ?_⟩
    · simp only [Slice.length, v8, hbuf, List.length_append]; omega
    · rw [hseal, v8, List.take_left' htot.symm, bs_append, bs_append, hadd, ByteArray.append_assoc]
      rfl
    · rw [v8, List.drop_left' htot.symm, hbuf]
      have : hd ++ (c ++ (z ++ (pad ++ (tg ++ rest)))) = (hd ++ c ++ z ++ pad ++ tg) ++ rest := by
        simp only [List.append_assoc]
      rw [this, List.drop_left' (by simp; omega)]

end TlsClient.ProtectP
