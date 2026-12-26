import X509Verify.Proofs.Cert

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

theorem sortedSetOf_snoc : ∀ (l : List Bytes) (b : Bytes),
    sortedSetOf (l ++ [b]) = (sortedSetOf l && paddedLe (l.getLast?.getD []) b)
  | [], b => by simp [sortedSetOf, paddedLe]
  | [a], b => by simp [sortedSetOf]
  | a :: c :: l, b => by
    have := sortedSetOf_snoc (c :: l) b
    simp only [List.cons_append] at this ⊢
    simp only [sortedSetOf, this]
    simp [Bool.and_assoc]

/-- What an RDN's element holds. -/
def rdnIn (t : X509.Spec.Der.Tlv) : Except X509.Spec.Error Rdn := do
  let atvs ← sequenceOf attributeTypeAndValue t.contents
  if atvs.isEmpty then throw .emptyRdn
  if !sortedSetOf (atvs.map (·.2)) then throw (.der .setOfUnsorted)
  pure (atvs.map (·.1))

theorem rdn_one : OneElement tagSet rdnIn rdn := by
  intro s
  unfold rdn rdnIn
  rw [parser_bind]
  congr 1
  funext ⟨t, r⟩
  simp only [parser_bind, parser_lift]
  cases sequenceOf attributeTypeAndValue t.contents with
  | error e => rfl
  | ok l =>
    simp only [cert_bind_ok]
    cases l.isEmpty with
    | true => rfl
    | false => cases sortedSetOf (l.map (·.2)) <;> rfl

theorem empty_slice : bytes (Array.to_slice (Std.Array.empty Std.U8)).val = [] := by
  simp [Array.to_slice, Std.Array.empty, bytes]

theorem rdn_spec {r : reader.Reader} (h : InBounds r) :
    cert.rdn r ⦃ x => Reads (fun _ _ => True) x (rdn (left r)) ⦄ := by
  unfold cert.rdn
  rw [rdn_one]
  reads (element_spec h der.SET tag_SET) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  simp only [lift, bind_ok, rdnIn, elt_contents]
  refine WP.spec_bind (components_spec cert.RdnAttribute.Insts.X509_verifyScanComponentASetOrder
    () e.contents _ attributeTypeAndValue (fun l (s : cert.SetOrder) =>
      s.sorted = sortedSetOf (l.map (·.2)) ∧
      bytes s.previous.val = ((l.map (·.2)).getLast?.getD [])) ?_ ?_) ?_
  · exact ⟨by simp [sortedSetOf], by simpa using empty_slice⟩
  · intro r count l s hb hc hl ht ⟨hi1, hi2⟩
    change cert.RdnAttribute.Insts.X509_verifyScanComponentASetOrder.read () r count s ⦃ _ ⦄
    unfold cert.RdnAttribute.Insts.X509_verifyScanComponentASetOrder.read
    refine WP.spec_bind (attribute_spec hb) ?_
    rintro ⟨x, r2⟩ hx
    rcases reads_cases hx with ⟨a, b, rfl, hs, ⟨rfl, hok⟩, hb2⟩ | ⟨e, rfl, hs⟩
    · accepted
      refine WP.spec_bind (padded_le_spec s.previous a.encoding) ?_
      rintro b rfl
      rw [hs]
      have hb : sortedSetOf (l.map (·.2) ++ [bytes a.encoding.val]) =
          (s.sorted && paddedLe (bytes s.previous.val) (bytes a.encoding.val)) := by
        rw [sortedSetOf_snoc, hi1, hi2]
      cases hp : paddedLe (bytes s.previous.val) (bytes a.encoding.val) <;>
        simp [Component, hb2, hb, hp, attrOf]
    · refused
      rw [hs]
      simp [Component]
  · rintro ⟨x, s⟩ hx
    unfold Listed at hx
    rcases match_cases hx with ⟨n, l, hx, hs, hn, hi1, hi2⟩ | ⟨e, hx, hs⟩
    · simp only at hx hi1
      subst hx
      rw [hs]
      accepted
      by_cases hl : l = []
      · subst hl
        have : n = 0#usize := UScalar.eq_of_val_eq (by simpa using hn)
        simp [this, Reads, cert_throw_eq, cert_bind_err, errE]
      · have hne : n ≠ 0#usize := by
          intro h0; apply hl; rw [h0] at hn; exact List.length_eq_zero_iff.mp (by simpa using hn.symm)
        have : l.isEmpty = false := by simpa using hl
        simp only [hne, ite_false, this, hi1]
        cases sortedSetOf (l.map (·.2)) <;>
          simp [Reads, cert_throw_eq, cert_bind_err, cert_bind_ok, cert_pure_eq, errE, err, hb1]
    · simp only at hx
      subst hx
      rw [hs]
      refused

def nameOf (n : cert.Name) : Name := ⟨okOr (sequenceOf rdn (bytes n.rdns.val)), bytes n.encoding.val⟩

/-- A name that decoded: its contents octets are a list of RDNs. -/
def NameOk (n : cert.Name) : Prop := sequenceOf rdn (bytes n.rdns.val) = .ok (nameOf n).rdns

/-- What a name's element holds. -/
def nameIn (t : X509.Spec.Der.Tlv) : Except X509.Spec.Error Name := do
  let rdns ← sequenceOf rdn t.contents
  pure ⟨rdns, t.encoding⟩

theorem name_one : OneElement tagSequence nameIn X509.Spec.name := by
  intro s
  unfold X509.Spec.name nameIn
  rw [parser_bind]
  congr 1
  funext ⟨t, r⟩
  simp only [parser_bind, parser_lift]
  cases sequenceOf rdn t.contents <;> rfl

/-- A name whose encoding is kept: the encoding reads as the name. -/
def NameWhole (n : cert.Name) : Prop :=
  parseAll X509.Spec.name (bytes n.encoding.val) = .ok (nameOf n)

theorem name_spec {r : reader.Reader} (h : InBounds r) :
    cert.name r ⦃ x => Reads (fun a b => b = nameOf a ∧ NameOk a ∧ NameWhole a) x (X509.Spec.name (left r)) ⦄ := by
  unfold cert.name X509.Spec.name
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  refine WP.spec_bind (components_spec cert.Rdn.Insts.X509_verifyScanComponent0Tuple
    () e.contents () rdn (fun _ _ => True) trivial ?_) ?_
  · intro r count l s hb hc hl ht _
    change cert.Rdn.Insts.X509_verifyScanComponent0Tuple.read () r count s ⦃ _ ⦄
    unfold cert.Rdn.Insts.X509_verifyScanComponent0Tuple.read
    refine WP.spec_bind (rdn_spec hb) ?_
    rintro ⟨x, r2⟩ hx
    rcases reads_cases hx with ⟨a, b, rfl, hs, _, hb2⟩ | ⟨e, rfl, hs⟩ <;>
      simp [hs, Component, *]
  · rintro ⟨x, s⟩ hx
    unfold Listed at hx
    rcases match_cases hx with ⟨n, l, hx, hs, hn, _⟩ | ⟨e, hx, hs⟩ <;> simp only at hx <;> subst hx
    · simp only [elt_contents, hs]
      accepted
      simp only [WP.spec_ok, Reads, match_ok_ok]
      refine ⟨⟨by simp [nameOf, hs, okOr], by simp [NameOk, nameOf, hs, okOr], ?_⟩, hb1, trivial⟩
      unfold NameWhole
      rw [parseAll_eq, name_one, element_of hw hT, cert_bind_ok]
      simp [nameIn, elt, nameOf, hs, okOr, cert_bind_ok, cert_pure_eq]
    · simp only [elt_contents, hs]
      refused

/-! ## Validity -/

theorem decodeTimeTail_day {y : Nat} {c : Bytes} {t : DateTime} (h : decodeTimeTail y c = .ok t) :
    1 ≤ t.day := by
  unfold decodeTimeTail at h
  by_cases hc : c.length ≠ 11 ∨ c.getLast? ≠ some 0x5a
  · rw [ite_eq_left hc] at h; cases h
  rw [ite_eq_right hc] at h
  simp only at h
  obtain ⟨a0, _, h⟩ := der_bind_inv h
  obtain ⟨a2, _, h⟩ := der_bind_inv h
  obtain ⟨a4, _, h⟩ := der_bind_inv h
  obtain ⟨a6, _, h⟩ := der_bind_inv h
  obtain ⟨a8, _, h⟩ := der_bind_inv h
  by_cases hr : a0 < 1 ∨ a0 > 12 ∨ a2 < 1 ∨ a2 > daysInMonth y a0 ∨ a4 > 23 ∨ a6 > 59 ∨ a8 > 59
  · rw [ite_eq_left hr] at h; cases h
  · rw [ite_eq_right hr] at h; cases h; simp only [not_or] at hr ⊢; omega

theorem utc_day {c : Bytes} {t : DateTime} (h : decodeUtcTime c = .ok t) : 1 ≤ t.day := by
  unfold decodeUtcTime at h
  by_cases hc : c.length ≠ 13
  · simp only [ite_eq_left hc] at h; cases h
  simp only [ite_eq_right hc] at h
  cases hd : digits? (c.take 2) with
  | none => simp only [hd] at h; cases h
  | some y => simp only [hd] at h; exact decodeTimeTail_day h

theorem generalized_day {c : Bytes} {t : DateTime} (h : decodeGeneralizedTime c = .ok t) :
    1 ≤ t.day := by
  unfold decodeGeneralizedTime at h
  by_cases hc : c.length ≠ 15
  · simp only [ite_eq_left hc] at h; cases h
  simp only [ite_eq_right hc] at h
  cases hd : digits? (c.take 4) with
  | none => simp only [hd] at h; cases h
  | some y => simp only [hd] at h; exact decodeTimeTail_day h

/-- A time that decoded: its day of the month counts from 1. -/
def TimeOk (t : der.DateTime) : Prop := 1 ≤ t.day.val

theorem time_spec {r : reader.Reader} (h : InBounds r) :
    cert.time r ⦃ x => Reads (fun a b => b = dateTime a ∧ TimeOk a) x (time (left r)) ⦄ := by
  unfold cert.time time
  tags
  accepted
  matches (peek_tag_spec h) with a b hs hr
  subst hr
  cases a with
  | none => simp [Reads, parser_throw, errE, err]
  | some t =>
    simp only [Option.map_some, parser_ite]
    rw [tag_eq, bind_ok]
    by_cases hT : tag t = tagUtcTime
    · rw [show tag (utag 23#u32) = tagUtcTime from rfl]
      simp only [hT, decide_true, ite_true]
      accepted
      reads (element_spec h (utag 23#u32) (T := tagUtcTime) rfl) with e s r1 hs1 hr1 hb1
      obtain ⟨⟨rfl, hw⟩, _⟩ := hr1
      agrees (decode_utc_time_spec e.contents) with u v hs2 hr2
      subst hr2
      simp only [WP.spec_ok, Reads, match_ok_ok]
      exact ⟨⟨trivial, utc_day hs2⟩, hb1, trivial⟩
    · rw [show tag (utag 23#u32) = tagUtcTime from rfl]
      simp only [hT, decide_false, Bool.false_eq_true, ite_false]
      accepted
      reads (element_spec h (utag 24#u32) (T := tagGeneralizedTime) rfl) with e s r1 hs1 hr1 hb1
      obtain ⟨⟨rfl, hw⟩, _⟩ := hr1
      agrees (decode_generalized_time_spec e.contents) with u v hs2 hr2
      subst hr2
      simp only [WP.spec_ok, Reads, match_ok_ok]
      exact ⟨⟨trivial, generalized_day hs2⟩, hb1, trivial⟩

def validityOf (v : cert.Validity) : Validity :=
  ⟨dateTime v.not_before, dateTime v.not_after, bytes v.encoding.val⟩

structure ValidityOk (v : cert.Validity) : Prop where
  notBefore : TimeOk v.not_before
  notAfter : TimeOk v.not_after

theorem validity_spec {r : reader.Reader} (h : InBounds r) :
    cert.validity r ⦃ x =>
      Reads (fun a b => b = validityOf a ∧ ValidityOk a) x (validity (left r)) ⦄ := by
  unfold cert.validity validity
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (time_spec (inBounds_new e.contents)) with a b r2 hs2 hr2 hb2
  obtain ⟨rfl, ha⟩ := hr2
  reads (time_spec hb2) with c d r3 hs3 hr3 hb3
  obtain ⟨rfl, hc⟩ := hr3
  finishes hb3
  simp only [WP.spec_ok, Reads, match_ok_ok]
  exact ⟨⟨rfl, ha, hc⟩, hb1, trivial⟩

/-! ## SubjectPublicKeyInfo -/

def spkiOf (s : cert.Spki) : Spki := ⟨algOf s.algorithm, bitsOf s.public_key, bytes s.encoding.val⟩

structure SpkiOk (s : cert.Spki) : Prop where
  algorithm : AlgOk s.algorithm
  key : BitsOk s.public_key

theorem spki_spec {r : reader.Reader} (h : InBounds r) :
    cert.spki r ⦃ x => Reads (fun a b => b = spkiOf a ∧ SpkiOk a) x (spki (left r)) ⦄ := by
  unfold cert.spki spki
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (algorithm_identifier_spec (inBounds_new e.contents)) with a b r2 hs2 hr2 hb2
  obtain ⟨rfl, ha⟩ := hr2
  reads (bit_string_spec hb2) with c d r3 hs3 hr3 hb3
  obtain ⟨rfl, hc⟩ := hr3
  finishes hb3
  simp only [WP.spec_ok, Reads, match_ok_ok]
  exact ⟨⟨rfl, ha, hc⟩, hb1, trivial⟩

end X509Verify
