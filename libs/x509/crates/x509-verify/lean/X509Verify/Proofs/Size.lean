import X509Verify.Proofs.Certificate

/-!
# The parts of a certificate fit in it

The specification's decoder reads a certificate's fields from disjoint octets, so their lengths
add up to at most the certificate's. `entry_hash` adds them, and a signature check hashes a
`TBSCertificate` beside the signature from the same certificate.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

theorem readTlv_header {i : Bytes} {t : X509.Spec.Der.Tlv} {rest : Bytes} (h : readTlv i = .ok (t, rest)) :
    t.contents.length + 2 ≤ t.encoding.length := by
  have hself := readTlv_self h
  simp only [readTlv] at hself
  cases h1 : decodeTag t.encoding with
  | error e => rw [h1] at hself; cases hself
  | ok r1 =>
    obtain ⟨tg, r1⟩ := r1
    rw [h1] at hself
    simp only [Bind.bind, Except.bind] at hself
    cases h2 : decodeLength r1 with
    | error e => rw [h2] at hself; cases hself
    | ok r2 =>
      obtain ⟨len, r2⟩ := r2
      rw [h2] at hself
      simp only at hself
      split at hself
      · cases hself
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hself
      have hc : t.contents = r2.take len := by rw [← hself.1]
      obtain ⟨p, hp, hne, -⟩ := decodeTag_prefix _ _ _ h1
      obtain ⟨q, hq, hqu⟩ := decodeLength_prefix _ _ _ h2
      have hq0 : q ≠ [] := by
        rintro rfl
        have := hqu []
        simp [decodeLength] at this
      have := List.length_pos_iff.mpr hne
      have := List.length_pos_iff.mpr hq0
      rw [hc, hp, hq, List.length_append, List.length_append, List.length_take]; omega

/-- What one element takes from the front. -/
theorem tlv_size {i : Bytes} {t : X509.Spec.Der.Tlv} {rest : Bytes} (h : readTlv i = .ok (t, rest)) :
    i.length = t.encoding.length + rest.length ∧ t.contents.length + 2 ≤ t.encoding.length := by
  refine ⟨?_, readTlv_header h⟩
  have := congrArg List.length (readTlv_prefix _ _ _ h).1
  rwa [List.length_append] at this

theorem algorithm_size {s r : Bytes} {a : AlgorithmIdentifier}
    (h : algorithmIdentifier s = .ok (a, r)) :
    s.length = a.encoding.length + r.length ∧ 2 ≤ a.encoding.length := by
  unfold algorithmIdentifier at h
  rw [parser_bind] at h
  obtain ⟨⟨t, m⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, -⟩ := element_inv h1
  obtain ⟨s1, s2⟩ := tlv_size h3
  simp only [parser_bind, parser_lift] at h2
  obtain ⟨⟨⟨o, p⟩, m2⟩, h4, h5⟩ := bind_ok_inv h2
  obtain ⟨x, -, h6⟩ := bind_ok_inv h4
  cases h6
  cases p with
  | none =>
    cases h5
    simp only; omega
  | some p =>
    simp only [parser_bind] at h5
    obtain ⟨⟨_, m3⟩, h7, h8⟩ := bind_ok_inv h5
    simp only [parser_discard, parser_map, parser_lift] at h7
    cases hd : decodeElement p with
    | error e => rw [hd] at h7; cases h7
    | ok v => rw [hd] at h7; cases h7; cases h8; simp only; omega

theorem integer_size {s r : Bytes} {v : Int} (h : integer s = .ok (v, r)) :
    r.length + 3 ≤ s.length := by
  unfold integer at h
  rw [parser_bind] at h
  obtain ⟨⟨t, m⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, -⟩ := element_inv h1
  obtain ⟨s1, s2⟩ := tlv_size h3
  simp only at h2
  cases hd : decodeInteger t.contents with
  | error e => rw [hd] at h2; cases h2
  | ok i =>
    rw [hd] at h2; cases h2
    have : t.contents ≠ [] := by rintro h0; rw [h0] at hd; cases hd
    have := List.length_pos_iff.mpr this
    omega

theorem bit_string_size {s r : Bytes} {b : BitString} (h : bitString s = .ok (b, r)) :
    b.bytes.length + 3 + r.length ≤ s.length := by
  unfold bitString at h
  rw [parser_bind] at h
  obtain ⟨⟨t, m⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, -⟩ := element_inv h1
  obtain ⟨s1, s2⟩ := tlv_size h3
  simp only at h2
  cases hd : decodeBitString t.contents with
  | error e => rw [hd] at h2; cases h2
  | ok i =>
    rw [hd] at h2; cases h2
    unfold decodeBitString at hd
    split at hd
    · cases hd
    · rename_i u rest hc
      rw [hc, List.length_cons] at s2
      split at hd
      · cases hd
      · split at hd
        · cases hd
        · cases hd; simp only; omega

theorem name_size {s r : Bytes} {n : Name} (h : X509.Spec.name s = .ok (n, r)) :
    s.length = n.encoding.length + r.length := by
  obtain ⟨t, h1, -, h3⟩ := name_one.inv h
  unfold nameIn at h3
  obtain ⟨x, -, h4⟩ := bind_ok_inv h3
  cases h4
  exact (tlv_size h1).1

theorem validity_size {s r : Bytes} {n : Validity} (h : X509.Spec.validity s = .ok (n, r)) :
    s.length = n.encoding.length + r.length := by
  unfold X509.Spec.validity at h
  rw [parser_bind] at h
  obtain ⟨⟨t, m⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, -⟩ := element_inv h1
  simp only [parser_bind, parser_lift] at h2
  obtain ⟨⟨⟨o, p⟩, m2⟩, h4, h5⟩ := bind_ok_inv h2
  obtain ⟨x, -, h6⟩ := bind_ok_inv h4
  cases h6; cases h5
  exact (tlv_size h3).1

theorem spki_size {s r : Bytes} {k : Spki} (h : spki s = .ok (k, r)) :
    s.length = k.encoding.length + r.length ∧
      k.algorithm.encoding.length + 5 ≤ k.encoding.length := by
  unfold spki at h
  rw [parser_bind] at h
  obtain ⟨⟨t, m⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, -⟩ := element_inv h1
  obtain ⟨s1, s2⟩ := tlv_size h3
  simp only [parser_bind, parser_lift] at h2
  obtain ⟨⟨⟨o, p⟩, m2⟩, h4, h5⟩ := bind_ok_inv h2
  obtain ⟨x, h7, h6⟩ := bind_ok_inv h4
  cases h6; cases h5
  have h8 := parseAll_inv h7
  rw [parser_bind] at h8
  obtain ⟨⟨a, m⟩, h9, h10⟩ := bind_ok_inv h8
  simp only [parser_bind] at h10
  obtain ⟨⟨b, m'⟩, h11, h12⟩ := bind_ok_inv h10
  cases h12
  have s3 := (algorithm_size h9).1
  have s4 := bit_string_size h11
  simp only at s3 s4 ⊢
  exact ⟨s1, by omega⟩

theorem optional_inv {T : X509.Spec.Der.Tag} {s r : Bytes} {o : Option X509.Spec.Der.Tlv}
    (h : optionalElement T s = .ok (o, r)) :
    (o = none ∧ r = s) ∨ ∃ t, o = some t ∧ readTlv s = .ok (t, r) := by
  unfold optionalElement at h
  rw [parser_bind] at h
  obtain ⟨⟨p, m⟩, h1, h2⟩ := bind_ok_inv h
  have hm : m = s := by
    unfold peekTag at h1
    split at h1
    · cases h1; rfl
    · obtain ⟨x, -, h3⟩ := bind_ok_inv h1
      cases h3; rfl
  subst hm
  cases p with
  | none => cases h2; exact Or.inl ⟨rfl, rfl⟩
  | some t' =>
    simp only [parser_ite, parser_map, parser_pure] at h2
    split at h2
    · cases he : element T m with
      | error e => rw [he] at h2; cases h2
      | ok x => rw [he] at h2; cases h2; exact Or.inr ⟨x.1, rfl, (element_inv he).1⟩
    · cases h2; exact Or.inl ⟨rfl, rfl⟩

theorem version_size {s r : Bytes} {v : Nat × Bytes} (h : X509.Spec.version s = .ok (v, r)) :
    s.length = v.2.length + r.length := by
  unfold X509.Spec.version at h
  rw [parser_bind] at h
  obtain ⟨⟨o, m⟩, h1, h2⟩ := bind_ok_inv h
  rcases optional_inv h1 with ⟨rfl, rfl⟩ | ⟨t, rfl, h3⟩
  · cases h2; simp
  · have hs := (tlv_size h3).1
    simp only [parser_bind, parser_lift] at h2
    obtain ⟨⟨i, m'⟩, h4, h5⟩ := bind_ok_inv h2
    obtain ⟨x, -, h6⟩ := bind_ok_inv h4
    cases h6
    split at h5
    · cases h5
    · split at h5
      · cases h5; exact hs
      · split at h5
        · cases h5; exact hs
        · cases h5

/-- The parts of a `TBSCertificate` fit in it. -/
theorem tbs_size {s r : Bytes} {t : TbsCertificate} (h : tbsCertificate s = .ok (t, r)) :
    s.length = t.encoding.length + r.length ∧
    t.versionEncoding.length + t.issuer.encoding.length + t.validity.encoding.length +
      t.subject.encoding.length + t.spki.algorithm.encoding.length + t.afterSpki.length + 12 ≤
        t.encoding.length := by
  unfold tbsCertificate at h
  rw [parser_bind] at h
  obtain ⟨⟨t, m⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, -⟩ := element_inv h1
  obtain ⟨s1, s2⟩ := tlv_size h3
  simp only [parser_lift] at h2
  obtain ⟨x, h4, h5⟩ := bind_ok_inv h2
  cases h5
  have h6 := parseAll_inv h4
  simp only [parser_bind] at h6
  obtain ⟨⟨v, r1⟩, i1, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨n, r2⟩, i2, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨a, r3⟩, i3, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨i, r4⟩, i4, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨d, r5⟩, i5, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨j, r6⟩, i6, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨k, r7⟩, i7, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨g, r8⟩, i8, h6⟩ := bind_ok_inv h6
  cases i8
  obtain ⟨⟨u, r9⟩, i9, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨w, r10⟩, i10, h6⟩ := bind_ok_inv h6
  obtain ⟨⟨e, r11⟩, i11, h6⟩ := bind_ok_inv h6
  have z1 := version_size i1
  have z2 := integer_size i2
  have z3 := algorithm_size i3
  have z4 := name_size i4
  have z5 := validity_size i5
  have z6 := name_size i6
  have z7 := spki_size i7
  simp only at z1 z2 z3 z4 z5 z6 z7 h6
  split at h6
  · cases h6
  · split at h6
    · cases h6
    · cases h6
      simp only
      exact ⟨s1, by omega⟩

/-- The parts of a certificate that its `TBSCertificateLogEntry` or a signature check joins fit in
it, with what else the encoding holds. -/
theorem certificate_size {s : Bytes} {c : Certificate} (h : Certificate.decode s = .ok c) :
    c.tbs.encoding.length + c.signatureValue.bytes.length + 7 ≤ s.length ∧
    c.tbs.versionEncoding.length + c.tbs.issuer.encoding.length + c.tbs.validity.encoding.length +
      c.tbs.subject.encoding.length + c.tbs.spki.algorithm.encoding.length +
      c.tbs.afterSpki.length + c.signatureValue.bytes.length + 19 ≤ s.length := by
  unfold Certificate.decode at h
  have h := parseAll_inv h
  rw [parser_bind] at h
  obtain ⟨⟨t, m⟩, h1, h2⟩ := bind_ok_inv h
  obtain ⟨h3, -⟩ := element_inv h1
  obtain ⟨s1, s2⟩ := tlv_size h3
  simp only [parser_bind, parser_lift] at h2
  obtain ⟨⟨⟨b, a, v⟩, m2⟩, h4, h5⟩ := bind_ok_inv h2
  obtain ⟨x, h7, h6⟩ := bind_ok_inv h4
  cases h6
  have h8 := parseAll_inv h7
  simp only [parser_bind] at h8
  obtain ⟨⟨b, r1⟩, i1, h8⟩ := bind_ok_inv h8
  obtain ⟨⟨a, r2⟩, i2, h8⟩ := bind_ok_inv h8
  obtain ⟨⟨v, r3⟩, i3, h8⟩ := bind_ok_inv h8
  cases h8
  obtain ⟨z1, z2⟩ := tbs_size i1
  have z3 := algorithm_size i2
  have z4 := bit_string_size i3
  simp only at z1 z2 z3 z4 h5
  split at h5
  · cases h5
  · split at h5
    · cases h5
    · cases h5
      simp only
      omega

/-- A certificate that decoded. -/
structure CertOk (c : cert.Certificate) : Prop extends CertParts c where
  signed : c.tbs.encoding.length + c.signature_value.bytes.length ≤ Usize.max
  entry : c.tbs.version_encoding.length + c.tbs.issuer.encoding.length +
    c.tbs.validity.encoding.length + c.tbs.subject.encoding.length +
    c.tbs.spki.algorithm.encoding.length + c.tbs.after_spki.length +
    c.signature_value.bytes.length + 19 ≤ Usize.max

/-- `Certificate::decode` is the specification's decoder. -/
theorem certificate_decode_spec (input : Slice Std.U8) :
    cert.Certificate.decode input ⦃ x =>
      Match (fun a b => b = certOf a ∧ CertOk a) x (Certificate.decode (bytes input.val)) ⦄ := by
  refine WP.spec_mono (certificate_parts_spec input) ?_
  intro x hx
  rcases match_cases hx with ⟨a, b, rfl, hs, rfl, hp⟩ | ⟨e, rfl, hs⟩
  · rw [hs] at hx ⊢
    obtain ⟨h1, h2⟩ := certificate_size hs
    have hmax : input.length ≤ Usize.max := input.property
    have e1 : ∀ s : Slice Std.U8, (bytes s.val).length = s.length := fun _ => bytes_length _
    simp only [certOf, tbsOf, bitsOf, nameOf, validityOf, spkiOf, algOf, e1] at h1 h2
    exact ⟨rfl, hp, by omega, by omega⟩
  · rw [hs] at hx ⊢; exact hx

/-- `Certificate::decode_values` is the specification's decoder, and gives the values the
certificate's extensions hold. -/
theorem certificate_decode_values_spec (input : Slice Std.U8) :
    cert.Certificate.decode_values input ⦃ x =>
      Match (fun a b => b = certOf a.1 ∧ CertOk a.1 ∧ Collected (extsOf a.1.tbs.extensions) a.2) x
        (Certificate.decode (bytes input.val)) ⦄ := by
  refine WP.spec_mono (certificate_values_spec input) ?_
  intro x hx
  rcases match_cases hx with ⟨⟨a, v⟩, b, rfl, hs, rfl, hp, hv⟩ | ⟨e, rfl, hs⟩
  · rw [hs] at hx ⊢
    obtain ⟨h1, h2⟩ := certificate_size hs
    have hmax : input.length ≤ Usize.max := input.property
    have e1 : ∀ s : Slice Std.U8, (bytes s.val).length = s.length := fun _ => bytes_length _
    simp only [certOf, tbsOf, bitsOf, nameOf, validityOf, spkiOf, algOf, e1] at h1 h2
    exact ⟨rfl, ⟨hp, by simp only at h1 h2 ⊢; omega, by simp only at h1 h2 ⊢; omega⟩, hv⟩
  · rw [hs] at hx ⊢; exact hx

end X509Verify
