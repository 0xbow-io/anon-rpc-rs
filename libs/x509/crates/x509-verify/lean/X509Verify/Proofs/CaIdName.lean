import X509Verify.Proofs.EncodeTlv
import X509Verify.Proofs.CaName

/-!
# The name of a Merkle Tree CA (draft-ietf-tls-trust-anchor-ids-08 §4.1)

A trust anchor ID has one distinguished name, because DER has one encoding for it. A name that
carries the ID is that name.
-/

open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

theorem elems_one {s : Bytes} {t : X509.Spec.Der.Tlv} (h : Elems s [t]) :
    readTlv s = .ok (t, []) ∧ s = t.encoding := by
  have hne : s ≠ [] := by
    intro h0; rw [h0] at h; have := elems_nil h; cases this
  obtain ⟨t', ts, r, h1, h2, h3⟩ := elems_cons h hne
  cases h1
  cases h3
  exact ⟨h2, by simpa using h.flat⟩

theorem one_element {β : Type} {q : X509.Spec.Der.Tlv → Except X509.Spec.Error β}
    {T : X509.Spec.Der.Tag} {p : Parser β} (hp : OneElement T q p) {s : Bytes} {l : List β}
    {b : β} (h : sequenceOf p s = .ok l) (hl : l = [b]) :
    ∃ t, readTlv s = .ok (t, []) ∧ s = t.encoding ∧ t.tag = T ∧ q t = .ok b := by
  subst hl
  obtain ⟨ts, h1, h2⟩ := Taken.parts hp (sequenceOf_ok h).1
  cases h2 with
  | cons h2 hr =>
    cases hr
    obtain ⟨h3, h4⟩ := elems_one h1
    exact ⟨_, h3, h4, h2.1, h2.2⟩

theorem ca_id_name {e : Bytes} {n : Name} {id : Bytes} (h : parseAll X509.Spec.name e = .ok n)
    (hid : caIdOfName n = some id) : caIdName id = e := by
  obtain ⟨t, h1, h2, h3⟩ := name_one.inv (parseAll_inv h)
  simp only at h1 h3
  have he : e = t.encoding := by simpa using (readTlv_prefix _ _ _ h1).1
  unfold nameIn at h3
  obtain ⟨rdns, h4, h5⟩ := bind_ok_inv h3
  cases h5
  unfold caIdOfName at hid
  simp only at hid
  split at hid
  swap
  · cases hid
  rename_i a
  split at hid
  swap
  · cases hid
  rename_i arcs hval
  split at hid
  swap
  · cases hid
  rename_i htype
  obtain ⟨u, h6, h7, h8, h9⟩ := one_element rdn_one h4 rfl
  obtain ⟨la, h10, h11⟩ := rdn_attrs h9
  obtain ⟨b, rfl⟩ : ∃ b, la = [b] := by
    match la, h11 with
    | [b], _ => exact ⟨b, rfl⟩
  obtain rfl : a = b.1 := by simpa using h11
  obtain ⟨w, h12, h13, h14, h15⟩ := one_element attribute_one h10 rfl
  unfold attrIn at h15
  obtain ⟨a, h16, h17⟩ := bind_ok_inv h15
  cases h17
  have h18 := parseAll_inv h16
  rw [parser_bind] at h18
  obtain ⟨⟨ty, m⟩, h19, h20⟩ := bind_ok_inv h18
  obtain ⟨o, h21, h22, h23⟩ := oid_inv h19
  simp only [parser_bind, parser_lift, parser_pure] at h20
  obtain ⟨⟨v, m'⟩, h24, h25⟩ := bind_ok_inv h20
  obtain ⟨⟨val, m''⟩, h26, h27⟩ := bind_ok_inv h25
  obtain ⟨val', h28, h29⟩ := bind_ok_inv h26
  cases h29
  cases h27
  have r1 := liftDer_inv h24
  have r2 := liftDer_inv h28
  simp only at h21 r1 r2 hval htype hid h23
  have r3 := readTlv_self r1
  rw [r3] at hid
  cases hid
  have hvt : v.tag = tagRelativeOid := by
    by_contra hn
    exact (decode_relative r3 r2).2 hn arcs hval
  have hoc : o.contents = encodeOidContents idRdnaTrustAnchorId := by
    refine decodeOid_injective (l := idRdnaTrustAnchorId) (by rw [← htype]; exact h23) ?_
    rfl
  have e1 := readTlv_encode h21 (by rw [h22]; decide)
  have e2 := readTlv_encode r1 (by rw [hvt]; decide)
  have e3 := readTlv_encode h12 (by rw [h14]; decide)
  have e4 := readTlv_encode h6 (by rw [h8]; decide)
  have e5 := readTlv_encode h1 (by rw [h2]; decide)
  have e6 := (readTlv_prefix _ _ _ h21).1
  have e7 := (readTlv_prefix _ _ _ r1).1
  rw [List.append_nil] at e7
  unfold caIdName
  rw [he, e5, h2, h7, e4, h8, h13, e3, h14, e6, e7, e1, e2, h22, hvt, hoc]

end X509Verify
