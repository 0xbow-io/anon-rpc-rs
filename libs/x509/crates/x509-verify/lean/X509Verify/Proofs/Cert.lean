import X509Verify.Proofs.Scan
import X509Verify.Proofs.Canonical

/-!
# Certificate decoding (RFC 5280 §4.1)

`Certificate::decode` returns what the specification's `Certificate.decode` returns. A Rust value
keeps lists as their contents octets, so the maps here (`algOf`, `nameOf`, `certOf` and the rest)
read those octets with the specification's parser, and each `…Ok` predicate says that they read.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## AlgorithmIdentifier -/

def algOf (a : cert.AlgorithmIdentifier) : AlgorithmIdentifier :=
  ⟨arcs a.algorithm, a.parameters.map elt, bytes a.encoding.val⟩

/-- An algorithm identifier that decoded: its object identifier and parameters did. -/
structure AlgOk (a : cert.AlgorithmIdentifier) : Prop where
  oid : decodeOid (bytes a.algorithm.val) = .ok (arcs a.algorithm)
  whole : ∀ e, a.parameters = some e → Whole e

theorem whole_elt {e : reader.Element} (h : Whole e) :
    readTlv (bytes e.encoding.val) =
      .ok (⟨tag e.tag, bytes e.contents.val, bytes e.encoding.val⟩, []) := h

theorem algorithm_identifier_spec {r : reader.Reader} (h : InBounds r) :
    cert.algorithm_identifier r ⦃ x =>
      Reads (fun a b => b = algOf a ∧ AlgOk a) x (algorithmIdentifier (left r)) ⦄ := by
  unfold cert.algorithm_identifier algorithmIdentifier
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (oid_spec (inBounds_new e.contents)) with o b r2 hs2 hr2 hb2
  obtain ⟨rfl, ho⟩ := hr2
  rw [is_empty_spec hb2, bind_ok]
  by_cases hnil : left r2 = []
  · simp only [hnil, decide_true, ite_true]
    finishes hb2
    simp only [WP.spec_ok, Reads, match_ok_ok]
    exact ⟨⟨rfl, ⟨ho, by simp⟩⟩, hb1, rfl⟩
  · simp only [hnil, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨b0, rest, hl⟩ := List.exists_cons_of_ne_nil hnil
    rw [hl, ← hl]
    reads (any_spec hb2) with p t r3 hs3 hr3 hb3
    obtain ⟨rfl, hpw⟩ := hr3
    finishes hb3
    agrees (decode_element_spec p _ (whole_elt hpw)) with u v hs4 hr4
    simp only [WP.spec_ok, Reads, match_ok_ok]
    exact ⟨⟨rfl, ⟨ho, by simpa using hpw⟩⟩, hb1, trivial⟩

/-! ## Names -/

/-- The value of a result that is known to be one. -/
def okOr {α ε : Type} [Inhabited α] : Except ε α → α
  | .ok a => a
  | .error _ => default

def attrOf (a : cert.Attribute) : Attribute × Bytes :=
  (⟨arcs a.kind, okOr (Der.decode (bytes a.value.encoding.val)), bytes a.value.encoding.val⟩,
    bytes a.encoding.val)

/-- An attribute that decoded. -/
structure AttrOk (a : cert.Attribute) : Prop where
  oid : decodeOid (bytes a.kind.val) = .ok (arcs a.kind)
  whole : Whole a.value
  value : Der.decode (bytes a.value.encoding.val) = .ok (okOr (Der.decode (bytes a.value.encoding.val)))

/-- What the element of an attribute holds. -/
def attrIn (t : X509.Spec.Der.Tlv) : Except X509.Spec.Error (Attribute × Bytes) := do
  let a ← parseAll (do
    let type ← oid
    let v ← fun input => liftDer (readTlv input)
    let value ← StateT.lift (decodeElement v)
    pure (⟨type, value, v.encoding⟩ : Attribute)) t.contents
  pure (a, t.encoding)

theorem attribute_one : OneElement tagSequence attrIn attributeTypeAndValue := by
  intro s
  unfold attributeTypeAndValue attrIn
  rw [parser_bind]
  congr 1
  funext ⟨t, r⟩
  simp only [parser_bind, parser_lift]
  generalize parseAll _ t.contents = x
  cases x <;> rfl

theorem attribute_spec {r : reader.Reader} (h : InBounds r) :
    cert.attribute r ⦃ x =>
      Reads (fun a b => b = attrOf a ∧ AttrOk a) x (attributeTypeAndValue (left r)) ⦄ := by
  unfold cert.attribute attributeTypeAndValue
  accepted
  reads (element_spec h der.SEQUENCE tag_SEQUENCE) with e s r1 hs1 hr1 hb1
  obtain ⟨⟨rfl, hw⟩, hT⟩ := hr1
  reads (oid_spec (inBounds_new e.contents)) with o b r2 hs2 hr2 hb2
  obtain ⟨rfl, ho⟩ := hr2
  reads (any_spec hb2) with p t r3 hs3 hr3 hb3
  obtain ⟨rfl, hpw⟩ := hr3
  agrees (decode_element_spec p _ (whole_elt hpw)) with u v hs4 hr4
  finishes hb3
  simp only [WP.spec_ok, Reads, match_ok_ok]
  exact ⟨⟨by simp [attrOf, hs4, okOr], ⟨ho, hpw, by simp [hs4, okOr]⟩⟩, hb1, trivial⟩

/-- An attribute read again from a set that decoded is the one that decoded. -/
theorem checked_attribute_spec {e : reader.Element} (hw : Whole e) {b : Attribute × Bytes}
    (hb : attributeTypeAndValue (bytes e.encoding.val) = .ok (b, [])) :
    cert.checked_attribute e ⦃ x => ∃ a, x = .Ok a ∧ attrOf a = b ∧ AttrOk a ⦄ := by
  obtain ⟨ht, hq⟩ := attribute_one.whole hw hb
  unfold attrIn at hq
  obtain ⟨a, h1, h2⟩ := bind_ok_inv hq
  cases h2
  have h3 := parseAll_inv h1
  rw [parser_bind] at h3
  obtain ⟨⟨ty, m⟩, h4, h5⟩ := bind_ok_inv h3
  obtain ⟨tlo, h6, h7, h8⟩ := oid_inv h4
  simp only [parser_bind, parser_lift, parser_pure] at h5
  obtain ⟨⟨v, m'⟩, h9, h10⟩ := bind_ok_inv h5
  obtain ⟨⟨val, m''⟩, h11, h12⟩ := bind_ok_inv h10
  obtain ⟨val', h13, h14⟩ := bind_ok_inv h11
  cases h14
  cases h12
  have h15 := liftDer_inv h9
  have h16 := liftDer_inv h13
  unfold cert.checked_attribute
  accepted
  refine WP.spec_bind (any_spec (inBounds_new e.contents)) ?_
  rintro ⟨x, r1⟩ hx
  rw [left_new, show bytes e.contents.val = (elt e).contents from rfl, h6] at hx
  rcases reads_cases hx with ⟨o, tb, rfl, hs, ⟨rfl, how⟩, hb1⟩ | ⟨e, rfl, hs⟩
  rotate_left
  · cases hs
  simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, hm⟩ := hs
  accepted
  refine WP.spec_bind (any_spec hb1) ?_
  rintro ⟨x, r2⟩ hx
  rw [← hm, h15] at hx
  rcases reads_cases hx with ⟨p, tb, rfl, hs, ⟨rfl, hpw⟩, hb2⟩ | ⟨e, rfl, hs⟩
  rotate_left
  · cases hs
  simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, hm'⟩ := hs
  accepted
  simp only [WP.spec_ok]
  simp only [elt_contents, elt_encoding] at h8 h16
  have ha : arcs o.contents = ty := by simp [arcs, h8, Except.toOption]
  refine ⟨_, rfl, ?_, ⟨by rw [h8, ha], hpw, by simp [h16, okOr]⟩⟩
  simp [attrOf, h16, okOr, ha, elt]

end X509Verify
