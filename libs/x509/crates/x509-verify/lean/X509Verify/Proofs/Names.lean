import X509Verify.Proofs.Prepare
import X509Verify.Proofs.Dns
import X509Verify.Proofs.Decoded
import X509Verify.Proofs.Equal

/-!
# Distinguished name matching (RFC 5280 §7.1)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Attribute values -/

theorem der_map_inv {α β : Type} {x : Except X509.Spec.Der.Error α} {f : α → β} {b : β}
    (h : f <$> x = .ok b) : ∃ a, x = .ok a ∧ b = f a := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem decodeString_types {n : Nat} {c : Bytes} :
    (n ∈ stringTypes → ∃ r, decodeString n c = some r) ∧
    (n ∉ stringTypes → decodeString n c = none) := by
  unfold decodeString
  split <;> simp_all [stringTypes]

theorem universal_string {t : X509.Spec.Der.Tag} {c : Bytes} {v : Value}
    (h : decodeUniversal t c = .ok v) :
    (t.number ∈ stringTypes →
      ∃ cps, v = .string t.number cps ∧ decodeString t.number c = some (.ok cps)) ∧
    (t.number ∉ stringTypes → ∀ n cps, v ≠ .string n cps) := by
  unfold decodeUniversal at h
  split at h
  case h_11 =>
    by_cases hs : t.number ∈ stringTypes
    · obtain ⟨r, hr⟩ := (decodeString_types (c := c)).1 hs
      rw [hr] at h
      obtain ⟨cps, h1, h2⟩ := der_map_inv h
      exact ⟨fun _ => ⟨cps, h2, by rw [hr, h1]⟩, fun h => absurd hs h⟩
    · rw [decodeString_types.2 hs] at h
      cases h
      exact ⟨fun h => absurd h hs, fun _ n cps h => by cases h⟩
  all_goals
    rename_i hn
    rw [hn]
    refine ⟨fun h => by simp [stringTypes] at h, fun _ n cps e => ?_⟩
    subst e
  all_goals first
    | (cases h; done)
    | (obtain ⟨a, _, h⟩ := der_map_inv h; cases h)

/-- A value that decoded is a character string exactly when its tag is a string type's. -/
theorem decode_string {e : Bytes} {t : X509.Spec.Der.Tlv} {v : Value}
    (hw : readTlv e = .ok (t, [])) (hd : Der.decode e = .ok v) :
    (t.tag.cls = .universal ∧ t.tag.constructed = false ∧ t.tag.number ∈ stringTypes →
      ∃ cps, v = .string t.tag.number cps ∧ decodeString t.tag.number t.contents = some (.ok cps)) ∧
    (¬(t.tag.cls = .universal ∧ t.tag.constructed = false ∧ t.tag.number ∈ stringTypes) →
      ∀ n cps, v ≠ .string n cps) := by
  rw [decode_eq] at hd
  obtain ⟨⟨w, after⟩, h1, h2⟩ := der_bind_inv hd
  have hv : w = v := by
    by_cases hn : after.isEmpty = true
    · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false] at h2
      cases h2; rfl
    · simp only [hn, Bool.not_eq_true, Bool.not_false, ite_true] at h2
      cases h2
  subst hv
  rw [valueStep, hw] at h1
  simp only [except_ok_bind] at h1
  cases hdec : declined t.tag with
  | true =>
    simp only [hdec, ite_true] at h1
    obtain ⟨_, _, h1⟩ := der_bind_inv h1
    obtain ⟨⟨items, encs⟩, _, h1⟩ := der_bind_inv h1
    have hm : w = mkValue t.tag items := by
      simp only at h1
      split at h1
      · cases h1
      · cases h1; rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨hu, hc, hs⟩
      simp only [declined, hc, hu, Bool.false_or, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
        beq_iff_eq] at hdec
      rcases hdec with (h | h) | h <;> rw [h] at hs <;> simp [stringTypes] at hs
    · intro _ n cps h
      rw [hm, mkValue] at h
      split_ifs at h
  | false =>
    simp only [hdec, Bool.false_eq_true, ite_false] at h1
    obtain ⟨u, h3, h4⟩ := der_bind_inv h1
    cases h4
    have hc : t.tag.constructed = false := by
      simp only [declined, Bool.or_eq_false_iff] at hdec; exact hdec.1
    by_cases hu : t.tag.cls = .universal
    swap
    · rw [primSpec, ite_eq_right hu] at h3
      cases h3
      exact ⟨fun h => absurd h.1 hu, fun _ n cps h => by cases h⟩
    rw [primSpec, ite_eq_left hu] at h3
    simp only [hu, hc, true_and]
    obtain ⟨h5, h6⟩ := universal_string h3
    exact ⟨h5, h6⟩

/-! ## Attributes -/

/-- The tag of a string type, as `string_type` tests it. -/
def IsString (t : X509.Spec.Der.Tag) : Prop :=
  t.cls = .universal ∧ t.constructed = false ∧ t.number ∈ stringTypes

theorem string_type_spec (a : cert.Attribute) : names.string_type a ⦃ o => match o with
    | none => ¬IsString (tag a.value.tag)
    | some n => IsString (tag a.value.tag) ∧ n = a.value.tag.number ⦄ := by
  unfold names.string_type
  rw [class_eq_universal, bind_ok]
  have hc : (tag a.value.tag).constructed = a.value.tag.constructed := rfl
  have hk : (tag a.value.tag).cls = cls a.value.tag.«class» := rfl
  have hn : (tag a.value.tag).number = a.value.tag.number.val := rfl
  simp only [IsString, hc, hk, hn, decide_eq_true_eq]
  by_cases h1 : cls a.value.tag.«class» = .universal
  swap
  · simp [h1]
  cases h2 : a.value.tag.constructed with
  | true => simp [h1]
  | false =>
    simp only [h1, Bool.false_eq_true, ite_true, ite_false]
    refine WP.spec_bind (is_string_type_spec _) ?_
    rintro _ rfl
    by_cases h3 : a.value.tag.number.val ∈ stringTypes <;> simp [h3]

theorem chars_of {n : Nat} {c : Bytes} {cps : List Nat} (hn : n = 12 ∨ n = 19)
    (h : decodeString n c = some (.ok cps)) : Chars n c cps := by
  rcases hn with rfl | rfl
  · exact .inl ⟨rfl, c.length + 1, by simpa [decodeString] using h⟩
  · refine .inr ⟨rfl, ?_⟩
    simp only [decodeString, Option.some.injEq] at h
    split at h
    · cases h; rfl
    · cases h

theorem plain_22 {c : Bytes} {cps : List Nat} (h : decodeString 22 c = some (.ok cps)) :
    cps = c.map (·.toNat) := by
  simp only [decodeString, Option.some.injEq] at h
  split at h
  · cases h; rfl
  · cases h

theorem lower_nat (b : UInt8) :
    (if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat + 32 else b.toNat) = (lower b).toNat := by
  revert b; decide +kernel

theorem is_prepared_spec (n : Std.U32) :
    names.is_prepared_type n = ok (decide (n.val = 12 ∨ n.val = 19)) := by
  unfold names.is_prepared_type
  by_cases h : n = 12#u32
  · subst h; rfl
  · have : n.val ≠ 12 := fun e => h (UScalar.eq_of_val_eq e)
    rw [ite_eq_right h]
    simp only [this, false_or, UScalar.eq_equiv]; rfl

theorem oid_domain : decodeOid (bytes names.ID_DOMAIN_COMPONENT.val) = .ok idDomainComponent := by
  oid_const names.ID_DOMAIN_COMPONENT
    [0x09, 0x92, 0x26, 0x89, 0x93, 0xf2, 0x2c, 0x64, 0x01, 0x19]

theorem same_22 (a b : Slice Std.U8) : names.same a b ⦃ x => x =
    (((bytes a.val).map (·.toNat)).map (fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) ==
      ((bytes b.val).map (·.toNat)).map (fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c)) ⦄ := by
  have h : ∀ l : Bytes, (l.map (·.toNat)).map (fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) =
      (l.map lower).map (·.toNat) := by
    intro l; simp only [List.map_map]
    exact List.map_congr_left fun b _ => lower_nat b
  refine WP.spec_mono (same_spec a b) ?_
  intro x hx
  rw [h, h, Bool.eq_iff_iff, hx, beq_iff_eq]
  exact ⟨fun h => by rw [h], fun h => List.map_injective_iff.mpr (fun a b h => UInt8.toNat_inj.mp h) h⟩

theorem attributes_match_spec {a b : cert.Attribute} (ha : AttrOk a) (hb : AttrOk b) :
    names.attributes_match a b ⦃ x => x = Attribute.matches (attrOf a).1 (attrOf b).1 ⦄ := by
  unfold names.attributes_match Attribute.matches
  rw [slice_ne_spec, bind_ok]
  simp only [attrOf]
  have hk : (arcs a.kind == arcs b.kind) = decide (bytes a.kind.val = bytes b.kind.val) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, decodeOid_eq_iff ha.oid hb.oid]
  rw [hk]
  by_cases hkk : bytes a.kind.val = bytes b.kind.val
  swap
  · simp [hkk]
  simp only [hkk, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
  obtain ⟨sa, na⟩ := decode_string ha.whole ha.value
  obtain ⟨sb, nb⟩ := decode_string hb.whole hb.value
  have hencs : (bytes a.value.encoding.val == bytes b.value.encoding.val) =
      decide (bytes a.value.encoding.val = bytes b.value.encoding.val) := beq_eq_decide ..
  rw [hencs]
  refine WP.spec_bind (string_type_spec a) ?_
  intro ta hta
  refine WP.spec_bind (string_type_spec b) ?_
  intro tb htb
  generalize okOr (Der.decode (bytes a.value.encoding.val)) = va at sa na ⊢
  generalize okOr (Der.decode (bytes b.value.encoding.val)) = vb at sb nb ⊢
  cases ta with
  | none =>
    simp only [slice_eq_spec, WP.spec_ok]
    have := na hta
    split
    · exact absurd rfl (this _ _)
    · rfl
  | some n =>
  obtain ⟨hsa, rfl⟩ := hta
  obtain ⟨ca, rfl, hca⟩ := sa hsa
  cases tb with
  | none =>
    simp only [slice_eq_spec, WP.spec_ok]
    have := nb htb
    split
    · exact absurd rfl (this _ _)
    · rfl
  | some m =>
  obtain ⟨hsb, rfl⟩ := htb
  obtain ⟨cb, rfl, hcb⟩ := sb hsb
  have ta : (elt a.value).tag.number = a.value.tag.number.val := rfl
  have tb : (elt b.value).tag.number = b.value.tag.number.val := rfl
  have e22 : ∀ n : Std.U32, (n = 22#u32) = (n.val = 22) := fun n => by rw [UScalar.eq_equiv]; rfl
  simp only [is_prepared_spec, bind_ok, decide_eq_true_eq, ta, tb, eq_const ha.oid oid_domain,
    slice_eq_spec, e22] at hca hcb ⊢
  by_cases pa : a.value.tag.number.val = 12 ∨ a.value.tag.number.val = 19
  · by_cases pb : b.value.tag.number.val = 12 ∨ b.value.tag.number.val = 19
    · simp only [pa, pb, and_self, ite_true]
      exact prepared_spec _ _ _ _ (chars_of pa hca) (chars_of pb hcb)
    · have : a.value.tag.number.val ≠ 22 := by omega
      simp only [pa, pb, this, and_false, false_and, ite_true, ite_false, ite_self, WP.spec_ok]
  · simp only [pa, false_and, ite_false]
    by_cases hd : arcs a.kind = idDomainComponent
    · by_cases h1 : a.value.tag.number.val = 22
      · by_cases h2 : b.value.tag.number.val = 22
        · simp only [hd, h1, h2, and_self, ite_true]
          rw [h1] at hca
          rw [h2] at hcb
          rw [plain_22 hca, plain_22 hcb]
          exact same_22 _ _
        · simp only [hd, h1, h2, and_false, ite_true, ite_false, WP.spec_ok]
      · simp only [hd, h1, false_and, and_false, ite_true, ite_false, WP.spec_ok]
    · simp only [hd, false_and, ite_false, WP.spec_ok]

/-! ## RDNs -/

theorem elems_length : ∀ {ts : List X509.Spec.Der.Tlv} {s : Bytes}, Elems s ts →
    ts.length ≤ s.length
  | [], _, _ => by simp
  | t :: ts, s, h => by
    have hne : s ≠ [] := fun h0 => by rw [h0] at h; have := elems_nil h; cases this
    obtain ⟨t', ts', rest, h1, h2, h3⟩ := elems_cons h hne
    cases h1
    have := elems_length h3
    have := elems_shrink h h3
    simp only [List.length_cons]; omega

theorem list_count_spec (l : Slice Std.U8) {ts : List X509.Spec.Der.Tlv}
    (h : Elems (bytes l.val) ts) : names.count l ⦃ n => n.val = ts.length ⦄ := by
  unfold names.count
  rw [elements_of, bind_ok]
  unfold names.count_loop
  apply loop.spec_decr_nat (fun (x : reader.Elements × Std.Usize) => (left x.1).length)
    (fun x => InBounds x.1 ∧ ∃ post, Elems (left x.1) post ∧ x.2.val + post.length = ts.length)
  · rintro ⟨r, n⟩ ⟨hb, post, hp, hn⟩
    simp only [uncurry_apply_pair] at hb hp hn ⊢
    unfold names.count_loop.body
    refine WP.spec_bind (elements_read_spec hb hp) ?_
    rintro ⟨o, r2⟩ ho
    cases post with
    | nil =>
      simp only at ho
      subst ho
      simpa [core.option.Option.is_some] using hn
    | cons t post =>
      obtain ⟨e, rfl, _, _, hb2, hp2⟩ := ho
      simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some, ite_true]
      have hl := elems_length h
      have hm : (bytes l.val).length ≤ Usize.max := by
        rw [bytes_length]; exact l.property
      simp only [List.length_cons] at hn
      step as ⟨k, hk⟩
      exact ⟨hb2, ⟨post, hp2, by omega⟩, elems_shrink hp hp2⟩
  · exact ⟨inBounds_new l, ts, by rw [left_new]; exact h, by simp⟩

/-- Two attributes of the same type and value encoding have the same encoding. -/
theorem attr_encoding {t u : X509.Spec.Der.Tlv} {a b : Attribute × Bytes}
    {i j r s : Bytes} (hi : readTlv i = .ok (t, r)) (hj : readTlv j = .ok (u, s))
    (ht : t.tag = tagSequence) (hu : u.tag = tagSequence)
    (ha : attrIn t = .ok a) (hb : attrIn u = .ok b)
    (h1 : a.1.type = b.1.type) (h2 : a.1.valueEncoding = b.1.valueEncoding) :
    t.encoding = u.encoding := by
  have key : ∀ {t : X509.Spec.Der.Tlv} {a : Attribute × Bytes}, attrIn t = .ok a →
      ∃ o, readTlv o.encoding = .ok (o, []) ∧ o.tag = univ 6 ∧ decodeOid o.contents = .ok a.1.type ∧
        t.contents = o.encoding ++ a.1.valueEncoding := by
    intro t a h
    unfold attrIn at h
    obtain ⟨x, h3, h4⟩ := bind_ok_inv h
    cases h4
    have h3 := parseAll_inv h3
    rw [parser_bind] at h3
    obtain ⟨⟨ty, m⟩, h4, h5⟩ := bind_ok_inv h3
    obtain ⟨o, h6, h7, h8⟩ := oid_inv h4
    simp only [parser_bind, parser_lift, parser_pure] at h5
    obtain ⟨⟨v, m'⟩, h9, h10⟩ := bind_ok_inv h5
    obtain ⟨⟨val, m''⟩, h11, h12⟩ := bind_ok_inv h10
    obtain ⟨val', h13, h14⟩ := bind_ok_inv h11
    cases h14
    cases h12
    have h15 := (readTlv_prefix _ _ _ (liftDer_inv h9)).1
    have h16 := (readTlv_prefix _ _ _ h6).1
    refine ⟨o, readTlv_self h6, h7, h8, ?_⟩
    rw [h16, h15]; simp
  obtain ⟨o, h3, h4, h5, h6⟩ := key ha
  obtain ⟨p, h7, h8, h9, h10⟩ := key hb
  have hc : o.contents = p.contents := decodeOid_injective h5 (by rw [h9, h1])
  have he := encoding_unique (by rw [h4]; decide) h3 h7 (by rw [h4, h8]) hc
  exact encoding_unique (by rw [ht]; decide) hi hj (by rw [ht, hu]) (by rw [h6, h10, he, h2])

/-- The elements of a list of attributes and what they hold. -/
def AttrElems (c : Bytes) (l : List (Attribute × Bytes)) (ts : List X509.Spec.Der.Tlv) : Prop :=
  Elems c ts ∧ List.Forall₂ (fun t b => t.tag = tagSequence ∧ attrIn t = .ok b) ts l

theorem attr_elems {c : Bytes} {l : List (Attribute × Bytes)}
    (h : sequenceOf attributeTypeAndValue c = .ok l) : ∃ ts, AttrElems c l ts :=
  Taken.parts attribute_one (sequenceOf_ok h).1

/-- An element of an attribute that decoded, read again. -/
theorem read_attribute {c : Bytes} {l : List (Attribute × Bytes)} {ts : List X509.Spec.Der.Tlv}
    (h : AttrElems c l ts) (e : reader.Element) (he : elt e ∈ ts) (hw : Whole e) :
    ∃ b ∈ l, attrIn (elt e) = .ok b ∧
      cert.checked_attribute e ⦃ x => ∃ a, x = .Ok a ∧ attrOf a = b ∧ AttrOk a ⦄ := by
  obtain ⟨b, hb, ht, hq⟩ := (forall₂_mem h.2).1 _ he
  refine ⟨b, hb, hq, checked_attribute_spec hw ?_⟩
  rw [attribute_one, element_of hw ht, cert_bind_ok, hq, cert_bind_ok]

/-- What the attribute in an element matches, as a test on the element. -/
def attrTest (f : Attribute → Bool) (t : X509.Spec.Der.Tlv) : Bool :=
  match attrIn t with
  | .ok b => f b.1
  | .error _ => false

theorem any_attr {c : Bytes} {l : List (Attribute × Bytes)} {ts : List X509.Spec.Der.Tlv}
    (h : AttrElems c l ts) (f : Attribute → Bool) : ts.any (attrTest f) = (l.map (·.1)).any f := by
  replace h := h.2
  clear c
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.any_cons, List.map_cons, List.any_cons, ih, attrTest, h.2]

theorem any_matches_spec {a : cert.Attribute} (ha : AttrOk a) (b : Slice Std.U8)
    {l : List (Attribute × Bytes)} {ts : List X509.Spec.Der.Tlv} (h : AttrElems (bytes b.val) l ts) :
    scan.any_element names.MatchesAttribute.Insts.X509_verifyScanElementTest b a ⦃ x =>
      x = .Ok ((l.map (·.1)).any (Attribute.matches (attrOf a).1)) ⦄ := by
  rw [← any_attr h]
  refine any_element_spec _ b a h.1 _ ?_
  intro e he hw
  change names.MatchesAttribute.Insts.X509_verifyScanElementTest.holds a e ⦃ _ ⦄
  unfold names.MatchesAttribute.Insts.X509_verifyScanElementTest.holds
  obtain ⟨b', _, hq, hs⟩ := read_attribute h e he hw
  refine WP.spec_bind hs ?_
  rintro _ ⟨c, rfl, rfl, hc⟩
  accepted
  refine WP.spec_bind (attributes_match_spec ha hc) ?_
  rintro _ rfl
  simp only [WP.spec_ok, attrTest, hq]

theorem elems_self : ∀ {ts : List X509.Spec.Der.Tlv} {s : Bytes}, Elems s ts →
    ∀ t ∈ ts, readTlv t.encoding = .ok (t, [])
  | [], _, _ => by simp
  | t :: ts, s, h => by
    have hne : s ≠ [] := fun h0 => by rw [h0] at h; have := elems_nil h; cases this
    obtain ⟨t', ts', rest, h1, h2, h3⟩ := elems_cons h hne
    cases h1
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact readTlv_self h2
    · exact elems_self h3 u hu

theorem encodings_eq {ts : List X509.Spec.Der.Tlv} {la : List (Attribute × Bytes)}
    (ha : List.Forall₂ (fun t b => t.tag = tagSequence ∧ attrIn t = .ok b) ts la) :
    ∀ {us : List X509.Spec.Der.Tlv} {lb : List (Attribute × Bytes)},
      List.Forall₂ (fun t b => t.tag = tagSequence ∧ attrIn t = .ok b) us lb →
      (∀ t ∈ ts, readTlv t.encoding = .ok (t, [])) → (∀ t ∈ us, readTlv t.encoding = .ok (t, [])) →
      Rdn.sameEncoding (la.map (·.1)) (lb.map (·.1)) = true →
      ts.map (·.encoding) = us.map (·.encoding) := by
  induction ha with
  | nil =>
    intro us lb hb _ _ h
    cases hb with
    | nil => rfl
    | cons => simp [Rdn.sameEncoding] at h
  | cons h1 _ ih =>
    intro us lb hb hs ht h
    cases hb with
    | nil => simp [Rdn.sameEncoding] at h
    | cons h2 hb =>
      simp only [Rdn.sameEncoding, List.map_cons, List.length_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h3, ⟨h4, h5⟩, h6⟩ := h
      rw [List.map_cons, List.map_cons, attr_encoding (hs _ (by simp)) (ht _ (by simp)) h1.1 h2.1
        h1.2 h2.2 h4 h5, ih hb (fun t h => hs t (by simp [h])) (fun t h => ht t (by simp [h]))]
      simp only [Rdn.sameEncoding, Bool.and_eq_true, beq_iff_eq]
      exact ⟨by simpa using h3, h6⟩

theorem zip_self {α : Type} : ∀ {l : List α} {x y : α}, (x, y) ∈ l.zip l → x = y
  | [], _, _, h => by simp at h
  | a :: l, x, y, h => by
    rw [List.zip_cons_cons] at h
    rcases List.mem_cons.mp h with h | h
    · cases h; rfl
    · exact zip_self h

theorem same_refl (a : Rdn) : Rdn.sameEncoding a a = true := by
  simp only [Rdn.sameEncoding, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  rintro ⟨x, y⟩ h
  simp [zip_self h]

/-- Equal type and value encodings give equal attribute encodings, so equal contents octets. -/
theorem same_encoding {c d : Bytes} {la lb : List (Attribute × Bytes)}
    (ha : sequenceOf attributeTypeAndValue c = .ok la)
    (hb : sequenceOf attributeTypeAndValue d = .ok lb) :
    Rdn.sameEncoding (la.map (·.1)) (lb.map (·.1)) = decide (c = d) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨ts, h1, h2⟩ := attr_elems ha
    obtain ⟨us, h3, h4⟩ := attr_elems hb
    rw [h1.flat, h3.flat, encodings_eq h2 h4 (elems_self h1) (elems_self h3) h]
  · rintro rfl
    rw [ha] at hb
    cases hb
    exact same_refl _

theorem rdns_match_spec (a b : Slice Std.U8) {la lb : List (Attribute × Bytes)}
    (ha : sequenceOf attributeTypeAndValue (bytes a.val) = .ok la)
    (hb : sequenceOf attributeTypeAndValue (bytes b.val) = .ok lb) :
    names.rdns_match a b ⦃ x =>
      x = Rdn.matchesUpTo (some 16) (la.map (·.1)) (lb.map (·.1)) ⦄ := by
  unfold names.rdns_match Rdn.matchesUpTo
  rw [slice_eq_spec, bind_ok, same_encoding ha hb]
  by_cases he : bytes a.val = bytes b.val
  · simp [he]
  simp only [he, decide_false, Bool.false_eq_true, ite_false, Bool.false_or]
  obtain ⟨ts, h1⟩ := attr_elems ha
  obtain ⟨us, h2⟩ := attr_elems hb
  have hl1 : (la.map (·.1)).length = ts.length := by rw [List.length_map, h1.2.length_eq]
  have hl2 : (lb.map (·.1)).length = us.length := by rw [List.length_map, h2.2.length_eq]
  rw [hl1, hl2]
  refine WP.spec_bind (list_count_spec a h1.1) ?_
  intro n hn
  have hm : names.MAX_MATCHED_RDN_ATTRIBUTES.val = 16 := by simp [names.MAX_MATCHED_RDN_ATTRIBUTES]
  by_cases h16 : ts.length ≤ 16
  swap
  · rw [ite_eq_left (by scalar_tac)]; simp [h16]
  rw [ite_eq_right (by scalar_tac)]
  refine WP.spec_bind (list_count_spec b h2.1) ?_
  intro m hm'
  by_cases hnm : ts.length = us.length
  swap
  · rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv]; omega)]; simp [hnm]
  rw [ite_eq_right (by simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, not_not]; omega)]
  have hany := any_element_spec names.Unmatched.Insts.X509_verifyScanElementTest a b h1.1
    (attrTest fun x => !(lb.map (·.1)).any (Attribute.matches x)) (by
      intro e he hw
      change names.Unmatched.Insts.X509_verifyScanElementTest.holds b e ⦃ _ ⦄
      unfold names.Unmatched.Insts.X509_verifyScanElementTest.holds
      obtain ⟨b', _, hq, hs⟩ := read_attribute h1 e he hw
      refine WP.spec_bind hs ?_
      rintro _ ⟨c, rfl, rfl, hc⟩
      accepted
      refine WP.spec_bind (any_matches_spec hc b h2) ?_
      rintro _ rfl
      accepted
      simp only [WP.spec_ok, attrTest, hq]
      cases (lb.map (·.1)).any (Attribute.matches (attrOf c).1) <;> rfl)
  refine WP.spec_bind hany ?_
  rintro _ rfl
  rw [hnm] at h16
  simp only [WP.spec_ok, any_attr h1, h16, hnm, Option.all_some, decide_true, beq_self_eq_true,
    Bool.true_and]
  rw [List.all_eq_not_any_not]
  cases (la.map (·.1)).any fun x => !(lb.map (·.1)).any (Attribute.matches x) <;> simp

/-! ## Names -/

/-- The elements of a list of RDNs and what they hold. -/
def RdnElems (c : Bytes) (l : List Rdn) (ts : List X509.Spec.Der.Tlv) : Prop :=
  Elems c ts ∧ List.Forall₂ (fun t b => t.tag = tagSet ∧ rdnIn t = .ok b) ts l

theorem rdn_elems {n : cert.Name} (h : NameOk n) : ∃ ts, RdnElems (bytes n.rdns.val) (nameOf n).rdns ts :=
  Taken.parts rdn_one (sequenceOf_ok h).1

theorem rdn_attrs {t : X509.Spec.Der.Tlv} {r : Rdn} (h : rdnIn t = .ok r) :
    ∃ l, sequenceOf attributeTypeAndValue t.contents = .ok l ∧ r = l.map (·.1) := by
  unfold rdnIn at h
  obtain ⟨l, h1, h2⟩ := bind_ok_inv h
  refine ⟨l, h1, ?_⟩
  cases he : l.isEmpty with
  | true => simp only [he, ite_true] at h2; cases h2
  | false =>
    simp only [he, Bool.false_eq_true, ite_false] at h2
    cases hs : sortedSetOf (l.map (·.2)) with
    | false => simp only [hs, Bool.not_false, ite_true] at h2; cases h2
    | true => simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false] at h2; cases h2; rfl

theorem within_loop_spec (a b : reader.Reader) {ta tb : List X509.Spec.Der.Tlv} {la lb : List Rdn}
    (ha : InBounds a) (hb : InBounds b) (hea : RdnElems (left a) la ta)
    (heb : RdnElems (left b) lb tb) : names.rdns_within_loop a b ⦃ x =>
      x = (decide (lb.length ≤ la.length) &&
        (la.zip lb).all fun (x, y) => Rdn.matchesUpTo (some 16) x y) ⦄ := by
  unfold names.rdns_within_loop
  apply loop.spec_decr_nat (fun (x : reader.Elements × reader.Elements) => (left x.2).length)
    (fun x => InBounds x.1 ∧ InBounds x.2 ∧ ∃ la' lb' ta' tb', RdnElems (left x.1) la' ta' ∧
      RdnElems (left x.2) lb' tb' ∧
      (decide (lb.length ≤ la.length) &&
        (la.zip lb).all fun (x, y) => Rdn.matchesUpTo (some 16) x y) =
      (decide (lb'.length ≤ la'.length) &&
        (la'.zip lb').all fun (x, y) => Rdn.matchesUpTo (some 16) x y))
  · rintro ⟨r, s⟩ ⟨hr, hs, la', lb', ta', tb', h1, h2, he⟩
    simp only [uncurry_apply_pair] at hr hs h1 h2 ⊢
    rw [he]
    unfold names.rdns_within_loop.body
    refine WP.spec_bind (elements_read_spec hs h2.1) ?_
    rintro ⟨o, s2⟩ ho
    obtain ⟨h1e, h1f⟩ := h1
    obtain ⟨h2e, h2f⟩ := h2
    cases h2f with
    | nil =>
      simp only at ho
      subst ho
      simp
    | cons hy h2f =>
      obtain ⟨e, rfl, rfl, hew, hs2, hes⟩ := ho
      simp only [uncurry_apply_pair]
      refine WP.spec_bind (elements_read_spec hr h1e) ?_
      rintro ⟨o, r2⟩ ho
      cases h1f with
      | nil =>
        simp only at ho
        subst ho
        simp
      | cons hx h1f =>
        obtain ⟨d, rfl, rfl, hdw, hr2, her⟩ := ho
        simp only [uncurry_apply_pair]
        obtain ⟨ld, hd1, rfl⟩ := rdn_attrs hx.2
        obtain ⟨le, he1, rfl⟩ := rdn_attrs hy.2
        refine WP.spec_bind (rdns_match_spec d.contents e.contents hd1 he1) ?_
        rintro _ rfl
        simp only [List.length_cons, Nat.add_le_add_iff_right, List.zip_cons_cons, List.all_cons]
        cases Rdn.matchesUpTo (some 16) (ld.map (·.1)) (le.map (·.1)) with
        | false => simp
        | true =>
          simp only [ite_true, Bool.true_and, WP.spec_ok]
          exact ⟨⟨hr2, hs2, _, _, _, _, ⟨her, h1f⟩, ⟨hes, h2f⟩, rfl⟩, elems_shrink h2e hes⟩
  · exact ⟨ha, hb, la, lb, ta, tb, hea, heb, rfl⟩

theorem name_within_spec (a b : cert.Name) (ha : NameOk a) (hb : NameOk b) :
    names.Name.within a b ⦃ x => x = Name.withinUpTo (some 16) (nameOf a) (nameOf b) ⦄ := by
  obtain ⟨ta, h1⟩ := rdn_elems ha
  obtain ⟨tb, h2⟩ := rdn_elems hb
  unfold names.Name.within names.rdns_within
  rw [elements_of, bind_ok, elements_of, bind_ok]
  exact within_loop_spec _ _ (inBounds_new _) (inBounds_new _) (by rw [left_new]; exact h1)
    (by rw [left_new]; exact h2)

theorem name_matches_spec (a b : cert.Name) (ha : NameOk a) (hb : NameOk b) :
    names.Name.matches a b ⦃ x => x = Name.matchesUpTo (some 16) (nameOf a) (nameOf b) ⦄ := by
  obtain ⟨ta, h1⟩ := rdn_elems ha
  obtain ⟨tb, h2⟩ := rdn_elems hb
  unfold names.Name.matches Name.matchesUpTo
  rw [slice_eq_spec, bind_ok]
  by_cases he : bytes a.rdns.val = bytes b.rdns.val
  · have hr : (nameOf a).rdns = (nameOf b).rdns := by simp only [nameOf, he]
    simp only [he, decide_true, ite_true, WP.spec_ok, hr, beq_self_eq_true, Bool.true_and]
    symm
    rw [List.all_eq_true]
    rintro ⟨x, y⟩ h
    simp [Rdn.matchesUpTo, zip_self h, same_refl]
  simp only [he, decide_false, Bool.false_eq_true, ite_false]
  refine WP.spec_bind (list_count_spec a.rdns h1.1) ?_
  intro n hn
  refine WP.spec_bind (list_count_spec b.rdns h2.1) ?_
  intro m hm
  rw [h1.2.length_eq] at hn
  rw [h2.2.length_eq] at hm
  by_cases h : (nameOf a).rdns.length = (nameOf b).rdns.length
  · rw [ite_eq_left (UScalar.eq_of_val_eq (by omega))]
    refine WP.spec_mono (name_within_spec a b ha hb) ?_
    rintro _ rfl
    simp [Name.withinUpTo, h]
  · rw [ite_eq_right (fun e => h (by rw [← hn, ← hm, e]))]
    simp [h]

end X509Verify
