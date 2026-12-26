import X509Verify.Proofs.RsaValues

/-!
# RSA algorithm parameters (RFC 4055 sections 2 and 3)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

theorem oid_pss : decodeOid (bytes signature.ID_RSASSA_PSS.val) = .ok Rsa.Spec.Asn1.idRsassaPss := by
  oid_const signature.ID_RSASSA_PSS [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0a]
theorem oid_mgf1 : decodeOid (bytes signature.ID_MGF1.val) = .ok Rsa.Spec.Asn1.idMgf1 := by
  oid_const signature.ID_MGF1 [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x08]
theorem oid_sha1 : decodeOid (bytes signature.ID_SHA1.val) = .ok Rsa.Spec.Asn1.idSha1 := by
  oid_const signature.ID_SHA1 [0x2b, 0x0e, 0x03, 0x02, 0x1a]

/-- Contents octets of an object identifier, for rsa-verify's reading of them. -/
def RsaOidOk (o : Slice Std.U8) : Prop := decodeOid (bytes o.val) = .ok (RsaVerify.oidOf o.val)

/-- Contents octets of an INTEGER, for rsa-verify's reading of them. -/
def RsaIntOk (i : Slice Std.U8) : Prop := decodeInteger (bytes i.val) = .ok (RsaVerify.intOf i.val)

theorem rsaOid_of {o : Slice Std.U8} {i : List Nat} (h : decodeOid (bytes o.val) = .ok i) :
    i = RsaVerify.oidOf o.val ∧ RsaOidOk o := by
  have := oidOf_eq h
  exact ⟨this.symm, by rw [RsaOidOk, this]; exact h⟩

theorem rsaInt_of {o : Slice Std.U8} {i : Int} (h : decodeInteger (bytes o.val) = .ok i) :
    i = RsaVerify.intOf o.val ∧ RsaIntOk o := by
  have := rsaIntOf_eq h
  exact ⟨this.symm, by rw [RsaIntOk, this]; exact h⟩

/-- With octets left, peeking at the tag before reading the element changes nothing. -/
theorem peek_read {α : Type} (s : Bytes) (h : s ≠ [])
    (f : Option X509.Spec.Der.Tag × Bytes → Except X509.Spec.Error α)
    (k : X509.Spec.Der.Tlv × Bytes → Except X509.Spec.Error α)
    (hf : ∀ t, f (some t, s) = (liftDer (readTlv s) >>= k)) :
    (peekTag s >>= f) = (liftDer (readTlv s) >>= k) := by
  rw [peekTag_eq s h]
  cases hd : decodeTag s with
  | error e =>
    have : readTlv s = .error e := by unfold readTlv; rw [hd]; rfl
    rw [this]; rfl
  | ok x =>
    simp only [liftDer_ok, cert_bind_ok]
    exact hf _

/-! ## HashAlgorithm -/

/-- The parameters of a `HashAlgorithm` after its identifier `o`. -/
def hashRest (o : List Nat) : Parser Rsa.Spec.Asn1.HashAlgorithm := do
  match ← peekTag with
  | none => pure ⟨o, .absent⟩
  | some _ => do
    let p ← fun input => liftDer (readTlv input)
    if p.tag = tagNull then
      StateT.lift (liftDer (decodeNull p.contents))
      pure ⟨o, .null⟩
    else
      discard <| StateT.lift (decodeElement p)
      pure ⟨o, .other ⟨p.encoding.toArray⟩⟩

theorem hashRest_nil (o : List Nat) : hashRest o [] = .ok (⟨o, .absent⟩, []) := rfl

theorem hashRest_ne (o : List Nat) {s : Bytes} (h : s ≠ []) : hashRest o s =
    (liftDer (readTlv s) >>= fun x =>
      if x.1.tag = tagNull then liftDer (decodeNull x.1.contents) >>= fun _ => .ok (⟨o, .null⟩, x.2)
      else liftDer (Der.decode x.1.encoding) >>= fun _ =>
        .ok (⟨o, .other ⟨x.1.encoding.toArray⟩⟩, x.2)) := by
  unfold hashRest
  refine peek_read s h _ _ fun t => ?_
  accepted
  cases readTlv s with
  | error e => rfl
  | ok x =>
    simp only [liftDer_ok, cert_bind_ok]
    by_cases hn : x.1.tag = tagNull
    · simp only [hn, ite_true]
      cases decodeNull x.1.contents <;> rfl
    · simp only [hn, ite_false]
      cases Der.decode x.1.encoding <;> rfl

/-- The contents of a `HashAlgorithm`'s SEQUENCE. -/
def hashContents : Parser Rsa.Spec.Asn1.HashAlgorithm := oid >>= hashRest

theorem rsaHashAlgorithm_eq (t : X509.Spec.Der.Tlv) : rsaHashAlgorithm t =
    parseAll (do
      let s ← element tagSequence
      StateT.lift (parseAll hashContents s.contents)) t.contents := rfl

/-- `hash_algorithm` reads a `HashAlgorithm`'s contents as the specification does. -/
theorem hash_algorithm_spec (v : Slice Std.U8) :
    signature.hash_algorithm v ⦃ x =>
      Match (fun a b => b = RsaVerify.hashAlgOf a ∧ RsaOidOk a.algorithm) x
        (parseAll hashContents (bytes v.val)) ⦄ := by
  unfold signature.hash_algorithm hashContents
  accepted
  reads (oid_spec (inBounds_new v)) with o i r hs hr hb
  obtain ⟨rfl, ho⟩ := hr
  obtain ⟨hi, hok⟩ := rsaOid_of ho
  rw [is_empty_spec hb, bind_ok]
  by_cases hl : left r = []
  · simp only [hl, decide_true, ite_true, hashRest_nil]
    accepted
    finishes hb
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨by rw [hi]; rfl, hok⟩
  · simp only [hl, decide_false, Bool.false_eq_true, ite_false, hashRest_ne _ hl]
    tags
    reads (any_spec hb) with e t r4 hs4 hr4 hb4
    obtain ⟨rfl, hw⟩ := hr4
    rw [tag_eq, bind_ok, show tag (utag 5#u32) = tagNull from rfl]
    by_cases hn : tag e.tag = tagNull
    · simp only [elt_tag, elt_contents, elt_encoding, hn, decide_true, ite_true]
      agrees (decode_null_spec e.contents) with u w hs5 hr5
      finishes hb4
      simp only [WP.spec_ok, match_ok_ok]
      exact ⟨by rw [hi]; rfl, hok⟩
    · simp only [elt_tag, elt_contents, elt_encoding, hn, decide_false, Bool.false_eq_true, ite_false]
      agrees (decode_element_spec e _ hw) with u w hs5 hr5
      finishes hb4
      simp only [WP.spec_ok, match_ok_ok]
      refine ⟨?_, hok⟩
      rw [hi]; simp only [RsaVerify.hashAlgOf, RsaVerify.simpleOf, oct_eq]; rfl

theorem hash_algorithm_in_spec (v : Slice Std.U8) (t : X509.Spec.Der.Tlv)
    (ht : t.contents = bytes v.val) :
    signature.hash_algorithm_in v ⦃ x =>
      Match (fun a b => b = RsaVerify.hashAlgOf a ∧ RsaOidOk a.algorithm) x (rsaHashAlgorithm t) ⦄ := by
  unfold signature.hash_algorithm_in
  rw [rsaHashAlgorithm_eq, ht]
  accepted
  reads (element_spec (inBounds_new v) der.SEQUENCE tag_SEQUENCE) with e s r hs hr hb
  rcases hr with ⟨⟨rfl, hw⟩, _⟩
  matches (by simpa only [parseAll_eq] using hash_algorithm_spec e.contents) with a b hs2 hr2
  finishes hb
  simpa using hr2

/-! ## MaskGenAlgorithm -/

/-- The parameters of a `MaskGenAlgorithm` after its identifier `o`. -/
def maskRest (o : List Nat) : Parser Rsa.Spec.Asn1.MaskGenAlgorithm := do
  match ← peekTag with
  | none => pure ⟨o, .absent⟩
  | some _ => do
    let h ← fun input => liftDer (readTlv input)
    if o = Rsa.Spec.Asn1.idMgf1 ∧ h.tag = tagSequence then
      let ha ← StateT.lift (rsaHashAlgorithm ⟨tagSequence, h.encoding, h.encoding⟩)
      pure ⟨o, .hashAlgorithm ha⟩
    else pure ⟨o, .other ⟨h.encoding.toArray⟩⟩

theorem maskRest_nil (o : List Nat) : maskRest o [] = .ok (⟨o, .absent⟩, []) := rfl

theorem maskRest_ne (o : List Nat) {s : Bytes} (h : s ≠ []) : maskRest o s =
    (liftDer (readTlv s) >>= fun x =>
      if o = Rsa.Spec.Asn1.idMgf1 ∧ x.1.tag = tagSequence then
        rsaHashAlgorithm ⟨tagSequence, x.1.encoding, x.1.encoding⟩ >>= fun ha =>
          .ok (⟨o, .hashAlgorithm ha⟩, x.2)
      else .ok (⟨o, .other ⟨x.1.encoding.toArray⟩⟩, x.2)) := by
  unfold maskRest
  refine peek_read s h _ _ fun t => ?_
  accepted
  cases readTlv s with
  | error e => rfl
  | ok x =>
    simp only [liftDer_ok, cert_bind_ok]
    by_cases hn : o = Rsa.Spec.Asn1.idMgf1 ∧ x.1.tag = tagSequence
    · simp only [hn, and_self, ite_true]
      cases rsaHashAlgorithm ⟨tagSequence, x.1.encoding, x.1.encoding⟩ <;> rfl
    · simp only [hn, ite_false]

/-- A whole `HashAlgorithm` element reads as its contents. -/
theorem rsaHashAlgorithm_whole {e : reader.Element} (hw : Whole e) (ht : tag e.tag = tagSequence) :
    rsaHashAlgorithm ⟨tagSequence, bytes e.encoding.val, bytes e.encoding.val⟩ =
      parseAll hashContents (bytes e.contents.val) := by
  rw [rsaHashAlgorithm_eq]
  simp only [parseAll_eq, parser_bind, element_eq]
  rw [hw]
  simp only [liftDer_ok, cert_bind_ok, elt_tag, ht, ne_eq, not_true, ite_false, parser_lift, elt_contents]
  cases (hashContents (bytes e.contents.val) >>= fun x => if x.2 = [] then Except.ok x.1 else
    Except.error (.der .trailingData)) <;> rfl

def maskContents : Parser Rsa.Spec.Asn1.MaskGenAlgorithm := oid >>= maskRest

theorem rsaMaskGen_eq (t : X509.Spec.Der.Tlv) : rsaMaskGen t =
    parseAll (do
      let s ← element tagSequence
      StateT.lift (parseAll maskContents s.contents)) t.contents := rfl

/-- The identifiers of a mask generation function decode. -/
structure RsaMaskOk (m : rsa_verify.asn1.MaskGenAlgorithm) : Prop where
  oid : RsaOidOk m.algorithm
  hash : ∀ h, m.parameters = .HashAlgorithm h → RsaOidOk h.algorithm

theorem mask_gen_spec (v : Slice Std.U8) :
    signature.mask_gen v ⦃ x => Match (fun a b => b = RsaVerify.maskGenOf a ∧ RsaMaskOk a) x
      (parseAll maskContents (bytes v.val)) ⦄ := by
  unfold signature.mask_gen maskContents
  accepted
  reads (oid_spec (inBounds_new v)) with o i r hs hr hb
  obtain ⟨rfl, ho⟩ := hr
  obtain ⟨hi, hok⟩ := rsaOid_of ho
  rw [is_empty_spec hb, bind_ok]
  by_cases hl : left r = []
  · simp only [hl, decide_true, ite_true, maskRest_nil]
    accepted
    finishes hb
    simp only [WP.spec_ok, match_ok_ok]
    exact ⟨by rw [hi]; rfl, hok, fun h hh => by cases hh⟩
  · simp only [hl, decide_false, Bool.false_eq_true, ite_false, maskRest_ne _ hl]
    reads (any_spec hb) with e t r4 hs4 hr4 hb4
    obtain ⟨rfl, hw⟩ := hr4
    rw [eq_const ho oid_mgf1, bind_ok]
    by_cases hm : arcs o = Rsa.Spec.Asn1.idMgf1
    · simp only [hm, decide_true, ite_true, true_and]
      rw [tag_eq, bind_ok, tag_SEQUENCE]
      by_cases hn : tag e.tag = tagSequence
      · simp only [elt_tag, elt_contents, elt_encoding, hn, decide_true, ite_true, rsaHashAlgorithm_whole hw hn]
        matches (hash_algorithm_spec e.contents) with a b hs5 hr5
        obtain ⟨rfl, ha⟩ := hr5
        finishes hb4
        simp only [WP.spec_ok, match_ok_ok]
        exact ⟨by rw [← hm, hi]; rfl, hok, fun h hh => by cases hh; exact ha⟩
      · simp only [elt_tag, elt_contents, elt_encoding, hn, decide_false, Bool.false_eq_true, ite_false]
        accepted
        finishes hb4
        simp only [WP.spec_ok, match_ok_ok]
        refine ⟨?_, hok, fun h hh => by cases hh⟩
        rw [← hm, hi]; simp only [RsaVerify.maskGenOf, RsaVerify.maskGenParamsOf, oct_eq]; rfl
    · simp only [hm, decide_false, Bool.false_eq_true, ite_false, false_and]
      accepted
      finishes hb4
      simp only [WP.spec_ok, match_ok_ok]
      refine ⟨?_, hok, fun h hh => by cases hh⟩
      rw [hi]; simp only [RsaVerify.maskGenOf, RsaVerify.maskGenParamsOf, oct_eq]; rfl

theorem mask_gen_in_spec (v : Slice Std.U8) (t : X509.Spec.Der.Tlv) (ht : t.contents = bytes v.val) :
    signature.mask_gen_in v ⦃ x => Match (fun a b => b = RsaVerify.maskGenOf a ∧ RsaMaskOk a) x
      (rsaMaskGen t) ⦄ := by
  unfold signature.mask_gen_in
  rw [rsaMaskGen_eq, ht]
  accepted
  reads (element_spec (inBounds_new v) der.SEQUENCE tag_SEQUENCE) with e s r hs hr hb
  rcases hr with ⟨⟨rfl, hw⟩, _⟩
  matches (by simpa only [parseAll_eq] using mask_gen_spec e.contents) with a b hs2 hr2
  finishes hb
  simpa using hr2

theorem integer_in_spec (v : Slice Std.U8) :
    signature.integer_in v ⦃ x => Match (fun a b => b = RsaVerify.intOf a.val ∧ RsaIntOk a) x
      (parseAll integer (bytes v.val)) ⦄ := by
  unfold signature.integer_in
  accepted
  reads (integer_spec (inBounds_new v)) with a b r hs hr hb
  obtain ⟨rfl, ha⟩ := hr
  finishes hb
  simp only [WP.spec_ok, match_ok_ok]
  exact rsaInt_of ha

end X509Verify
