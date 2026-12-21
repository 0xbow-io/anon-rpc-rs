import X509Verify.Proofs.NameConstraints

/-!
# The extensions of one certificate

`Decoded::decode` is the specification's `Extensions.decode`: one pass collects the values of the
extensions this profile processes, and each is decoded in the specification's order.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

theorem oid_server_auth : decodeOid (bytes extensions.ID_KP_SERVER_AUTH.val) =
    .ok idKpServerAuth := by oid_const extensions.ID_KP_SERVER_AUTH
    [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01]

theorem ValueHeld.find {exts : List Extension} (h : (exts.map (·.id)).Nodup) {i : List Nat}
    {o : Option (Slice Std.U8)} (ho : ValueHeld exts i o) :
    (exts.find? (fun x => decide (x.id = i))).map (·.value) = o.map (fun v => bytes v.val) := by
  cases o with
  | none =>
    rw [Option.map_none, Option.map_eq_none_iff, List.find?_eq_none]
    intro b hb
    simpa using ho.none rfl b hb
  | some v =>
    obtain ⟨b, hb, rfl, hv⟩ := ho.found v rfl
    rw [find_nodup h hb, Option.map_some, Option.map_some, hv]

/-- The extensions that the elements `pre` hold. -/
def extsIn (pre : List X509.Spec.Der.Tlv) : List Extension :=
  pre.filterMap fun t => match extIn t with
    | .ok b => some b
    | .error _ => none

theorem extsIn_snoc (pre : List X509.Spec.Der.Tlv) {t : X509.Spec.Der.Tlv} {b : Extension}
    (h : extIn t = .ok b) : extsIn (pre ++ [t]) = extsIn pre ++ [b] := by
  simp [extsIn, List.filterMap_append, h]

theorem extsIn_all {ts : List X509.Spec.Der.Tlv} {l : List Extension}
    (h : List.Forall₂ (fun t b => t.tag = tagSequence ∧ extIn t = .ok b) ts l) : extsIn ts = l := by
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [extsIn, List.filterMap_cons, hr.2] at ih ⊢
    rw [ih]

theorem values_of_spec (e : cert.Extensions) (h : ExtsOk e) :
    extensions.Values.of e ⦃ x => ∃ v, x = .Ok v ∧ Collected (extsOf e) v ⦄ := by
  obtain ⟨ts, h1, h2⟩ := ext_elems h
  obtain ⟨hf, hg⟩ := forall₂_mem h2
  unfold extensions.Values.of
  refine WP.spec_bind empty_spec ?_
  intro v0 hv0
  refine WP.spec_bind (each_element_spec extensions.Collect.Insts.X509_verifyScanElementStepAValues
    e () _ h1 (fun pre s => Collected (extsIn pre) s) (fun _ _ => False) ?_ ?_) ?_
  · exact hv0
  · intro pre x post s hts hw hi
    change extensions.Collect.Insts.X509_verifyScanElementStepAValues.element () x s ⦃ _ ⦄
    unfold extensions.Collect.Insts.X509_verifyScanElementStepAValues.element
    obtain ⟨b, hb, _, hx⟩ := hf (elt x) (by simp [hts])
    refine WP.spec_bind (checked_extension_spec x.contents rfl hx) ?_
    rintro _ ⟨a, rfl, rfl, hok⟩
    accepted
    refine WP.spec_bind (id_ce_arc_spec a.id hok) ?_
    intro o ho
    refine WP.spec_bind (add_spec hi ho) ?_
    intro v hv
    simp only [WP.spec_ok]
    rw [extsIn_snoc pre hx]
    exact hv
  · rintro ⟨x, s⟩ hx
    cases x with
    | Err er => exact hx.elim
    | Ok u =>
      accepted
      simp only [WP.spec_ok]
      exact ⟨s, rfl, by rw [← extsIn_all h2]; exact hx⟩

/-- The decoded extensions are the specification's. Lists stay as their contents octets. -/
structure ExtRel (a : extensions.Decoded) (b : Extensions) : Prop where
  basic : Option.Rel BcRel a.basic_constraints b.basicConstraints
  usage : Option.Rel (fun a b => b = bitsOf a ∧ BitsOk a) a.key_usage b.keyUsage
  purpose : Option.Rel (ListRel oid) a.ext_key_usage b.extKeyUsage
  altName : Option.Rel (fun a b => ListRel generalName a b ∧ b.all addressLength) a.subject_alt_name
    b.subjectAltName
  constraints : Option.Rel NcRel a.name_constraints b.nameConstraints
  unknown : a.unknown_critical = b.unknownCritical

/-- An optional value, decoded with `f`. -/
def valueOf {α : Type} (f : Bytes → Except X509.Spec.Error α) :
    Option (Slice Std.U8) → Except X509.Spec.Error (Option α)
  | none => .ok none
  | some v => f (bytes v.val) >>= fun x => .ok (some x)

theorem mapM_value {α : Type} (o : Option Extension) (f : Bytes → Except X509.Spec.Error α)
    {v : Option (Slice Std.U8)} (h : o.map (·.value) = v.map (fun v => bytes v.val)) :
    o.mapM (fun e => f e.value) = valueOf f v := by
  cases o <;> cases v <;> simp at h
  · rfl
  · rw [Option.mapM_some, h]; rfl

/-- One optional value `o`, decoded as `spec` says or absent, then `next`. -/
macro "decodes " o:ident spec:term:max rel:term:max " then " next:tacticSeq : tactic =>
  `(tactic| (
    rcases $o:ident with _ | v
    · have hr : Option.Rel $rel none none := .none
      simp only [valueOf, cert_bind_ok]
      ($next)
    · simp only [valueOf]
      matches ($spec v) with a b hs hr
      replace hr : Option.Rel $rel (some a) (some b) := .some hr
      ($next)))

/-- **`Decoded::of` decodes the values a list holds as the specification's `Extensions.decode`
decodes the list.** -/
theorem decoded_of_spec (t : cert.TbsCertificate) (h : ExtsOk t.extensions)
    (v : extensions.Values) (hc : Collected (extsOf t.extensions) v) :
    extensions.Decoded.of v ⦃ x => Match ExtRel x (Extensions.decode (tbsOf t)) ⦄ := by
  have hu : v.unknown_critical = (tbsOf t).extensions.any fun e =>
      decide (e.critical ∧ !recognizedExtensions.contains e.id) := by
    rw [Bool.eq_iff_iff, hc.unknown, List.any_eq_true]
    constructor
    · rintro ⟨b, hb, h3, h4⟩
      exact ⟨b, hb, by simp [h3, h4]⟩
    · rintro ⟨b, hb, h3⟩
      simp at h3
      exact ⟨b, hb, h3.1, h3.2⟩
  have hs : Extensions.decode (tbsOf t) = (do
      let b ← (extsOf t.extensions).find? (fun x => decide (x.id = idCeBasicConstraints)) |>.mapM
        fun e => BasicConstraints.decode e.value
      let u ← (extsOf t.extensions).find? (fun x => decide (x.id = idCeKeyUsage)) |>.mapM
        fun e => KeyUsage.decode e.value
      let p ← (extsOf t.extensions).find? (fun x => decide (x.id = idCeExtKeyUsage)) |>.mapM
        fun e => ExtKeyUsage.decode e.value
      let a ← (extsOf t.extensions).find? (fun x => decide (x.id = idCeSubjectAltName)) |>.mapM
        fun e => GeneralNames.decode e.value
      let n ← (extsOf t.extensions).find? (fun x => decide (x.id = idCeNameConstraints)) |>.mapM
        fun e => NameConstraints.decode e.value
      .ok ⟨b, u, p, a, n, (tbsOf t).extensions.any fun e =>
        decide (e.critical ∧ !recognizedExtensions.contains e.id)⟩) := rfl
  rw [hs, mapM_value _ BasicConstraints.decode (hc.basic.find h.once),
    mapM_value _ KeyUsage.decode (hc.usage.find h.once),
    mapM_value _ ExtKeyUsage.decode (hc.purpose.find h.once),
    mapM_value _ GeneralNames.decode (hc.altName.find h.once),
    mapM_value _ NameConstraints.decode (hc.constraints.find h.once), ← hu]
  clear hc hu
  unfold extensions.Decoded.of
  obtain ⟨b, u, p, a, n, k⟩ := v
  accepted
  decodes b basic_constraints_spec BcRel then
    decodes u key_usage_spec (fun a b => b = bitsOf a ∧ BitsOk a) then
      decodes p ext_key_usage_spec (ListRel oid) then
        decodes a subject_alt_name_spec (fun a b => ListRel generalName a b ∧ b.all addressLength) then
          decodes n name_constraints_spec NcRel then
            simp only [WP.spec_ok, match_ok_ok]
            exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩

theorem extensions_decode_spec (t : cert.TbsCertificate) (h : ExtsOk t.extensions) :
    extensions.Decoded.decode t ⦃ x => Match ExtRel x (Extensions.decode (tbsOf t)) ⦄ := by
  unfold extensions.Decoded.decode
  refine WP.spec_bind (values_of_spec t.extensions h) ?_
  rintro _ ⟨v, rfl, hc⟩
  accepted
  exact decoded_of_spec t h v hc

end X509Verify
