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

/-- The octets of a constant identifier and the arcs they decode to. -/
macro "oid_const " c:ident o:term : tactic => `(tactic| (
  have h : bytes ($c).val = $o := by
    simp only [$c:ident, Array.to_slice, Array.make, bytes, List.map_cons, List.map_nil, byte]
    rfl
  rw [h]; rfl))

theorem oid_basic : decodeOid (bytes extensions.ID_CE_BASIC_CONSTRAINTS.val) =
    .ok idCeBasicConstraints := by oid_const extensions.ID_CE_BASIC_CONSTRAINTS [0x55, 0x1d, 0x13]
theorem oid_usage : decodeOid (bytes extensions.ID_CE_KEY_USAGE.val) = .ok idCeKeyUsage := by
  oid_const extensions.ID_CE_KEY_USAGE [0x55, 0x1d, 0x0f]
theorem oid_purpose : decodeOid (bytes extensions.ID_CE_EXT_KEY_USAGE.val) = .ok idCeExtKeyUsage := by
  oid_const extensions.ID_CE_EXT_KEY_USAGE [0x55, 0x1d, 0x25]
theorem oid_alt_name : decodeOid (bytes extensions.ID_CE_SUBJECT_ALT_NAME.val) =
    .ok idCeSubjectAltName := by oid_const extensions.ID_CE_SUBJECT_ALT_NAME [0x55, 0x1d, 0x11]
theorem oid_constraints : decodeOid (bytes extensions.ID_CE_NAME_CONSTRAINTS.val) =
    .ok idCeNameConstraints := by oid_const extensions.ID_CE_NAME_CONSTRAINTS [0x55, 0x1d, 0x1e]
theorem oid_server_auth : decodeOid (bytes extensions.ID_KP_SERVER_AUTH.val) =
    .ok idKpServerAuth := by oid_const extensions.ID_KP_SERVER_AUTH
    [0x2b, 0x06, 0x01, 0x05, 0x05, 0x07, 0x03, 0x01]

/-- `o` is the value of the extension `i` among the elements `pre` of a list that decoded. -/
structure Held (exts : List Extension) (pre : List X509.Spec.Der.Tlv) (i : List Nat)
    (o : Option (Slice Std.U8)) : Prop where
  found : ∀ v, o = some v → ∃ b ∈ exts, b.id = i ∧ b.value = bytes v.val
  none : o = none → ∀ t ∈ pre, ∀ b, extIn t = .ok b → b.id ≠ i

theorem Held.find {exts : List Extension} (h : (exts.map (·.id)).Nodup)
    {ts : List X509.Spec.Der.Tlv}
    (h2 : List.Forall₂ (fun t b => t.tag = tagSequence ∧ extIn t = .ok b) ts exts) {i : List Nat}
    {o : Option (Slice Std.U8)} (ho : Held exts ts i o) :
    (exts.find? (fun x => decide (x.id = i))).map (·.value) = o.map (fun v => bytes v.val) := by
  cases o with
  | none =>
    rw [Option.map_none, Option.map_eq_none_iff, List.find?_eq_none]
    intro b hb
    obtain ⟨t, ht, _, hx⟩ := (forall₂_mem h2).2 b hb
    simpa using ho.none rfl t ht b hx
  | some v =>
    obtain ⟨b, hb, rfl, hv⟩ := ho.found v rfl
    rw [find_nodup h hb, Option.map_some, Option.map_some, hv]

/-- The element `t` that decoded to `b` names the extension `i`. -/
theorem Held.keep {exts : List Extension} {pre : List X509.Spec.Der.Tlv} {i : List Nat}
    (t : X509.Spec.Der.Tlv) {b : Extension} (hb : b ∈ exts)
    (hi : b.id = i) (v : Slice Std.U8) (hv : b.value = bytes v.val) :
    Held exts (pre ++ [t]) i (some v) :=
  ⟨fun w hw => by cases hw; exact ⟨b, hb, hi, hv⟩, fun h => by cases h⟩

theorem Held.skip {exts : List Extension} {pre : List X509.Spec.Der.Tlv} {i : List Nat}
    {o : Option (Slice Std.U8)} (h : Held exts pre i o) {t : X509.Spec.Der.Tlv} {b : Extension}
    (ht : extIn t = .ok b) (hi : b.id ≠ i) : Held exts (pre ++ [t]) i o :=
  ⟨h.found, fun hn t' ht' b' hb' => by
    rcases List.mem_append.mp ht' with ht' | ht'
    · exact h.none hn t' ht' b' hb'
    · simp only [List.mem_singleton] at ht'
      subst ht'
      rw [ht] at hb'; cases hb'; exact hi⟩

structure Collected (exts : List Extension) (pre : List X509.Spec.Der.Tlv) (v : extensions.Values) :
    Prop where
  basic : Held exts pre idCeBasicConstraints v.basic_constraints
  usage : Held exts pre idCeKeyUsage v.key_usage
  purpose : Held exts pre idCeExtKeyUsage v.ext_key_usage
  altName : Held exts pre idCeSubjectAltName v.subject_alt_name
  constraints : Held exts pre idCeNameConstraints v.name_constraints
  unknown : v.unknown_critical = true ↔ ∃ t ∈ pre, ∃ b, extIn t = .ok b ∧ b.critical = true ∧
    b.id ∉ recognizedExtensions

/-- Comparing contents octets with a constant identifier compares the arcs. -/
theorem eq_const {a c : Slice Std.U8} {i j : List Nat} (ha : decodeOid (bytes a.val) = .ok i)
    (hc : decodeOid (bytes c.val) = .ok j) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a c = ok (decide (i = j)) := by
  rw [slice_eq_spec, decide_eq_decide.mpr (decodeOid_eq_iff ha hc)]

theorem add_spec {exts : List Extension} {pre : List X509.Spec.Der.Tlv} {v : extensions.Values}
    (h : Collected exts pre v) {t : X509.Spec.Der.Tlv} {e : cert.Extension} (he : ExtOk e)
    (ht : extIn t = .ok (extOf e)) (hm : extOf e ∈ exts) :
    extensions.Values.add v e ⦃ x => Collected exts (pre ++ [t]) x ⦄ := by
  have hid : (extOf e).id = arcs e.id := rfl
  have known : arcs e.id ∈ recognizedExtensions → (v.unknown_critical = true ↔
      ∃ t' ∈ pre ++ [t], ∃ b, extIn t' = .ok b ∧ b.critical = true ∧ b.id ∉ recognizedExtensions) := by
    intro hr
    rw [h.unknown]
    constructor
    · rintro ⟨t', ht', r⟩; exact ⟨t', by simp [ht'], r⟩
    · rintro ⟨t', ht', b, hb, hc, hn⟩
      rcases List.mem_append.mp ht' with ht' | ht'
      · exact ⟨t', ht', b, hb, hc, hn⟩
      · simp only [List.mem_singleton] at ht'
        subst ht'
        rw [ht] at hb; cases hb
        exact absurd hr hn
  unfold extensions.Values.add
  simp only [eq_const he oid_basic, eq_const he oid_usage, eq_const he oid_purpose,
    eq_const he oid_alt_name, eq_const he oid_constraints, bind_ok, decide_eq_true_eq]
  by_cases h1 : arcs e.id = idCeBasicConstraints
  · rw [ite_eq_left h1]
    simp only [WP.spec_ok]
    exact ⟨.keep t hm h1 _ rfl, h.usage.skip ht (by rw [hid, h1]; decide),
      h.purpose.skip ht (by rw [hid, h1]; decide), h.altName.skip ht (by rw [hid, h1]; decide),
      h.constraints.skip ht (by rw [hid, h1]; decide), known (by rw [h1]; decide)⟩
  by_cases h2 : arcs e.id = idCeKeyUsage
  · rw [ite_eq_right h1, ite_eq_left h2]
    simp only [WP.spec_ok]
    exact ⟨h.basic.skip ht h1, .keep t hm h2 _ rfl,
      h.purpose.skip ht (by rw [hid, h2]; decide), h.altName.skip ht (by rw [hid, h2]; decide),
      h.constraints.skip ht (by rw [hid, h2]; decide), known (by rw [h2]; decide)⟩
  by_cases h3 : arcs e.id = idCeExtKeyUsage
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
    simp only [WP.spec_ok]
    exact ⟨h.basic.skip ht h1, h.usage.skip ht h2, .keep t hm h3 _ rfl,
      h.altName.skip ht (by rw [hid, h3]; decide),
      h.constraints.skip ht (by rw [hid, h3]; decide), known (by rw [h3]; decide)⟩
  by_cases h4 : arcs e.id = idCeSubjectAltName
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    simp only [WP.spec_ok]
    exact ⟨h.basic.skip ht h1, h.usage.skip ht h2, h.purpose.skip ht h3, .keep t hm h4 _ rfl,
      h.constraints.skip ht (by rw [hid, h4]; decide), known (by rw [h4]; decide)⟩
  by_cases h5 : arcs e.id = idCeNameConstraints
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5]
    simp only [WP.spec_ok]
    exact ⟨h.basic.skip ht h1, h.usage.skip ht h2, h.purpose.skip ht h3, h.altName.skip ht h4,
      .keep t hm h5 _ rfl, known (by rw [h5]; decide)⟩
  simp only [h1, h2, h3, h4, h5, ite_false]
  have hno : (extOf e).id ∉ recognizedExtensions := by
    simp [recognizedExtensions, hid, h1, h2, h3, h4, h5]
  cases hc : e.critical with
  | true =>
    simp only [ite_true, WP.spec_ok]
    exact ⟨h.basic.skip ht h1, h.usage.skip ht h2, h.purpose.skip ht h3, h.altName.skip ht h4,
      h.constraints.skip ht h5, ⟨fun _ => ⟨t, by simp, _, ht, hc, hno⟩, fun _ => rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    refine ⟨h.basic.skip ht h1, h.usage.skip ht h2, h.purpose.skip ht h3, h.altName.skip ht h4,
      h.constraints.skip ht h5, ?_⟩
    rw [h.unknown]
    constructor
    · rintro ⟨t', ht', r⟩; exact ⟨t', by simp [ht'], r⟩
    · rintro ⟨t', ht', b, hb, hc', hn⟩
      rcases List.mem_append.mp ht' with ht' | ht'
      · exact ⟨t', ht', b, hb, hc', hn⟩
      · simp only [List.mem_singleton] at ht'
        subst ht'
        rw [ht] at hb; cases hb
        rw [show (extOf e).critical = e.critical from rfl, hc] at hc'; cases hc'

theorem values_of_spec (e : cert.Extensions) (h : ExtsOk e) : ∃ ts,
    List.Forall₂ (fun t b => t.tag = tagSequence ∧ extIn t = .ok b) ts (extsOf e) ∧
    extensions.Values.of e ⦃ x => ∃ v, x = .Ok v ∧ Collected (extsOf e) ts v ⦄ := by
  obtain ⟨ts, h1, h2⟩ := ext_elems h
  obtain ⟨hf, hg⟩ := forall₂_mem h2
  refine ⟨ts, h2, ?_⟩
  unfold extensions.Values.of
  refine WP.spec_bind (each_element_spec extensions.Collect.Insts.X509_verifyScanElementStepAValues
    e () _ h1 (Collected (extsOf e)) (fun _ _ => False) ?_ ?_) ?_
  · exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
      ⟨by simp, by simp⟩, by simp⟩
  · intro pre x post s hts hw hi
    change extensions.Collect.Insts.X509_verifyScanElementStepAValues.element () x s ⦃ _ ⦄
    unfold extensions.Collect.Insts.X509_verifyScanElementStepAValues.element
    obtain ⟨b, hb, _, hx⟩ := hf (elt x) (by simp [hts])
    refine WP.spec_bind (checked_extension_spec x.contents rfl hx) ?_
    rintro _ ⟨a, rfl, rfl, hok⟩
    accepted
    refine WP.spec_bind (add_spec hi hok hx hb) ?_
    intro v hv
    simpa only [WP.spec_ok] using hv
  · rintro ⟨x, s⟩ hx
    cases x with
    | Err er => exact hx.elim
    | Ok u => accepted; simp only [WP.spec_ok]; exact ⟨s, rfl, hx⟩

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

theorem extensions_decode_spec (t : cert.TbsCertificate) (h : ExtsOk t.extensions) :
    extensions.Decoded.decode t ⦃ x => Match ExtRel x (Extensions.decode (tbsOf t)) ⦄ := by
  obtain ⟨ts, h2, hv⟩ := values_of_spec t.extensions h
  unfold extensions.Decoded.decode
  refine WP.spec_bind hv ?_
  rintro _ ⟨v, rfl, hc⟩
  have hu : v.unknown_critical = (tbsOf t).extensions.any fun e =>
      decide (e.critical ∧ !recognizedExtensions.contains e.id) := by
    rw [Bool.eq_iff_iff, hc.unknown, List.any_eq_true]
    obtain ⟨hf, hg⟩ := forall₂_mem h2
    constructor
    · rintro ⟨t', ht', b, hb, h3, h4⟩
      obtain ⟨b', hb', _, hx⟩ := hf t' ht'
      rw [hx] at hb
      cases hb
      exact ⟨_, hb', by simp [h3, h4]⟩
    · rintro ⟨b, hb, h3⟩
      obtain ⟨t', ht', _, hx⟩ := hg b hb
      simp at h3
      exact ⟨t', ht', b, hx, h3.1, h3.2⟩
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
  rw [hs, mapM_value _ BasicConstraints.decode (hc.basic.find h.once h2),
    mapM_value _ KeyUsage.decode (hc.usage.find h.once h2),
    mapM_value _ ExtKeyUsage.decode (hc.purpose.find h.once h2),
    mapM_value _ GeneralNames.decode (hc.altName.find h.once h2),
    mapM_value _ NameConstraints.decode (hc.constraints.find h.once h2), ← hu]
  clear hc hu hv
  obtain ⟨b, u, p, a, n, k⟩ := v
  accepted
  decodes b basic_constraints_spec BcRel then
    decodes u key_usage_spec (fun a b => b = bitsOf a ∧ BitsOk a) then
      decodes p ext_key_usage_spec (ListRel oid) then
        decodes a subject_alt_name_spec (fun a b => ListRel generalName a b ∧ b.all addressLength) then
          decodes n name_constraints_spec NcRel then
            simp only [WP.spec_ok, match_ok_ok]
            exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption, rfl⟩

end X509Verify
