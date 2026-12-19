import X509Verify.Proofs.MtcProof
import X509Verify.Proofs.Names

/-!
# The trust anchor ID in a name (draft-ietf-tls-trust-anchor-ids-08 §4)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der X509.Spec.Mtc

namespace X509Verify

theorem relative_tag {t : X509.Spec.Der.Tag} {c : Bytes} {v : Value} (hu : t.cls = .universal)
    (h : decodeUniversal t c = .ok v) :
    (t.number = 13 → ∃ arcs, v = .relativeOid arcs) ∧
    (t.number ≠ 13 → ∀ arcs, v ≠ .relativeOid arcs) := by
  unfold decodeUniversal at h
  split at h
  case h_11 =>
    rename_i hn
    refine ⟨fun e => absurd e (by simp_all), fun _ arcs => ?_⟩
    cases hs : decodeString t.number c with
    | none => rw [hs] at h; cases h; intro e; cases e
    | some r =>
      rw [hs] at h
      obtain ⟨cps, -, h2⟩ := der_map_inv h
      rw [h2]; intro e; cases e
  all_goals
    rename_i hn
    rw [hn]
    first
    | (refine ⟨fun e => absurd e (by decide), fun _ arcs e => ?_⟩
       subst e
       first
       | (cases h; done)
       | (obtain ⟨a, _, h⟩ := der_map_inv h; cases h))
    | (obtain ⟨a, _, h⟩ := der_map_inv h
       exact ⟨fun _ => ⟨a, h⟩, fun e => absurd rfl e⟩)

/-- A value that decoded is a RELATIVE-OID exactly when its tag is. -/
theorem decode_relative {e : Bytes} {t : X509.Spec.Der.Tlv} {v : Value}
    (hw : readTlv e = .ok (t, [])) (hd : Der.decode e = .ok v) :
    (t.tag = tagRelativeOid → ∃ arcs, v = .relativeOid arcs) ∧
    (t.tag ≠ tagRelativeOid → ∀ arcs, v ≠ .relativeOid arcs) := by
  have ht : t.tag = tagRelativeOid ↔
      (t.tag.cls = .universal ∧ t.tag.constructed = false ∧ t.tag.number = 13) := by
    obtain ⟨⟨c, k, n⟩, _, _⟩ := t
    simp [tagRelativeOid, univ]
  rw [ne_eq, ht]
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
      rcases hdec with (h | h) | h <;> rw [h] at hs <;> simp at hs
    · intro _ arcs h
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
      exact ⟨fun h => absurd h.1 hu, fun _ arcs h => by cases h⟩
    rw [primSpec, ite_eq_left hu] at h3
    obtain ⟨h5, h6⟩ := relative_tag hu h3
    exact ⟨fun h => h5 h.2.2, fun h => h6 fun e => h ⟨hu, hc, e⟩⟩

/-- The two elements of an attribute. -/
theorem attr_fields {t : X509.Spec.Der.Tlv} {a : Attribute × Bytes} (h : attrIn t = .ok a) :
    ∃ o v, Elems t.contents [o, v] ∧ decodeOid o.contents = .ok a.1.type ∧
      readTlv a.1.valueEncoding = .ok (v, []) ∧ Der.decode a.1.valueEncoding = .ok a.1.value := by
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
  have h15 := liftDer_inv h9
  have h16 := liftDer_inv h13
  refine ⟨o, v, ?_, h8, readTlv_self h15, h16⟩
  refine .cons (readTlv_ne_nil h6) (m := m) ?_ (.cons (readTlv_ne_nil h15) (m := []) ?_ (.nil _))
  · simp only [h6, liftDer_ok]
  · simp only [h15, liftDer_ok]

/-- `o` is the one element of `ts`. -/
def Only (ts : List X509.Spec.Der.Tlv) (o : Option reader.Element) : Prop :=
  match ts with
  | [t] => ∃ e, o = some e ∧ elt e = t ∧ Whole e
  | _ => o = none

theorem Only.none {ts : List X509.Spec.Der.Tlv} {o : Option reader.Element} (h : Only ts o)
    (hn : ∀ t, ts ≠ [t]) : o = none := by
  match ts, hn, h with
  | [], _, h => exact h
  | [t], hn, _ => exact absurd rfl (hn t)
  | _ :: _ :: _, _, h => exact h

theorem only_element_spec (list : Slice Std.U8) {ts : List X509.Spec.Der.Tlv}
    (h : Elems (bytes list.val) ts) : mtc.only_element list ⦃ o => Only ts o ⦄ := by
  unfold mtc.only_element
  rw [elements_of, bind_ok]
  refine WP.spec_bind (elements_read_spec (inBounds_new list) (by rw [left_new]; exact h)) ?_
  rintro ⟨o, r⟩ ho
  cases ts with
  | nil =>
    simp only at ho
    subst ho
    simp only [uncurry_apply_pair, branch_bind_none, residual_none, WP.spec_ok]
    rfl
  | cons t ts =>
    obtain ⟨e, he, h1, h2, h3, h4⟩ := ho
    simp only at he
    subst he
    simp only [uncurry_apply_pair, branch_bind_some]
    refine WP.spec_bind (elements_read_spec h3 h4) ?_
    rintro ⟨o, r2⟩ ho
    cases ts with
    | nil =>
      simp only at ho
      subst ho
      simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_none,
        Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨e, rfl, h1, h2⟩
    | cons u us =>
      obtain ⟨e2, he, -⟩ := ho
      simp only at he
      subst he
      simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some, ite_true,
        WP.spec_ok]
      rfl

theorem rdna_domain : decodeOid (bytes mtc.ID_RDNA_TRUST_ANCHOR_ID.val) = .ok idRdnaTrustAnchorId := by
  oid_const mtc.ID_RDNA_TRUST_ANCHOR_ID [43, 6, 1, 5, 5, 7, 25, 3]

/-- `ca_id_of_name` is the specification's `caIdOfName`. -/
theorem ca_id_of_name_spec (n : cert.Name) (hn : NameOk n) :
    mtc.ca_id_of_name n ⦃ o => o.map (fun s => bytes s.val) = caIdOfName (nameOf n) ⦄ := by
  obtain ⟨ts, hE, hF⟩ := rdn_elems hn
  unfold mtc.ca_id_of_name caIdOfName
  generalize (nameOf n).rdns = l at hF
  refine WP.spec_bind (only_element_spec _ hE) ?_
  intro o ho
  cases hF with
  | nil =>
    rw [ho.none (by simp)]
    simp only [branch_bind_none, residual_none, WP.spec_ok]; rfl
  | cons hr hrest =>
  cases hrest with
  | cons _ _ =>
    rw [ho.none (by simp)]
    simp only [branch_bind_none, residual_none, WP.spec_ok, Option.map_none]
  | nil =>
  rename_i t r
  obtain ⟨e, rfl, rfl, hw⟩ := ho
  simp only [branch_bind_some]
  obtain ⟨la, h1, rfl⟩ := rdn_attrs hr.2
  obtain ⟨us, hE2, hF2⟩ := attr_elems h1
  refine WP.spec_bind (only_element_spec _ hE2) ?_
  intro o ho
  cases hF2 with
  | nil =>
    rw [ho.none (by simp)]
    simp only [branch_bind_none, residual_none, WP.spec_ok]; rfl
  | cons hb hrest =>
  cases hrest with
  | cons _ _ =>
    rw [ho.none (by simp)]
    simp only [branch_bind_none, residual_none, WP.spec_ok, Option.map_none, List.map_cons]
  | nil =>
  rename_i u a
  obtain ⟨e1, rfl, rfl, hw1⟩ := ho
  simp only [branch_bind_some]
  obtain ⟨k, v, hE3, hk, hv, hd⟩ := attr_fields hb.2
  rw [elements_of, bind_ok]
  refine WP.spec_bind (elements_read_spec (inBounds_new _) (by rw [left_new]; exact hE3)) ?_
  rintro ⟨o, r⟩ ⟨ek, he, rfl, -, hb3, hE4⟩
  simp only at he
  subst he
  simp only [uncurry_apply_pair, branch_bind_some]
  refine WP.spec_bind (elements_read_spec hb3 hE4) ?_
  rintro ⟨o, r⟩ ⟨ev, he, rfl, hwv, -, -⟩
  simp only at he
  subst he
  simp only [uncurry_apply_pair, branch_bind_some]
  have hk' : decodeOid (bytes ek.contents.val) = .ok a.1.type := hk
  rw [slice_eq_spec, bind_ok]
  have hkk : bytes ek.contents.val = bytes mtc.ID_RDNA_TRUST_ANCHOR_ID.val ↔
      a.1.type = idRdnaTrustAnchorId := decodeOid_eq_iff hk' rdna_domain
  obtain ⟨d1, d2⟩ := decode_relative hv hd
  simp only [List.map_cons, List.map_nil]
  have htag : tag (utag 13#u32) = tagRelativeOid := rfl
  by_cases ht : (elt ev).tag = tagRelativeOid
  · obtain ⟨arcs, harcs⟩ := d1 ht
    rw [harcs]
    by_cases hid : a.1.type = idRdnaTrustAnchorId
    · rw [ite_eq_left (decide_eq_true (hkk.mpr hid))]
      tags
      rw [tag_eq, bind_ok, ite_eq_left (decide_eq_true (show tag ev.tag = _ from ht.trans htag.symm))]
      simp only [WP.spec_ok, hid, ite_true, hv, Option.map_some]
      rfl
    · rw [ite_eq_right (by simpa using fun h => hid (hkk.mp h))]
      simp only [WP.spec_ok, hid, ite_false, Option.map_none]
  · have hno := d2 ht
    by_cases hid : bytes ek.contents.val = bytes mtc.ID_RDNA_TRUST_ANCHOR_ID.val
    · rw [ite_eq_left (decide_eq_true hid)]
      tags
      rw [tag_eq, bind_ok, ite_eq_right (by simpa using fun h => ht (h.trans htag))]
      simp only [WP.spec_ok, Option.map_none]
    · rw [ite_eq_right (by simpa using hid)]
      simp only [WP.spec_ok, Option.map_none]

/-- `valid_trust_anchor_id` accepts the IDs whose arcs the specification reads. -/
theorem valid_trust_anchor_id_spec (id : Slice Std.U8) :
    mtc.valid_trust_anchor_id id ⦃ b => b = (trustAnchorArcs (bytes id.val)).isSome ⦄ := by
  unfold mtc.valid_trust_anchor_id trustAnchorArcs
  have hl : (Slice.len id).val = id.length := by simp
  have h32 : mtc.MAX_TRUST_ANCHOR_ID_OCTETS.val = 32 := by
    unfold mtc.MAX_TRUST_ANCHOR_ID_OCTETS; rfl
  rw [bytes_length]
  have hlen : id.val.length = id.length := rfl
  by_cases h : id.length ≤ 32
  · rw [ite_eq_left (show Slice.len id ≤ mtc.MAX_TRUST_ANCHOR_ID_OCTETS by
      rw [UScalar.le_equiv, hl, h32]; exact h),
      ite_eq_right (by simp only [maxTrustAnchorIdOctets]; omega)]
    refine WP.spec_bind (check_relative_oid_spec id) ?_
    intro r hr
    rcases agrees_cases hr with ⟨a, b, rfl, h1, -⟩ | ⟨e, rfl, h1⟩
    · rw [h1]; simp [core.result.Result.is_ok]
    · rw [h1]; simp [core.result.Result.is_ok]
  · rw [ite_eq_right (show ¬Slice.len id ≤ mtc.MAX_TRUST_ANCHOR_ID_OCTETS by
      rw [UScalar.le_equiv, hl, h32]; exact h),
      ite_eq_left (by simp only [maxTrustAnchorIdOctets]; omega)]
    simp only [WP.spec_ok, Option.isSome_none]

theorem trustAnchorArcs_inv {id : Bytes} {arcs : List Nat} (h : trustAnchorArcs id = some arcs) :
    id.length ≤ 32 ∧ id ≠ [] ∧ subs none id = .ok arcs := by
  unfold trustAnchorArcs at h
  split at h
  · cases h
  · rename_i hl
    cases hd : decodeRelativeOid id with
    | error e => rw [hd] at h; cases h
    | ok a =>
      rw [hd] at h; cases h
      simp only [maxTrustAnchorIdOctets] at hl
      exact ⟨by omega, decodeRelativeOid_inv hd⟩

end X509Verify
