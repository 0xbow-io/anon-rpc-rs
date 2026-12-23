import X509Verify.Proofs.PathValidate
import X509Verify.Proofs.CaIdName

/-!
# Trust anchors and the TLS server profile's checks (RFC 8446 §4.4.2.2, RFC 9525 §6)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## Decoding -/

/-- **`Parsed::decode` is the specification's**: a certificate and its extensions. -/
theorem parsed_decode_spec (input : Slice Std.U8) :
    path.Parsed.decode input ⦃ x =>
      Match PRel x (Certificate.decode (bytes input.val) >>= Parsed.decode) ⦄ := by
  unfold path.Parsed.decode Parsed.decode
  matches (certificate_decode_values_spec input) with c c' hs hr
  obtain ⟨c, v⟩ := c
  obtain ⟨rfl, hc, hv⟩ := hr
  simp only
  rw [show (certOf c).tbs = tbsOf c.tbs from rfl]
  matches (decoded_of_spec c.tbs hc.tbs.extensions v hv) with e e' hs2 hr2
  simp only [WP.spec_ok, match_ok_ok]
  exact ⟨hc, rfl, hr2⟩

/-- **`TrustAnchor::from_certificate` is `TrustAnchor.ofCertificate`**. -/
theorem from_certificate_spec (c : cert.Certificate) (h : CertOk c) :
    path.TrustAnchor.from_certificate c ⦃ x =>
      Match AnchorRel x (TrustAnchor.ofCertificate (certOf c)) ⦄ := by
  unfold path.TrustAnchor.from_certificate TrustAnchor.ofCertificate
  rw [show (certOf c).tbs = tbsOf c.tbs from rfl]
  matches (extensions_decode_spec c.tbs h.tbs.extensions) with e e' hs2 hr2
  simp only [WP.spec_ok, match_ok_ok]
  exact ⟨h.tbs.subject, rfl, hr2.constraints, .none, h.tbs.spki, rfl, rfl⟩

/-- **`TrustAnchor::from_mtc_ca` is `TrustAnchor.ofMtcCa`**: the certificate's own subject is the
distinguished name of the CA ID it carries. -/
theorem from_mtc_ca_spec (ca : mtc.MtcCa) (h : CaOk ca) :
    path.TrustAnchor.from_mtc_ca ca ⦃ a =>
      ∃ b, TrustAnchor.ofMtcCa (caOf ca) = .ok b ∧ AnchorRel a b ⦄ := by
  unfold path.TrustAnchor.from_mtc_ca mtc.MtcCa.impl.name TrustAnchor.ofMtcCa
  rw [show (caOf ca).caId = bytes ca.ca_id.val from rfl, ca_id_name h.whole h.id, h.whole]
  simp only [bind_ok, WP.spec_ok, cert_bind_ok, cert_pure_eq]
  exact ⟨_, rfl, h.«name», rfl, .none, .none, h, rfl⟩

/-- **`NameConstraints::decode` is `NameConstraints.decode`**. -/
theorem name_constraints_decode_spec (v : Slice Std.U8) :
    extensions.NameConstraints.decode v ⦃ x =>
      Match NcRel x (NameConstraints.decode (bytes v.val)) ⦄ := by
  unfold extensions.NameConstraints.decode
  exact name_constraints_spec v

/-- **`TrustAnchor::with_applied_constraints` sets the anchor's applied constraints** and leaves
the rest, its own constraints among them. -/
theorem with_applied_constraints_spec {a : path.TrustAnchor} {b : TrustAnchor} (h : AnchorRel a b)
    {nc : extensions.NameConstraints} {nc' : NameConstraints} (hn : NcRel nc nc') :
    path.TrustAnchor.with_applied_constraints a nc ⦃ x =>
      AnchorRel x { b with applied := some nc' } ⦄ := by
  unfold path.TrustAnchor.with_applied_constraints
  simp only [WP.spec_ok]
  refine ⟨h.nameOk, h.subject, h.constraints, .some hn, ?_⟩
  have hk := h.key
  revert hk
  rcases a with ⟨s, k, n, ap⟩
  cases k <;> exact id

/-! ## The end entity -/

def refOf : path.ReferenceId → ReferenceId
  | .Dns s => .dns (bytes s.val)
  | .Ip s => .ip (bytes s.val)

theorem any_gn {ts : List X509.Spec.Der.Tlv} {l : List GeneralName}
    (h : List.Forall₂ (fun t b => gnIn t = .ok b) ts l) (f : GeneralName → Bool) :
    ts.any (fun t => match gnIn t with | .ok b => f b | .error _ => false) = l.any f := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.any_cons, List.any_cons, ih, h]

/-- What a presented identifier matches, for a DNS name without its trailing dot or an address. -/
def presents : path.ReferenceId → GeneralName → Bool
  | .Dns r, .dnsName p => dnsMatches p (bytes r.val)
  | .Ip r, .ipAddress p => p == bytes r.val
  | _, _ => false

theorem presents_spec (r : path.ReferenceId) (e : reader.Element) {b : GeneralName}
    (h : gnIn (elt e) = .ok b) :
    path.Presents.Insts.X509_verifyScanElementTest.holds r e ⦃ x => x = .Ok (presents r b) ⦄ := by
  unfold path.Presents.Insts.X509_verifyScanElementTest.holds
  refine WP.spec_bind (checked_general_name_spec e h) ?_
  rintro _ ⟨a, rfl, rfl, -⟩
  accepted
  cases a <;> cases r <;> simp only [gnOf, presents, WP.spec_ok]
  · rename_i p r
    refine WP.spec_bind (dns_matches_spec p r) ?_
    rintro _ rfl
    simp only [WP.spec_ok]
  · rename_i p r
    unfold der.same_octets
    rw [slice_eq_spec, bind_ok]
    simp only [WP.spec_ok]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]

theorem any_presented {san : Option (Slice Std.U8)} {san' : Option (List GeneralName)}
    (hs : Option.Rel (fun a b => ListRel generalName a b ∧ b.all addressLength) san san')
    (r : path.ReferenceId) :
    (match san with
      | none => ok (core.result.Result.Ok false)
      | some san1 => scan.any_element path.Presents.Insts.X509_verifyScanElementTest san1 r) ⦃ x =>
      x = .Ok ((san'.getD []).any (presents r)) ⦄ := by
  cases hs with
  | none => simp
  | some h =>
    obtain ⟨ts, h1, h2⟩ := san_parts h.1
    simp only [Option.getD_some]
    rw [← any_gn h2]
    refine any_element_spec _ _ _ h1 _ ?_
    intro e he _
    obtain ⟨b, -, hb⟩ := (forall₂_mem h2).1 _ he
    rw [hb]
    exact presents_spec r e hb

theorem matches_reference_spec {san : Option (Slice Std.U8)} {san' : Option (List GeneralName)}
    (hs : Option.Rel (fun a b => ListRel generalName a b ∧ b.all addressLength) san san')
    (r : path.ReferenceId) :
    path.matches_reference san r ⦃ x =>
      Match (fun a b => a = b) x (matchesReference (san'.getD []) (refOf r)) ⦄ := by
  unfold path.matches_reference matchesReference
  cases r with
  | Dns n =>
    simp only [refOf]
    refine WP.spec_bind (reference_spec n) ?_
    intro o ho
    rw [← ho]
    cases o with
    | none => simp [errE, cert_throw_eq]
    | some t =>
      refine WP.spec_mono (any_presented hs (.Dns t)) ?_
      rintro x rfl
      simp only [Option.map_some, cert_pure_eq, match_ok_ok]
      congr 1
      funext b; cases b <;> rfl
  | Ip octets =>
    simp only [refOf]
    have hl : (bytes octets.val).length = octets.length := bytes_length _
    have tail : (match san with
      | none => ok (core.result.Result.Ok false)
      | some san1 => scan.any_element path.Presents.Insts.X509_verifyScanElementTest san1
          (.Ip octets)) ⦃ x => Match (fun a b => a = b) x (.ok ((san'.getD []).any fun
            | .ipAddress p => p == bytes octets.val | _ => false)) ⦄ := by
      refine WP.spec_mono (any_presented hs (.Ip octets)) ?_
      rintro x rfl
      simp only [match_ok_ok]
      congr 1
      funext b; cases b <;> rfl
    rw [hl]
    have hv : ∀ k : Std.Usize, (Slice.len octets != k) = decide (octets.length ≠ k.val) := by
      intro k
      rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, UScalar.eq_equiv]
      simp
    simp only [hv, show (4#usize : Std.Usize).val = 4 from rfl,
      show (16#usize : Std.Usize).val = 16 from rfl]
    by_cases h4 : octets.length = 4
    · simp only [h4, ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false, false_and]
      exact tail
    by_cases h16 : octets.length = 16
    · simp only [h16, ne_eq, not_true, decide_false, Bool.false_eq_true, ite_false, and_false,
        show ¬(16 : Nat) = 4 by omega, not_false_eq_true, decide_true, ite_true]
      exact tail
    · simp [h4, h16, errE, cert_throw_eq]

theorem oids_parts {c : Slice Std.U8} {l : List (List Nat)} (h : ListRel oid c l) :
    ∃ ts, Elems (bytes c.val) ts ∧ List.Forall₂ (fun t b => decodeOid t.contents = .ok b) ts l := by
  have hp : OneElement tagOid (fun t => liftDer (decodeOid t.contents)) oid := by
    intro s; unfold oid; rw [parser_bind]; rfl
  obtain ⟨ts, h1, h2⟩ := Taken.parts hp (sequenceOf_ok h).1
  exact ⟨ts, h1, h2.imp fun _ _ h => liftDer_inv h.2⟩

theorem check_issuer_eku_spec (p : path.Parsed) {p' : Parsed} (h : PRel p p') :
    path.check_issuer_eku p ⦃ x => Match (fun _ _ => True) x (checkIssuerEku p') ⦄ := by
  unfold path.check_issuer_eku checkIssuerEku
  have hk := h.ext.purpose
  generalize p.ext.ext_key_usage = o at hk
  generalize p'.ext.extKeyUsage = o' at hk
  cases hk with
  | none => simp [cert_pure_eq]
  | some hl =>
    rename_i eku l
    obtain ⟨ts, h1, h2⟩ := oids_parts hl
    unfold extensions.allows_server_auth
    refine WP.spec_bind (holds_contents_spec _ _ h1) ?_
    rintro _ rfl
    have : (ts.any fun t => decide (t.contents = bytes extensions.ID_KP_SERVER_AUTH.val)) =
        l.contains idKpServerAuth := by
      clear h1 hl
      induction h2 with
      | nil => rfl
      | cons h _ ih =>
        rw [List.any_cons, List.contains_cons, ih]
        congr 1
        rw [decide_eq_decide.mpr (decodeOid_eq_iff h oid_server_auth)]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]; exact eq_comm
    rw [this]
    cases hc : l.contains idKpServerAuth <;> simp only [hc] <;>
      simp [errE, cert_pure_eq, cert_throw_eq]

/-- The checks after the CA flag. -/
def endEntityRest (p : Parsed) (ref : ReferenceId) : Except X509.Spec.Error Unit :=
  if (p.ext.keyUsage.map fun ku => !ku.bit keyUsageDigitalSignature).getD false then
    .error .digitalSignatureMissing
  else checkIssuerEku p >>= fun _ => matchesReference (p.ext.subjectAltName.getD []) ref >>= fun b =>
    if b then .ok () else .error .hostnameMismatch

theorem checkEndEntity_eq (p : Parsed) (ref : ReferenceId) : checkEndEntity p ref =
    if p.cert.tbs.version ≠ 2 then .error .versionNotV3
    else if (p.ext.basicConstraints.map (·.ca)).getD false then .error .caUsedAsEndEntity
    else endEntityRest p ref := by
  unfold checkEndEntity endEntityRest checkIssuerEku
  by_cases h1 : p.cert.tbs.version ≠ 2
  · simp only [ite_eq_left h1]; rfl
  simp only [ite_eq_right h1]
  cases (p.ext.basicConstraints.map (·.ca)).getD false with
  | true => rfl
  | false =>
    cases hu : p.ext.keyUsage with
    | none =>
      cases hp : p.ext.extKeyUsage with
      | none => 
        cases matchesReference (p.ext.subjectAltName.getD []) ref with
        | error e => rfl
        | ok b => cases b <;> rfl
      | some eku =>
        cases hc : eku.contains idKpServerAuth with
        | false => simp only [hc]; rfl
        | true =>
          cases matchesReference (p.ext.subjectAltName.getD []) ref with
          | error e => simp only [hc]; rfl
          | ok b => cases b <;> simp only [hc] <;> rfl
    | some ku =>
      cases hk : ku.bit keyUsageDigitalSignature with
      | false => simp only [Option.map_some, Option.getD_some, hk]; rfl
      | true =>
      cases hp : p.ext.extKeyUsage with
      | none =>
        cases matchesReference (p.ext.subjectAltName.getD []) ref with
        | error e => simp only [Option.map_some, Option.getD_some, hk]; rfl
        | ok b => cases b <;> simp only [Option.map_some, Option.getD_some, hk] <;> rfl
      | some eku =>
        cases hc : eku.contains idKpServerAuth with
        | false => simp only [Option.map_some, Option.getD_some, hk, hc]; rfl
        | true =>
          cases matchesReference (p.ext.subjectAltName.getD []) ref with
          | error e => simp only [Option.map_some, Option.getD_some, hk, hc]; rfl
          | ok b => cases b <;> simp only [Option.map_some, Option.getD_some, hk, hc] <;> rfl

theorem check_end_entity_spec (p : path.Parsed) {p' : Parsed} (h : PRel p p')
    (r : path.ReferenceId) :
    path.check_end_entity p r ⦃ x =>
      Match (fun _ _ => True) x (checkEndEntity p' (refOf r)) ⦄ := by
  rw [checkEndEntity_eq]
  unfold path.check_end_entity
  have hver : p'.cert.tbs.version = p.cert.tbs.version.val := by rw [h.cert]; rfl
  rw [hver]
  by_cases hv : p.cert.tbs.version.val = 2
  swap
  · rw [ite_eq_left (by rw [bne_iff_ne]; intro e; exact hv (by rw [e]; rfl)), ite_eq_left hv]
    simp [errE]
  rw [ite_eq_right (by rw [bne_iff_ne, not_not]; exact UScalar.eq_of_val_eq hv),
    ite_eq_right (not_not.mpr hv)]
  have tail : (do
      let b ← path.usage_lacks p.ext.key_usage extensions.KEY_USAGE_DIGITAL_SIGNATURE
      if b then ok (core.result.Result.Err error.Error.DigitalSignatureMissing)
      else do
        let r1 ← path.check_issuer_eku p
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => do
          let r2 ← path.matches_reference p.ext.subject_alt_name r
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            if val then ok (core.result.Result.Ok ())
            else ok (core.result.Result.Err error.Error.HostnameMismatch)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame error.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.Error) residual) ⦃ x =>
      Match (fun _ _ => True) x (endEntityRest p' (refOf r)) ⦄ := by
    unfold endEntityRest
    refine WP.spec_bind (usage_lacks_spec _ h.ext.usage _) ?_
    rintro b rfl
    rw [show (extensions.KEY_USAGE_DIGITAL_SIGNATURE).val = keyUsageDigitalSignature by
      simp [extensions.KEY_USAGE_DIGITAL_SIGNATURE, keyUsageDigitalSignature]]
    cases (p'.ext.keyUsage.map fun ku => !ku.bit keyUsageDigitalSignature).getD false with
    | true => simp [errE]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      matches (check_issuer_eku_spec p h) with u u' hs hr
      clear hr
      matches (matches_reference_spec h.ext.altName r) with b b' hs2 hr2
      subst hr2
      cases b <;> simp [errE]
  have hb := h.ext.basic
  generalize p.ext.basic_constraints = o at hb
  generalize p'.ext.basicConstraints = o' at hb
  cases hb with
  | none => exact tail
  | some hbc =>
    simp only [Option.map_some, Option.getD_some, ← hbc.ca]
    split
    · simp [errE]
    · exact tail

end X509Verify
