import X509Verify.Proofs.PathConstraints
import X509Verify.Proofs.MtcVerify

/-!
# Path validation (RFC 5280 §6.1)

The specification carries §6.1.2's working state from one certificate to the next. The library
reads the working key, the working issuer name and the name constraints from the certificates
before one on the path, so its state is the path length and the count of comparisons.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-- What verifies the certificates a trust anchor issues. -/
def KeyOk : path.AnchorKey → TrustAnchor → Prop
  | .Spki s, b => SpkiOk s ∧ b.spki = spkiOf s ∧ b.mtc = none
  | .Mtc ca, b => CaOk ca ∧ b.mtc = some (caOf ca)

/-- A trust anchor is the specification's. -/
structure AnchorRel (a : path.TrustAnchor) (b : TrustAnchor) : Prop where
  nameOk : NameOk a.subject
  subject : b.subject = nameOf a.subject
  constraints : Option.Rel NcRel a.name_constraints b.nameConstraints
  applied : Option.Rel NcRel a.applied_constraints b.applied
  key : KeyOk a.key b

/-! ## The specification's steps -/

/-- §6.1.3 a 1. -/
def verifyStep (s : State) (p : Parsed) : Except X509.Spec.Error Unit :=
  match s.mtc with
  | some ca => Mtc.verifyMtcSignature ca p.cert
  | none => PublicKey.decode s.workingKey >>= fun key =>
      verifySignature key p.cert.signatureAlgorithm p.cert.tbs.encoding p.cert.signatureValue

/-- §6.1.3 a 2. -/
def validStep (time : DateTime) (p : Parsed) : Except X509.Spec.Error Unit :=
  if time.seconds < p.cert.tbs.validity.notBefore.seconds then .error .notYetValid
  else if time.seconds > p.cert.tbs.validity.notAfter.seconds then .error .expired
  else .ok ()

/-- §6.1.3 a 4. -/
def issuerStep (s : State) (p : Parsed) : Except X509.Spec.Error Unit :=
  if p.cert.tbs.issuer.matchesUpTo (some 16) s.workingIssuer then .ok () else .error .issuerMismatch

theorem basicProcessing_eq (s : State) (time : DateTime) (last : Bool) (p : Parsed) :
    basicProcessing bd s time last p = (Checked.lift (verifyStep s p) >>= fun _ =>
      Checked.lift (validStep time p) >>= fun _ => Checked.lift (issuerStep s p) >>= fun _ =>
      if last || !p.selfIssued bd then checkNames s.constraints p else pure ()) := by
  have hnames : ((if (!p.selfIssued bd) = true ∨ last = true then do
      for n in p.constrainedNames do s.constraints.check bd n
    else pure ()) : Checked Unit) =
      if last || !p.selfIssued bd then checkNames s.constraints p else pure () := by
    have hf : ((do for n in p.constrainedNames do s.constraints.check bd n) : Checked Unit) =
        checkNames s.constraints p := (bind_pure _).trans (forIn_foldlM (fun _ _ => rfl) _ _)
    rw [hf]
    cases p.selfIssued bd <;> cases last <;> rfl
  rw [← hnames]
  unfold basicProcessing verifyStep validStep issuerStep
  rw [show bd.rdnAttributes = some 16 from rfl]
  have tail : ∀ x : Except X509.Spec.Error Unit, (Checked.lift (x >>= fun _ => do
      if time.seconds < p.cert.tbs.validity.notBefore.seconds then throw .notYetValid
      if time.seconds > p.cert.tbs.validity.notAfter.seconds then throw .expired
      if !p.cert.tbs.issuer.matchesUpTo (some 16) s.workingIssuer then throw .issuerMismatch) >>=
        fun _ => ((if (!p.selfIssued bd) = true ∨ last = true then do
      for n in p.constrainedNames do s.constraints.check bd n
    else pure ()) : Checked Unit)) = (Checked.lift x >>= fun _ => Checked.lift
      (if time.seconds < p.cert.tbs.validity.notBefore.seconds then .error .notYetValid
        else if time.seconds > p.cert.tbs.validity.notAfter.seconds then .error .expired
        else .ok ()) >>= fun _ => Checked.lift
      (if p.cert.tbs.issuer.matchesUpTo (some 16) s.workingIssuer then .ok ()
        else .error .issuerMismatch) >>= fun _ =>
      ((if (!p.selfIssued bd) = true ∨ last = true then do
      for n in p.constrainedNames do s.constraints.check bd n
    else pure ()) : Checked Unit)) := by
    intro x
    cases x with
    | error e => rfl
    | ok _ =>
      by_cases h1 : time.seconds < p.cert.tbs.validity.notBefore.seconds
      · simp only [ite_eq_left h1]; rfl
      simp only [ite_eq_right h1]
      by_cases h2 : time.seconds > p.cert.tbs.validity.notAfter.seconds
      · simp only [ite_eq_left h2]; rfl
      simp only [ite_eq_right h2]
      cases p.cert.tbs.issuer.matchesUpTo (some 16) s.workingIssuer <;> rfl
  cases s.mtc with
  | some ca => exact tail _
  | none =>
    cases PublicKey.decode s.workingKey with
    | error e => rfl
    | ok key => exact tail _

/-- The smaller of `l` and a `pathLenConstraint` (§6.1.4 m). -/
def limited : Option Nat → Nat → Nat
  | some m, l => if m < l then m else l
  | none, l => l

/-- §6.1.4 without the state that the path determines: the next `max_path_length`. -/
def nextLength (len : Nat) (p : Parsed) : Except X509.Spec.Error Nat :=
  if p.cert.tbs.version ≠ 2 then .error .notCa
  else match p.ext.basicConstraints with
    | none => .error .notCa
    | some bc =>
      if !bc.ca then .error .notCa
      else if !p.selfIssued bd && len = 0 then .error .pathLenExceeded
      else
        if (p.ext.keyUsage.map fun ku => !ku.bit keyUsageKeyCertSign).getD false then
          .error .keyCertSignMissing
        else if p.ext.unknownCritical then .error .unknownCriticalExtension
        else
          let l := if p.selfIssued bd then len else len - 1
          .ok (limited bc.pathLen l)

theorem prepareNext_eq (s : State) (p : Parsed) : prepareNext bd s p =
    (nextLength s.maxPathLength p >>= fun l => .ok ⟨p.cert.tbs.spki, p.cert.tbs.subject,
      s.constraints.add p.ext.nameConstraints, l, none⟩) := by
  unfold prepareNext nextLength
  by_cases hv : p.cert.tbs.version ≠ 2
  · simp only [ite_eq_left hv]; rfl
  simp only [ite_eq_right hv]
  cases p.ext.basicConstraints with
  | none => rfl
  | some bc =>
  obtain ⟨ca, pathLen⟩ := bc
  cases ca with
  | false => rfl
  | true =>
  generalize p.selfIssued bd = self
  cases self <;> cases pathLen <;> rcases hk : p.ext.keyUsage with _ | ku <;>
    (try cases ku.bit keyUsageKeyCertSign) <;> cases p.ext.unknownCritical <;>
    by_cases h0 : s.maxPathLength = 0 <;> simp [h0, limited]
  all_goals (repeat' split) <;> first | rfl | (exfalso; omega)

/-! ## The library's steps -/

/-- `?` on an uncounted refusal returns it with the count that stands. -/
macro "passes1" : tactic => `(tactic| (
  intro e
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, Aeneas.Std.uncurry_apply_pair]))

theorem max_at_least : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]

theorem verify_issued_spec {V : Type} {inst : signature.Verifier V} {v : V} (hv : Sound inst v)
    (key : cert.Spki) (hk : SpkiOk key) (c : cert.Certificate) (hc : CertOk c) :
    path.verify_issued inst v key c ⦃ x => Match (fun _ _ => True) x
      (PublicKey.decode (spkiOf key) >>= fun k => verifySignature k (certOf c).signatureAlgorithm
        (certOf c).tbs.encoding (certOf c).signatureValue) ⦄ := by
  unfold path.verify_issued
  matches (public_key_decode_spec key hk) with k k' hs hr
  exact verify_signature_spec hv k k' hr c.signature_algorithm hc.algorithm c.tbs.encoding
    c.signature_value hc.signed

theorem verify_anchored_spec {V : Type} {inst : signature.Verifier V} {v : V} (hv : Sound inst v)
    {anchor : path.TrustAnchor} {b : TrustAnchor} (ha : AnchorRel anchor b) (c : cert.Certificate)
    (hc : CertOk c) (p : Parsed) (hp : p.cert = certOf c) (s : State) (hs : s.mtc = b.mtc)
    (hk : s.workingKey = b.spki) :
    path.verify_anchored inst v anchor.key c ⦃ x =>
      Match (fun _ _ => True) x (verifyStep s p) ⦄ := by
  unfold path.verify_anchored verifyStep
  have h := ha.key
  rw [hs, hk, hp]
  cases hkey : anchor.key with
  | Spki key =>
    rw [hkey] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h2, h3]
    exact verify_issued_spec hv key h1 c hc
  | Mtc ca =>
    rw [hkey] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2]
    exact verify_mtc_signature_spec hv ca h1 c hc

/-- §6.1.2's state before the certificate after `ps`. -/
def stateOf (a : TrustAnchor) (ps : List Parsed) (len : Nat) : State :=
  match ps.getLast? with
  | none => ⟨a.spki, a.subject, constraintsOf a.nameConstraints a.applied ps, len, a.mtc⟩
  | some q => ⟨q.cert.tbs.spki, q.cert.tbs.subject, constraintsOf a.nameConstraints a.applied ps, len, none⟩

theorem OnPath.last {certs : Slice path.Parsed} {is : Slice Std.Usize} {ps : List Parsed}
    (h : OnPath certs is.val ps) {q : Parsed} (hq : ps.getLast? = some q) :
    ∃ i j a, Slice.len is - 1#usize = ok i ∧ Slice.index_usize is i = ok j ∧
      Slice.index_usize certs j = ok a ∧ PRel a q := by
  have hl := h.length_eq
  have hne : ps ≠ [] := by rintro rfl; cases hq
  have hpos : 0 < ps.length := List.length_pos_iff.mpr hne
  have h1 : (Slice.len is).val = ps.length := by rw [← hl]; simp [Slice.length]
  have hsub : Slice.len is - 1#usize ⦃ i => i.val = ps.length - 1 ⦄ := by
    step as ⟨i, hi⟩
    simpa [h1] using hi
  obtain ⟨i, hi, hv⟩ := spec_returns hsub
  obtain ⟨j, a, h2, h3, h4⟩ := h.index (i := i) (p := q) (by
    rw [hv, ← hq, List.getLast?_eq_getElem?])
  exact ⟨i, j, a, hi, h2, h3, h4⟩

theorem empty_path {certs : Slice path.Parsed} {is : Slice Std.Usize} {ps : List Parsed}
    (h : OnPath certs is.val ps) : core.slice.Slice.is_empty is = ok ps.isEmpty := by
  unfold core.slice.Slice.is_empty
  have hl : is.length = ps.length := h.length_eq
  rw [hl]
  cases ps <;> simp

/-- What the validation of one path reads. -/
structure ValidateOk {V : Type} (inst : signature.Verifier V) (v : path.Validate V)
    (a : TrustAnchor) : Prop where
  sound : Sound inst v.verifier
  anchor : AnchorRel v.anchor a

theorem verify_working_spec {V : Type} {inst : signature.Verifier V} {v : path.Validate V}
    {a : TrustAnchor} (h : ValidateOk inst v a) (issuers : Slice Std.Usize) {ps : List Parsed}
    (hp : OnPath v.certs issuers.val ps) (p : path.Parsed) {p' : Parsed} (hr : PRel p p')
    (len : Nat) :
    path.Validate.verify_working inst v issuers p ⦃ x =>
      Match (fun _ _ => True) x (verifyStep (stateOf a ps len) p') ⦄ := by
  unfold path.Validate.verify_working
  rw [empty_path hp, bind_ok]
  cases hq : ps.getLast? with
  | none =>
    obtain rfl : ps = [] := List.getLast?_eq_none_iff.mp hq
    exact verify_anchored_spec h.sound h.anchor p.cert hr.ok p' hr.cert _ rfl rfl
  | some q =>
    have : ps.isEmpty = false := by cases ps <;> simp_all
    rw [this]
    obtain ⟨i, j, b, h1, h2, h3, h4⟩ := hp.last hq
    simp only [Bool.false_eq_true, ite_false, h1, h2, h3, bind_ok]
    unfold verifyStep stateOf
    simp only [hq, hr.cert, h4.cert]
    exact verify_issued_spec h.sound b.cert.tbs.spki h4.ok.tbs.spki p.cert hr.ok

theorem issuer_matches_spec {V : Type} {inst : signature.Verifier V} {v : path.Validate V}
    {a : TrustAnchor} (h : ValidateOk inst v a) (issuers : Slice Std.Usize) {ps : List Parsed}
    (hp : OnPath v.certs issuers.val ps) (p : path.Parsed) {p' : Parsed} (hr : PRel p p')
    (len : Nat) :
    path.Validate.issuer_matches inst v issuers p ⦃ b => b =
      p'.cert.tbs.issuer.matchesUpTo (some 16) (stateOf a ps len).workingIssuer ⦄ := by
  unfold path.Validate.issuer_matches
  rw [empty_path hp, bind_ok, hr.cert]
  cases hq : ps.getLast? with
  | none =>
    obtain rfl : ps = [] := List.getLast?_eq_none_iff.mp hq
    show names.Name.matches p.cert.tbs.issuer v.anchor.subject ⦃ _ ⦄
    unfold stateOf
    simp only [List.getLast?_nil, h.anchor.subject]
    exact name_matches_spec _ _ hr.ok.tbs.issuer h.anchor.nameOk
  | some q =>
    have : ps.isEmpty = false := by cases ps <;> simp_all
    rw [this]
    obtain ⟨i, j, b, h1, h2, h3, h4⟩ := hp.last hq
    simp only [Bool.false_eq_true, ite_false, h1, h2, h3, bind_ok]
    unfold stateOf
    simp only [hq, h4.cert]
    exact name_matches_spec _ _ hr.ok.tbs.issuer h4.ok.tbs.subject

theorem check_validity_spec (p : path.Parsed) {p' : Parsed} (hr : PRel p p') (time : der.DateTime) :
    path.check_validity p time ⦃ x =>
      Match (fun _ _ => True) x (validStep (dateTime time) p') ⦄ := by
  unfold path.check_validity validStep
  rw [hr.cert]
  refine WP.spec_bind (seconds_spec time) ?_
  intro now hnow
  refine WP.spec_bind (seconds_spec p.cert.tbs.validity.not_before) ?_
  intro i hi
  rw [show (certOf p.cert).tbs.validity.notBefore = dateTime p.cert.tbs.validity.not_before from rfl,
    show (certOf p.cert).tbs.validity.notAfter = dateTime p.cert.tbs.validity.not_after from rfl,
    ← hnow, ← hi]
  by_cases h1 : now.val < i.val
  · rw [ite_eq_left h1, ite_eq_left (by scalar_tac)]; simp [errE]
  rw [ite_eq_right h1, ite_eq_right (by scalar_tac)]
  refine WP.spec_bind (seconds_spec p.cert.tbs.validity.not_after) ?_
  intro j hj
  rw [← hj]
  by_cases h2 : now.val > j.val
  · rw [ite_eq_left h2, ite_eq_left (by scalar_tac)]; simp [errE]
  · rw [ite_eq_right h2, ite_eq_right (by scalar_tac)]; simp

theorem self_issued_spec (p : path.Parsed) {p' : Parsed} (hr : PRel p p') :
    path.Parsed.self_issued p ⦃ b => b = p'.selfIssued bd ⦄ := by
  unfold path.Parsed.self_issued Parsed.selfIssued
  rw [hr.cert]
  exact name_matches_spec _ _ hr.ok.tbs.subject hr.ok.tbs.issuer

/-- `?` on an uncounted step inside a counted one. -/
theorem lift_spec {m : Except X509.Spec.Error Unit} {f : Unit → Checked Unit} {k : Std.Usize}
    {x : Result (core.result.Result Unit error.Error)}
    {g : core.result.Result Unit error.Error →
      Result (core.result.Result Unit error.Error × Std.Usize)}
    (h : x ⦃ y => Match (fun _ _ => True) y m ⦄)
    (hok : g (.Ok ()) ⦃ y => Spent y (f ()) k.val ⦄)
    (herr : ∀ e, g (.Err e) = ok (.Err e, k)) :
    Std.bind x g ⦃ y => Spent y (Checked.lift m >>= f) k.val ⦄ := by
  refine WP.spec_bind h ?_
  intro y hy
  unfold Spent at hok ⊢
  simp only [run_bind, run_lift]
  rcases match_cases hy with ⟨⟨⟩, ⟨⟩, rfl, h1, -⟩ | ⟨e, rfl, h1⟩
  · rw [h1]; exact hok
  · rw [h1, herr]; simp [Ran, WP.spec_ok]

theorem basic_processing_spec {V : Type} {inst : signature.Verifier V} {v : path.Validate V}
    {a : TrustAnchor} (h : ValidateOk inst v a) (issuers : Slice Std.Usize) {ps : List Parsed}
    (hp : OnPath v.certs issuers.val ps) (last : Bool) (p : path.Parsed) {p' : Parsed}
    (hr : PRel p p') (checks : Std.Usize) (len : Nat) :
    path.basic_processing inst v issuers last p checks ⦃ x =>
      Spent x (basicProcessing bd (stateOf a ps len) (dateTime v.time) last p') checks.val ⦄ := by
  have hc : (stateOf a ps len).constraints = constraintsOf a.nameConstraints a.applied ps := by
    unfold stateOf; cases ps.getLast? <;> rfl
  rw [basicProcessing_eq, hc]
  unfold path.basic_processing
  refine lift_spec (verify_working_spec h issuers hp p hr len) ?_ (by passes1)
  accepted
  refine lift_spec (check_validity_spec p hr v.time) ?_ (by passes1)
  accepted
  refine WP.spec_bind (issuer_matches_spec h issuers hp p hr len) ?_
  rintro b rfl
  unfold issuerStep
  cases p'.cert.tbs.issuer.matchesUpTo (some 16) (stateOf a ps len).workingIssuer with
  | false => simp [Spent, Ran, run_bind, errE]
  | true =>
  simp only [ite_true]
  rw [show (Checked.lift (.ok () : Except X509.Spec.Error Unit) >>= fun _ =>
    if last || !p'.selfIssued bd then checkNames (constraintsOf a.nameConstraints a.applied ps) p' else pure ()) =
    if last || !p'.selfIssued bd then checkNames (constraintsOf a.nameConstraints a.applied ps) p' else pure ()
    from rfl]
  have checked : (do
      let (r2, checks1) ← path.check_constraints v.anchor v.certs issuers p checks
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), checks1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame error.Error) residual
        ok (r3, checks1)) ⦃ x =>
      Spent x (checkNames (constraintsOf a.nameConstraints a.applied ps) p') checks.val ⦄ := by
    rw [← bind_pure (checkNames (constraintsOf a.nameConstraints a.applied ps) p')]
    refine spent_spec (check_constraints_spec v.anchor h.anchor.constraints h.anchor.applied v.certs issuers hp p hr
      checks) (fun c => ?_) (by passes)
    accepted
    simp [Spent, Ran]
  cases last with
  | true => simp only [ite_true, Bool.true_or]; exact checked
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_or]
    refine WP.spec_bind (self_issued_spec p hr) ?_
    rintro b rfl
    cases p'.selfIssued bd with
    | true => simp [Spent, Ran]
    | false => simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]; exact checked

theorem usage_lacks_spec (a : Option der.BitString) {b : Option BitString}
    (h : Option.Rel (fun a b => b = bitsOf a ∧ BitsOk a) a b) (i : Std.Usize) :
    path.usage_lacks a i ⦃ x => x = (b.map fun ku => !ku.bit i.val).getD false ⦄ := by
  unfold path.usage_lacks
  cases h with
  | none => simp
  | some h =>
    rename_i ku ku'
    obtain ⟨rfl, c, hc⟩ := h
    have hrel : bitRel ku (bitsOf ku) := ⟨rfl, rfl⟩
    refine WP.spec_bind (bit_spec ku _ hrel i (bits_unused hc hrel)) ?_
    rintro b rfl
    simp

theorem limited_path_len_spec (len : Std.Usize) {a : Option Std.U64} {b : Option Nat}
    (h : Option.Rel lenRel a b) : path.limited_path_len len a ⦃ x => x.val = limited b len.val ⦄ := by
  unfold path.limited_path_len limited
  cases h with
  | none => simp
  | some h =>
    rename_i l m
    unfold lenRel at h
    have hlm : len.val ≤ Usize.max := by scalar_tac
    have hum : Usize.max ≤ U64.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, U64.max, U64.numBits, h]
    refine WP.spec_bind (try_from_spec .Usize l) ?_
    intro r hr
    have hmax : UScalar.max .Usize = Usize.max := by
      simp only [UScalar.max, Usize.max, Usize.numBits]
    rw [hmax] at hr
    cases r with
    | Ok w =>
      simp only at hr ⊢
      by_cases hlt : w.val < len.val
      · rw [ite_eq_left (by scalar_tac)]
        simp only [WP.spec_ok]
        rw [ite_eq_left (by omega)]; omega
      · rw [ite_eq_right (by scalar_tac)]
        simp only [WP.spec_ok]
        rw [ite_eq_right (by omega)]
    | Err e =>
      simp only [WP.spec_ok] at hr ⊢
      rw [ite_eq_right (by omega)]

theorem prepare_next_spec (len : Std.Usize) (p : path.Parsed) {p' : Parsed} (hr : PRel p p') :
    path.prepare_next len p ⦃ x =>
      Match (fun a b => a.val = b) x (nextLength len.val p') ⦄ := by
  unfold path.prepare_next nextLength
  have hver : p'.cert.tbs.version = p.cert.tbs.version.val := by rw [hr.cert]; rfl
  rw [hver]
  by_cases hv : p.cert.tbs.version.val = 2
  swap
  · rw [ite_eq_left hv, ite_eq_left (by
      rw [bne_iff_ne]; intro e; exact hv (by rw [e]; rfl))]
    simp [errE]
  rw [ite_eq_right (by rw [bne_iff_ne, not_not]; exact UScalar.eq_of_val_eq hv),
    ite_eq_right (not_not.mpr hv)]
  have hb := hr.ext.basic
  generalize hb1 : p.ext.basic_constraints = o at hb
  generalize hb2 : p'.ext.basicConstraints = o' at hb
  cases hb with
  | none => simp [errE]
  | some hbc =>
  rename_i bc bc'
  simp only [← hbc.ca]
  cases bc.ca with
  | false => simp [errE]
  | true =>
  simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
  have tail : ∀ l : Std.Usize, (do
      let max_len1 ← path.limited_path_len l bc.path_len
      let b1 ← path.usage_lacks p.ext.key_usage extensions.KEY_USAGE_KEY_CERT_SIGN
      if b1 then ok (core.result.Result.Err error.Error.KeyCertSignMissing)
      else if p.ext.unknown_critical then
        ok (core.result.Result.Err error.Error.UnknownCriticalExtension)
      else ok (core.result.Result.Ok max_len1)) ⦃ x => Match (fun a b => a.val = b) x
        (if (p'.ext.keyUsage.map fun ku => !ku.bit keyUsageKeyCertSign).getD false then
          .error .keyCertSignMissing
        else if p'.ext.unknownCritical then .error .unknownCriticalExtension
        else .ok (limited bc'.pathLen l.val)) ⦄ := by
    intro l
    refine WP.spec_bind (limited_path_len_spec l hbc.pathLen) ?_
    intro m hm
    refine WP.spec_bind (usage_lacks_spec _ hr.ext.usage _) ?_
    rintro b rfl
    rw [show (extensions.KEY_USAGE_KEY_CERT_SIGN).val = keyUsageKeyCertSign by
        simp [extensions.KEY_USAGE_KEY_CERT_SIGN, keyUsageKeyCertSign],
      ← hr.ext.unknown]
    cases (p'.ext.keyUsage.map fun ku => !ku.bit keyUsageKeyCertSign).getD false with
    | true => simp [errE]
    | false =>
      cases p.ext.unknown_critical with
      | true => simp [errE]
      | false => simpa [WP.spec_ok] using hm
  refine WP.spec_bind (self_issued_spec p hr) ?_
  rintro b rfl
  cases p'.selfIssued bd with
  | true =>
    simp only [ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
    exact tail len
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, decide_eq_true_eq]
    by_cases h0 : len.val = 0
    · rw [ite_eq_left h0, ite_eq_left (UScalar.eq_of_val_eq h0)]; simp [errE]
    rw [ite_eq_right h0, ite_eq_right (fun e => h0 (by rw [e]; rfl))]
    step as ⟨l, hl⟩
    have hl' : len.val - 1 = l.val := by simpa using hl.symm
    rw [hl']
    exact tail l

/-! ## The path -/

theorem go_last (a : TrustAnchor) (time : DateTime) (s : State) (p : Parsed) :
    validatePathWith.go bd time s [p] = (basicProcessing bd s time true p >>= fun _ =>
      if p.ext.unknownCritical then throw .unknownCriticalExtension else pure ()) := rfl

theorem go_cons (time : DateTime) (s : State) (p q : Parsed) (rest : List Parsed) :
    validatePathWith.go bd time s (p :: q :: rest) = (basicProcessing bd s time false p >>= fun _ =>
      Checked.lift (prepareNext bd s p) >>= fun s' => validatePathWith.go bd time s' (q :: rest)) :=
  rfl

theorem prepared_state (a : TrustAnchor) (ps : List Parsed) (len : Nat) (p : Parsed) :
    prepareNext bd (stateOf a ps len) p =
      (nextLength len p >>= fun l => .ok (stateOf a (ps ++ [p]) l)) := by
  rw [prepareNext_eq]
  have h1 : (stateOf a ps len).maxPathLength = len := by
    unfold stateOf; cases ps.getLast? <;> rfl
  have h2 : (stateOf a ps len).constraints = constraintsOf a.nameConstraints a.applied ps := by
    unfold stateOf; cases ps.getLast? <;> rfl
  rw [h1, h2, constraintsOf_snoc]
  unfold stateOf
  simp

/-- The specification's run over the certificates from `i` on. -/
def rest (a : TrustAnchor) (time : DateTime) (path : List Parsed) (i len : Nat) : Checked Unit :=
  validatePathWith.go bd time (stateOf a (path.take i) len) (path.drop i)

theorem rest_last (a : TrustAnchor) (time : DateTime) (path : List Parsed) {i : Nat} (len : Nat)
    {p : Parsed} (hp : path[i]? = some p) (hl : i + 1 = path.length) : rest a time path i len =
      (basicProcessing bd (stateOf a (path.take i) len) time true p >>= fun _ =>
        if p.ext.unknownCritical then throw .unknownCriticalExtension else pure ()) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  unfold rest
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_nil_of_le (by omega)]
  exact go_last a time _ _

theorem rest_next (a : TrustAnchor) (time : DateTime) (path : List Parsed) {i : Nat} (len : Nat)
    {p : Parsed} (hp : path[i]? = some p) (hl : i + 1 < path.length) : rest a time path i len =
      (basicProcessing bd (stateOf a (path.take i) len) time false p >>= fun _ =>
        Checked.lift (nextLength len p) >>= fun l => rest a time path (i + 1) l) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  unfold rest
  rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hl, go_cons, prepared_state,
    List.take_add_one, hp]
  congr 1
  funext _
  cases nextLength len path[i] <;> rfl

theorem validate_at_spec {V : Type} {inst : signature.Verifier V} {v : path.Validate V}
    {a : TrustAnchor} (h : ValidateOk inst v a) {ps : List Parsed}
    (hp : OnPath v.certs v.path.val ps) (i : Std.Usize) (hi : i.val < ps.length)
    (s : path.PathState) :
    path.Validate.Insts.X509_verifyScanStepPathState.at inst v i s ⦃ x =>
      match x.1 with
      | .Ok _ => run (rest a (dateTime v.time) ps i.val s.max_path_length.val) s.checks.val =
          run (rest a (dateTime v.time) ps (i.val + 1) x.2.max_path_length.val) x.2.checks.val
      | .Err e => run (rest a (dateTime v.time) ps i.val s.max_path_length.val) s.checks.val =
          (.error (errE e), x.2.checks.val) ⦄ := by
  unfold path.Validate.Insts.X509_verifyScanStepPathState.at
  have hps := List.getElem?_eq_getElem hi
  obtain ⟨j, p, h1, h2, hr⟩ := hp.index hps
  have hlen : (Slice.len v.path).val = ps.length := by rw [← hp.length_eq]; simp [Slice.length]
  simp only [h1, h2, bind_ok]
  refine WP.spec_bind (index_to_spec v.path i (by
    show i.val ≤ v.path.val.length
    rw [hp.length_eq]; omega)) ?_
  intro issuers hiss
  have hpre : OnPath v.certs issuers.val (ps.take i.val) := by
    rw [hiss]; exact List.forall₂_take i.val hp
  refine WP.spec_bind (usize_succ (n := Slice.len v.path) (by omega)) ?_
  intro i2 hi2
  have hlast : (i2 = Slice.len v.path) ↔ i.val + 1 = ps.length := by
    rw [UScalar.eq_equiv, hi2, hlen]
  refine WP.spec_bind (basic_processing_spec h issuers hpre (decide (i2 = Slice.len v.path)) p hr
    s.checks s.max_path_length.val) ?_
  rintro ⟨r, c⟩ hx
  have hcases := ran_cases hx
  by_cases hl : i2 = Slice.len v.path
  · rw [rest_last a (dateTime v.time) ps _ hps (hlast.mp hl), run_bind]
    simp only [hl, decide_true] at hcases ⊢
    rcases hcases with ⟨c2, _, k, he, h3, rfl⟩ | ⟨e, c2, k, he, h3, rfl⟩ <;> cases he <;> rw [h3]
    · accepted
      rw [← hr.ext.unknown]
      cases p.ext.unknown_critical with
      | true => simp [errE]
      | false =>
        simp only [Bool.false_eq_true, ite_true, ite_false, WP.spec_ok]
        unfold rest
        rw [List.drop_eq_nil_of_le (by have := hlast.mp hl; omega)]
        rfl
    · refused
  · rw [rest_next a (dateTime v.time) ps _ hps (by have := mt hlast.mpr hl; omega), run_bind]
    simp only [hl, decide_false] at hcases ⊢
    rcases hcases with ⟨c2, _, k, he, h3, rfl⟩ | ⟨e, c2, k, he, h3, rfl⟩ <;> cases he <;> rw [h3]
    · accepted
      simp only [Bool.false_eq_true, ite_false]
      refine WP.spec_bind (prepare_next_spec s.max_path_length p hr) ?_
      intro y hy
      rw [run_bind, run_lift]
      rcases match_cases hy with ⟨l, l', rfl, h4, rfl⟩ | ⟨e, rfl, h4⟩
      · rw [h4]; accepted
        simp only [WP.spec_ok]
      · rw [h4]; refused
    · refused

theorem constraintsOf_nil (nc ap : Option NameConstraints) :
    constraintsOf nc ap [] = (ConstraintState.add ⟨[], []⟩ nc).add ap := by
  rw [add_eq, add_eq]; simp [constraintsOf]

theorem validatePathWith_eq (a : TrustAnchor) (time : DateTime) (path : List Parsed) :
    validatePathWith bd a path time = rest a time path 0 path.length := by
  unfold validatePathWith rest stateOf
  simp only [List.take_zero, List.getLast?_nil, List.drop_zero, constraintsOf_nil]

/-- **`Validate::run` is the specification's `validatePathWith`**: the same verdict, the same
error on a refusal, and the same count of comparisons left. -/
theorem run_spec {V : Type} {inst : signature.Verifier V} {v : path.Validate V}
    {a : TrustAnchor} (h : ValidateOk inst v a) {ps : List Parsed}
    (hp : OnPath v.certs v.path.val ps) (checks : Std.Usize) :
    path.Validate.run inst v checks ⦃ x =>
      Spent x (validatePathWith bd a ps (dateTime v.time)) checks.val ⦄ := by
  unfold path.Validate.run
  have hlen : (Slice.len v.path).val = ps.length := by rw [← hp.length_eq]; simp [Slice.length]
  rw [validatePathWith_eq]
  refine WP.spec_bind (each_spec _ v 0#usize (Slice.len v.path) _ (by simp)
    (fun i s => run (rest a (dateTime v.time) ps 0 ps.length) checks.val =
      run (rest a (dateTime v.time) ps i s.max_path_length.val) s.checks.val)
    (fun e s => run (rest a (dateTime v.time) ps 0 ps.length) checks.val =
      (.error (errE e), s.checks.val)) (by simp [hlen]) ?_) ?_
  · intro i s _ hi hinv
    rw [hlen] at hi
    refine WP.spec_mono (validate_at_spec h hp i hi s) ?_
    rintro ⟨_ | e, s2⟩ hx
    · simp only at hx ⊢; rw [hinv, hx]
    · simp only at hx ⊢; rw [hinv, hx]
  · rintro ⟨_ | e, s⟩ hx
    · simp only at hx
      rw [hlen] at hx
      have : rest a (dateTime v.time) ps ps.length s.max_path_length.val = pure () := by
        unfold rest; rw [List.drop_length]; rfl
      rw [this] at hx
      simp [Spent, Ran, hx]
    · simp only at hx
      simp [Spent, Ran, hx]

/-- **`validate_path` is the specification's `validatePath`** (RFC 5280 §6.1), for every trust
anchor and every path of certificates that decoded, with a verifier that is sound. -/
theorem validate_path_spec {V : Type} {inst : signature.Verifier V} {v : V} (hv : Sound inst v)
    (anchor : path.TrustAnchor) {a : TrustAnchor} (ha : AnchorRel anchor a)
    (certs : Slice path.Parsed) (indices : Slice Std.Usize) {ps : List Parsed}
    (hp : OnPath certs indices.val ps) (time : der.DateTime) :
    path.validate_path inst v anchor certs indices time ⦃ x =>
      Match (fun _ _ => True) x (validatePath a ps (dateTime time)) ⦄ := by
  unfold path.validate_path
  refine WP.spec_bind (run_spec (v := ⟨v, anchor, certs, indices, time⟩) ⟨hv, ha⟩ hp
    path.MAX_NAME_CONSTRAINT_CHECKS) ?_
  rintro ⟨r, c⟩ hx
  have hk : (path.MAX_NAME_CONSTRAINT_CHECKS).val = 250000 := by
    simp [path.MAX_NAME_CONSTRAINT_CHECKS]
  rw [hk] at hx
  have : validatePath a ps (dateTime time) =
      (run (validatePathWith bd a ps (dateTime time)) 250000).1 := rfl
  rw [this]
  rcases ran_cases hx with ⟨c2, _, k, he, h3, -⟩ | ⟨e, c2, k, he, h3, -⟩ <;> cases he <;> rw [h3] <;>
    simp

end X509Verify
