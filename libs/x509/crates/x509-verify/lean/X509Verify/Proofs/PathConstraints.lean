import X509Verify.Proofs.PathNames

/-!
# The constraints of the certificates before one on a path
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-- A decoded certificate is the specification's `Parsed`. -/
structure PRel (a : path.Parsed) (b : Parsed) : Prop where
  ok : CertOk a.cert
  cert : b.cert = certOf a.cert
  ext : ExtRel a.ext b.ext

/-- The certificate at an index. -/
def At (certs : Slice path.Parsed) (i : Std.Usize) (p : Parsed) : Prop :=
  ∃ a, certs.val[i.val]? = some a ∧ PRel a p

/-- The certificates at the indices of a path. -/
def OnPath (certs : Slice path.Parsed) (is : List Std.Usize) (ps : List Parsed) : Prop :=
  List.Forall₂ (At certs) is ps

theorem index_some {α : Type} {s : Slice α} {i : Std.Usize} {a : α} (h : s.val[i.val]? = some a) :
    Slice.index_usize s i = ok a := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with | none => fail .arrayOutOfBounds | some x => ok x) = ok a
  rw [h]

theorem At.index {certs : Slice path.Parsed} {i : Std.Usize} {p : Parsed} (h : At certs i p) :
    ∃ a, Slice.index_usize certs i = ok a ∧ PRel a p := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, index_some h1, h2⟩

theorem OnPath.get {certs : Slice path.Parsed} {is : List Std.Usize} {ps : List Parsed}
    (h : OnPath certs is ps) {i : Nat} {p : Parsed} (hp : ps[i]? = some p) :
    ∃ j, is[i]? = some j ∧ At certs j p := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have hi' : i < is.length := by rw [h.length_eq]; exact hi
  exact ⟨is[i], List.getElem?_eq_getElem hi', (List.forall₂_iff_get.mp h).2 i hi' hi⟩

theorem OnPath.index {certs : Slice path.Parsed} {is : Slice Std.Usize} {ps : List Parsed}
    (h : OnPath certs is.val ps) {i : Std.Usize} {p : Parsed} (hp : ps[i.val]? = some p) :
    ∃ j a, Slice.index_usize is i = ok j ∧ Slice.index_usize certs j = ok a ∧ PRel a p := by
  obtain ⟨j, h1, h2⟩ := h.get hp
  obtain ⟨a, h3, h4⟩ := h2.index
  exact ⟨j, a, index_some h1, h3, h4⟩

/-- §6.1.4 g over the certificates before one, from the trust anchor's own constraints `nc` and
those applied to it, `ap`. -/
def constraintsOf (nc ap : Option NameConstraints) (ps : List Parsed) : ConstraintState :=
  ⟨permittedOf nc ++ permittedOf ap ++ ps.flatMap fun p => permittedOf p.ext.nameConstraints,
    excludedOf nc ++ excludedOf ap ++ ps.flatMap fun p => excludedOf p.ext.nameConstraints⟩

theorem constraintsOf_snoc (nc ap : Option NameConstraints) (ps : List Parsed) (p : Parsed) :
    (constraintsOf nc ap ps).add p.ext.nameConstraints = constraintsOf nc ap (ps ++ [p]) := by
  rw [add_eq]; simp [constraintsOf]

theorem foldlM_flatMap {α β : Type} (g : α → List β) (f : Unit → β → Checked Unit) (l : List α) (u : Unit) :
    (l.flatMap g).foldlM f u = l.foldlM (fun _ x => (g x).foldlM f ()) u := by
  cases u
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.foldlM_append, List.foldlM_cons]
    exact congrArg _ (funext fun _ => ih)

/-- `?` on a refusal returns it with the count that stands. -/
macro "passes" : tactic => `(tactic| (
  intro e c
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from, Aeneas.Std.uncurry_apply_pair]))

/-- `?` after a counted step is the specification's bind. -/
theorem spent_spec {m : Checked Unit} {f : Unit → Checked Unit} {k : Nat}
    {x : Result (core.result.Result Unit error.Error × Std.Usize)}
    {g : core.result.Result Unit error.Error × Std.Usize →
      Result (core.result.Result Unit error.Error × Std.Usize)}
    (h : x ⦃ y => Spent y m k ⦄)
    (hok : ∀ c, g (.Ok (), c) ⦃ y => Spent y (f ()) c.val ⦄)
    (herr : ∀ e c, g (.Err e, c) = ok (.Err e, c)) :
    Std.bind x g ⦃ y => Spent y (m >>= f) k ⦄ := by
  refine WP.spec_bind h ?_
  intro y hy
  rcases spent_bind hy with ⟨c, rfl, h⟩ | ⟨e, c, rfl, h⟩
  · exact WP.spec_mono (hok c) fun y hy => h y hy
  · rw [herr]; simpa only [WP.spec_ok] using h

theorem check_name_spec {nc : Option extensions.NameConstraints} {nc' : Option NameConstraints}
    (hnc : Option.Rel NcRel nc nc') {ap : Option extensions.NameConstraints}
    {ap' : Option NameConstraints} (hap : Option.Rel NcRel ap ap') (certs : Slice path.Parsed)
    (issuers : Slice Std.Usize)
    {ps : List Parsed} (hp : OnPath certs issuers.val ps) (n : extensions.GeneralName)
    (hn : GnOk n) (hs : GnShort n) (checks : Std.Usize) :
    path.check_name nc ap certs issuers n checks ⦃ x =>
      Spent x ((constraintsOf nc' ap' ps).check bd (gnOf n)) checks.val ⦄ := by
  have hlen : (0#usize : Std.Usize).val + ps.length = (Slice.len issuers).val := by
    rw [← hp.length_eq]; simp [Slice.length]
  unfold path.check_name
  rw [check_eq]
  simp only [constraintsOf, List.foldlM_append, foldlM_flatMap, bind_assoc]
  refine spent_spec (check_permitted_spec hnc n hn hs checks) (fun c0 => ?_) (by passes)
  accepted
  refine spent_spec (check_permitted_spec hap n hn hs c0) (fun c1 => ?_) (by passes)
  accepted
  refine spent_spec (each_run path.PermitBy.Insts.X509_verifyScanStepUsize { certs, issuers, n }
    0#usize (Slice.len issuers) c1 ps hlen
    (fun _ p => (permittedOf p.ext.nameConstraints).foldlM (fun _ set => permitSet (gnOf n) set) ())
    () c1.val (R := fun s _ k => s.val = k) (E := fun s k => s.val = k) rfl (by
      rintro i p s ⟨⟩ _ - hi rfl
      obtain ⟨j, a, h1, h2, h3⟩ := hp.index (by simpa using hi)
      change path.PermitBy.Insts.X509_verifyScanStepUsize.at _ i s ⦃ _ ⦄
      unfold path.PermitBy.Insts.X509_verifyScanStepUsize.at
      simp only [h1, h2, bind_ok]
      exact check_permitted_spec h3.ext.constraints n hn hs s)) (fun c2 => ?_) (by passes)
  accepted
  refine spent_spec (check_excluded_spec hnc n hn hs c2) (fun c25 => ?_) (by passes)
  accepted
  refine spent_spec (check_excluded_spec hap n hn hs c25) (fun c3 => ?_) (by passes)
  accepted
  exact each_run path.ExcludeBy.Insts.X509_verifyScanStepUsize { certs, issuers, n }
    0#usize (Slice.len issuers) c3 ps hlen
    (fun _ p => (excludedOf p.ext.nameConstraints).foldlM (excludeStep (gnOf n)) ())
    () c3.val (R := fun s _ k => s.val = k) (E := fun s k => s.val = k) rfl (by
      rintro i p s ⟨⟩ _ - hi rfl
      obtain ⟨j, a, h1, h2, h3⟩ := hp.index (by simpa using hi)
      change path.ExcludeBy.Insts.X509_verifyScanStepUsize.at _ i s ⦃ _ ⦄
      unfold path.ExcludeBy.Insts.X509_verifyScanStepUsize.at
      simp only [h1, h2, bind_ok]
      exact check_excluded_spec h3.ext.constraints n hn hs s)

theorem rel_isSome {α β : Type} {R : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel R a b) : core.option.Option.is_some a = b.isSome := by
  cases h <;> rfl

theorem constrained_spec (certs : Slice path.Parsed) (issuers : Slice Std.Usize)
    {ps : List Parsed} (hp : OnPath certs issuers.val ps) :
    scan.position path.Constrained.Insts.X509_verifyScanTest { certs, issuers }
      (Slice.len issuers) ⦃ o => o = none → ∀ p ∈ ps, p.ext.nameConstraints = none ⦄ := by
  have hlen : (Slice.len issuers).val = ps.length := by
    rw [← hp.length_eq]; simp [Slice.length]
  refine WP.spec_mono (position_spec _ _ _ (fun i => (ps[i]?).any (·.ext.nameConstraints.isSome)) ?_) ?_
  · intro i hi
    rw [hlen] at hi
    obtain ⟨j, a, h1, h2, h3⟩ := hp.index (List.getElem?_eq_getElem hi)
    change path.Constrained.Insts.X509_verifyScanTest.at _ i ⦃ _ ⦄
    unfold path.Constrained.Insts.X509_verifyScanTest.at
    simp only [h1, h2, bind_ok, WP.spec_ok, List.getElem?_eq_getElem hi, Option.any_some]
    exact rel_isSome h3.ext.constraints
  · rintro o ho rfl p hpm
    simp only at ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpm
    have := ho i (by omega)
    rw [List.getElem?_eq_getElem hi, Option.any_some] at this
    simpa using this

theorem check_free (ps : List Parsed) (h : ∀ p ∈ ps, p.ext.nameConstraints = none)
    (n : GeneralName) : (constraintsOf none none ps).check bd n = pure () := by
  have h1 : constraintsOf none none ps = ⟨[], []⟩ := by
    unfold constraintsOf
    congr 1
    · simp only [permittedOf, Option.bind_none, Option.toList_none, List.nil_append]
      rw [List.flatMap_eq_nil_iff]
      intro p hp; rw [h p hp]; rfl
    · simp only [excludedOf, Option.map_none, Option.getD_none, List.nil_append]
      rw [List.flatMap_eq_nil_iff]
      intro p hp; rw [h p hp]; rfl
  rw [h1, check_eq]; rfl

/-- §6.1.3 b and c over the names of one certificate. -/
def checkNames (s : ConstraintState) (p : Parsed) : Checked Unit :=
  p.constrainedNames.foldlM (fun _ n => s.check bd n) ()

theorem san_parts {c : Slice Std.U8} {l : List GeneralName} (h : ListRel generalName c l) :
    ∃ ts, Elems (bytes c.val) ts ∧ List.Forall₂ (fun t b => gnIn t = .ok b) ts l :=
  general_name_one.parts (sequenceOf_ok h).1

theorem short_of {a : extensions.GeneralName} (h : addressLength (gnOf a) = true) : GnShort a := by
  cases a with
  | Ip s =>
    have hl : (bytes s.val).length = s.length := bytes_length _
    simp only [gnOf, addressLength, Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq, hl] at h
    have hum : 32 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
    show 2 * s.length ≤ Usize.max
    omega
  | _ => trivial

theorem check_san_spec {nc : Option extensions.NameConstraints} {nc' : Option NameConstraints}
    (hnc : Option.Rel NcRel nc nc') {ap : Option extensions.NameConstraints}
    {ap' : Option NameConstraints} (hap : Option.Rel NcRel ap ap') (certs : Slice path.Parsed)
    (issuers : Slice Std.Usize)
    {ps : List Parsed} (hp : OnPath certs issuers.val ps) {san : Option (Slice Std.U8)}
    {san' : Option (List GeneralName)}
    (hs : Option.Rel (fun a b => ListRel generalName a b ∧ b.all addressLength) san san')
    (checks : Std.Usize) :
    (match san with
      | none => ok (core.result.Result.Ok (), checks)
      | some san => scan.each_element path.CheckNames.Insts.X509_verifyScanElementStepNUsize san
          { anchor := nc, applied := ap, certs, issuers } checks) ⦃ x =>
      Spent x ((san'.getD []).foldlM (fun _ n => (constraintsOf nc' ap' ps).check bd n) ())
        checks.val ⦄ := by
  cases hs with
  | none => simp [Spent, Ran]
  | some h =>
    obtain ⟨h, hall⟩ := h
    obtain ⟨ts, h1, h2⟩ := san_parts h
    refine each_element_run path.CheckNames.Insts.X509_verifyScanElementStepNUsize _ _ checks h1 h2
      (fun _ n => (constraintsOf nc' ap' ps).check bd n) () checks.val
      (R := fun s _ k => s.val = k) (E := fun s k => s.val = k) rfl ?_
    rintro e b s ⟨⟩ _ hb hm - rfl
    change path.CheckNames.Insts.X509_verifyScanElementStepNUsize.element _ e s ⦃ _ ⦄
    unfold path.CheckNames.Insts.X509_verifyScanElementStepNUsize.element
    refine WP.spec_bind (checked_general_name_spec e hb) ?_
    rintro _ ⟨a, rfl, rfl, ha⟩
    accepted
    exact check_name_spec hnc hap certs issuers hp a ha (short_of (List.all_eq_true.mp hall _ hm))
      s

/-- A name has no RDN exactly when its contents octets are empty. -/
theorem name_empty (n : cert.Name) (h : NameOk n) :
    cert.Name.is_empty n = ok (nameOf n).rdns.isEmpty := by
  unfold cert.Name.is_empty core.slice.Slice.is_empty
  congr 1
  have ht := (sequenceOf_ok h).1
  by_cases hn : bytes n.rdns.val = []
  · unfold NameOk at h
    rw [hn] at h
    have : (nameOf n).rdns = [] := by
      have : sequenceOf rdn [] = .ok [] := rfl
      rw [this] at h; simpa using h.symm
    have hv : n.rdns.val = [] := by simpa [bytes] using hn
    simp [this, Slice.length, hv]
  · have hv : n.rdns.val ≠ [] := by simpa [bytes] using hn
    have hl2 : (nameOf n).rdns ≠ [] := by
      intro h0
      rw [h0] at ht
      generalize hs : bytes n.rdns.val = s at ht hn
      cases ht with
      | nil => exact hn rfl
    simp [Slice.length, hv, hl2]

theorem check_constraints_spec (anchor : path.TrustAnchor) {nc' ap' : Option NameConstraints}
    (hnc : Option.Rel NcRel anchor.name_constraints nc')
    (hap : Option.Rel NcRel anchor.applied_constraints ap') (certs : Slice path.Parsed)
    (issuers : Slice Std.Usize) {ps : List Parsed} (hp : OnPath certs issuers.val ps)
    (p : path.Parsed) {p' : Parsed} (h : PRel p p') (checks : Std.Usize) :
    path.check_constraints anchor certs issuers p checks ⦃ x =>
      Spent x (checkNames (constraintsOf nc' ap' ps) p') checks.val ⦄ := by
  have hsub : p'.cert.tbs.subject = nameOf p.cert.tbs.subject := by rw [h.cert]; rfl
  have hempty : cert.Name.is_empty p.cert.tbs.subject =
      ok (nameOf p.cert.tbs.subject).rdns.isEmpty := name_empty _ h.ok.tbs.subject
  have main : (do
      let b ← cert.Name.is_empty p.cert.tbs.subject
      if b then (match p.ext.subject_alt_name with
        | none => ok (core.result.Result.Ok (), checks)
        | some san => scan.each_element path.CheckNames.Insts.X509_verifyScanElementStepNUsize san
          { anchor := anchor.name_constraints, applied := anchor.applied_constraints, certs, issuers } checks)
      else do
        let (r, checks1) ← path.check_name anchor.name_constraints anchor.applied_constraints certs issuers
          (extensions.GeneralName.Directory p.cert.tbs.subject) checks
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => (match p.ext.subject_alt_name with
          | none => ok (core.result.Result.Ok (), checks1)
          | some san => scan.each_element path.CheckNames.Insts.X509_verifyScanElementStepNUsize san
            { anchor := anchor.name_constraints, applied := anchor.applied_constraints, certs, issuers } checks1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame error.Error) residual
          ok (r1, checks1)) ⦃ x =>
      Spent x (checkNames (constraintsOf nc' ap' ps) p') checks.val ⦄ := by
    rw [hempty, bind_ok]
    unfold checkNames Parsed.constrainedNames
    rw [hsub, List.foldlM_append]
    cases (nameOf p.cert.tbs.subject).rdns.isEmpty with
    | true =>
      simp only [ite_true, List.foldlM_nil, pure_bind]
      exact check_san_spec hnc hap certs issuers hp h.ext.altName checks
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.foldlM_cons, List.foldlM_nil, bind_pure]
      refine spent_spec (check_name_spec hnc hap certs issuers hp (.Directory p.cert.tbs.subject)
        h.ok.tbs.subject trivial checks) (fun c1 => ?_) (by passes)
      accepted
      exact check_san_spec hnc hap certs issuers hp h.ext.altName c1
  unfold path.check_constraints path.TrustAnchor.unconstrained
  cases hn : anchor.name_constraints with
  | some c =>
    simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
      bind_ok]
    rw [hn] at main; exact main
  | none =>
    cases ha : anchor.applied_constraints with
    | some c =>
      simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some, ite_true,
        Bool.false_eq_true, ite_false, bind_ok]
      rw [hn, ha] at main; exact main
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true, bind_ok]
      refine WP.spec_bind (constrained_spec certs issuers hp) ?_
      intro o ho
      cases o with
      | some k =>
        simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
        rw [hn, ha] at main; exact main
      | none =>
        rw [hn] at hnc
        cases hnc
        rw [ha] at hap
        cases hap
        simp only [Option.isNone_none, ite_true, WP.spec_ok]
        unfold checkNames
        rw [show (fun (_ : Unit) n => (constraintsOf none none ps).check bd n) =
            fun _ _ => pure () from funext fun _ => funext fun n => check_free ps (ho rfl) n]
        have : ∀ l : List GeneralName, l.foldlM (fun (_ : Unit) _ => (pure () : Checked Unit))
            () = pure () := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ ih => rw [List.foldlM_cons, pure_bind, ih]
        rw [this]; rfl

end X509Verify
