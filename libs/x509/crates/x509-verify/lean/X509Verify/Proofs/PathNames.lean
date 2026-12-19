import X509Verify.Proofs.PathRun
import X509Verify.Proofs.Names
import X509Verify.Proofs.Decoded
import X509Verify.Proofs.Size

/-!
# Name constraints on a path (RFC 5280 §6.1.3 b and c)
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-- The specification's bounds, which the library's constants are. -/
abbrev bd : Bounds := Bounds.profile

/-- An address of a name is short enough to compare with an address and mask. -/
def GnShort : extensions.GeneralName → Prop
  | .Ip s => 2 * s.length ≤ Usize.max
  | _ => True

theorem form_spec (n : extensions.GeneralName) :
    extensions.GeneralName.form n ⦃ x => x.val = (gnOf n).form ⦄ := by
  unfold extensions.GeneralName.form
  cases n <;> simp [gnOf, GeneralName.form]

theorem path_within_spec (role : Bool) (n base : extensions.GeneralName) (hn : GnOk n)
    (hb : GnOk base) (hs : GnShort n) :
    path.within role n base ⦃ x => Match (fun a b => a = b) x
      (X509.Spec.within bd role (gnOf n) (gnOf base)) ⦄ := by
  unfold path.within X509.Spec.within
  cases n <;> cases base <;> simp only [gnOf, WP.spec_ok, cert_pure_eq, match_ok_ok]
  · rename_i x b
    refine WP.spec_bind (valid_constraint_spec b) ?_
    rintro _ rfl
    cases validDnsConstraint (bytes b.val) with
    | false => simp [cert_throw_eq, errE]
    | true =>
      simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      refine WP.spec_bind (valid_presented_spec x) ?_
      rintro _ rfl
      cases validPresentedDns (bytes x.val) with
      | false => cases role <;> simp
      | true =>
        simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
        refine WP.spec_bind (dns_within_spec role x b) ?_
        rintro _ rfl
        simp
  · rename_i x b
    refine WP.spec_bind (name_within_spec x b hn hb) ?_
    rintro _ rfl
    simp [Bounds.profile]
  · rename_i x b
    refine WP.spec_bind (ip_within_spec x b hs) ?_
    rintro _ rfl
    simp

/-- One comparison of a name with a subtree of any form: whether the name is within it, or
`none` for a subtree of another form. -/
def compareTo (role : Bool) (n base : GeneralName) : Checked (Option Bool) := do
  spendCheck bd
  if base.form = n.form then
    match ← Checked.lift (within bd role n base) with
    | none => throw .unsupportedNameConstraint
    | some v => pure (some v)
  else pure none

theorem run_spend (k : Nat) : run (spendCheck bd) k =
    if k = 0 then (.error .nameConstraintBudget, k) else (.ok (), k - 1) := by
  by_cases h : k = 0
  · subst h; rfl
  · rw [ite_eq_right h]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rfl

theorem compare_spec (role : Bool) (n base : extensions.GeneralName) (hn : GnOk n)
    (hb : GnOk base) (hs : GnShort n) (checks : Std.Usize) :
    path.compare role n base checks ⦃ x =>
      Match (fun a b => a = b) x.1 (run (compareTo role (gnOf n) (gnOf base)) checks.val).1 ∧
      x.2.val = (run (compareTo role (gnOf n) (gnOf base)) checks.val).2 ⦄ := by
  unfold path.compare compareTo
  rw [run_bind, run_spend]
  by_cases h0 : checks.val = 0
  · rw [ite_eq_left h0, ite_eq_left (UScalar.eq_of_val_eq h0)]
    simp [errE]
  rw [ite_eq_right h0, ite_eq_right (fun e => h0 (by rw [e]; rfl))]
  step as ⟨c, hc⟩
  have hc' : c.val = checks.val - 1 := hc
  refine WP.spec_bind (form_spec base) ?_
  intro i hi
  refine WP.spec_bind (form_spec n) ?_
  intro j hj
  by_cases hf : (gnOf base).form = (gnOf n).form
  swap
  · rw [ite_eq_right hf, ite_eq_left (by
      rw [bne_iff_ne]; intro e; exact hf (by rw [← hi, ← hj, e]))]
    simp [hc']
  rw [ite_eq_left hf, ite_eq_right (by
    rw [bne_iff_ne, not_not]; exact UScalar.eq_of_val_eq (by rw [hi, hj, hf]))]
  refine WP.spec_bind (path_within_spec role n base hn hb hs) ?_
  intro r hr
  rw [run_bind, run_lift]
  rcases match_cases hr with ⟨a, b, rfl, h, rfl⟩ | ⟨e, rfl, h⟩
  · accepted
    rw [h]
    cases a <;> simp [errE, hc']
  · refused
    rw [h]
    simp [hc']

/-! ## The specification's folds -/

/-- One subtree of a permitted set: whether a subtree so far has the name's form, and whether one
contains the name. -/
def permitStep (n : GeneralName) (st : Bool × Bool) (base : GeneralName) : Checked (Bool × Bool) :=
  compareTo true n base >>= fun o => match o with
    | none => pure st
    | some v => pure (true, st.2 || v)

/-- One permitted set. -/
def permitSet (n : GeneralName) (set : List GeneralName) : Checked Unit :=
  set.foldlM (permitStep n) (false, false) >>= fun st =>
    if st.1 && !st.2 then throw .nameNotPermitted else pure ()

/-- One excluded subtree. -/
def excludeStep (n : GeneralName) (_ : Unit) (base : GeneralName) : Checked Unit :=
  compareTo false n base >>= fun o => match o with
    | some true => throw .nameExcluded
    | _ => pure ()

theorem check_eq (s : ConstraintState) (n : GeneralName) : s.check bd n =
    (s.permitted.foldlM (fun _ set => permitSet n set) () >>= fun _ =>
      s.excluded.foldlM (excludeStep n) ()) := by
  unfold ConstraintState.check
  refine congrArg₂ (· >>= ·) (forIn_foldlM (fun set _ => ?_) _ _)
    (funext fun _ => (bind_pure _).trans (forIn_foldlM (fun base _ => ?_) _ _))
  · unfold permitSet
    rw [bind_assoc]
    refine congrArg₂ (· >>= ·) (forIn_foldlM (fun base r => ?_) _ _) (funext fun r => ?_)
    · unfold permitStep compareTo
      simp only [bind_assoc]
      refine congrArg₂ (· >>= ·) rfl (funext fun _ => ?_)
      by_cases h : base.form = n.form
      · simp only [ite_eq_left h, bind_assoc]
        refine congrArg₂ (· >>= ·) rfl (funext fun o => ?_)
        cases o <;> rfl
      · simp only [ite_eq_right h]; rfl
    · dsimp only
      cases (r.1 && !r.2) <;> rfl
  · unfold excludeStep compareTo
    simp only [bind_assoc]
    refine congrArg₂ (· >>= ·) rfl (funext fun _ => ?_)
    by_cases h : base.form = n.form
    · simp only [ite_eq_left h, bind_assoc]
      refine congrArg₂ (· >>= ·) rfl (funext fun o => ?_)
      rcases o with _ | _ | _ <;> rfl
    · simp only [ite_eq_right h]; rfl

/-! ## Reading a list again -/

theorem checked_base_spec (e : reader.Element) {b : GeneralName} (h : subtreeIn (elt e) = .ok b) :
    extensions.checked_base e ⦃ x => ∃ a, x = .Ok a ∧ gnOf a = b ∧ GnOk a ⦄ := by
  have h0 := parseAll_inv h
  simp only [parser_bind] at h0
  obtain ⟨⟨b', r⟩, h1, h2⟩ := bind_ok_inv h0
  obtain ⟨t, h3, h4⟩ := general_name_one.inv h1
  have hb : b' = b := by
    obtain ⟨⟨o, r2⟩, h5, h6⟩ := bind_ok_inv h2
    cases o with
    | some m =>
      simp only [Option.isSome_some, parser_bind] at h6
      obtain ⟨⟨v, r3⟩, h7, h8⟩ := bind_ok_inv h6
      by_cases hv : v = 0
      · simp only [ite_eq_left hv, parser_bind, parser_throw, cert_bind_err] at h8; cases h8
      · simp only [ite_eq_right hv, parser_bind, parser_throw, cert_bind_err] at h8; cases h8
    | none =>
      simp only [parser_bind] at h6
      obtain ⟨⟨o2, r4⟩, h7, h8⟩ := bind_ok_inv h6
      cases o2 with
      | some m =>
        simp only [Option.isSome_some, ite_true, parser_bind, parser_throw, cert_bind_err] at h8
        cases h8
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h8
        cases b' with
        | ipAddress c =>
          simp only at h8
          split at h8
          · simp only [parser_bind, parser_throw, cert_bind_err] at h8; cases h8
          · split at h8
            · simp only [parser_bind, parser_throw, cert_bind_err] at h8; cases h8
            · cases h8; rfl
        | _ => cases h8; rfl
  subst hb
  unfold extensions.checked_base
  accepted
  refine WP.spec_bind (any_spec (inBounds_new e.contents)) ?_
  rintro ⟨x, r1⟩ hx
  simp only [elt_contents] at h3
  rw [left_new, h3] at hx
  rcases reads_cases hx with ⟨o, tb, rfl, hs, ⟨rfl, how⟩, hb1⟩ | ⟨e, rfl, hs⟩
  rotate_left
  · cases hs
  simp only [liftDer_ok, Except.ok.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, -⟩ := hs
  accepted
  exact checked_general_name_spec o h4

/-! ## One certificate's constraints -/

/-- The count left after a loop is the specification's, whether or not it refused. -/
def Spent (x : core.result.Result Unit error.Error × Std.Usize) (m : Checked Unit) (k : Nat) :
    Prop := Ran (fun s _ k => s.val = k) (fun s k => s.val = k) x (run m k)

theorem spent_bind {m : Checked Unit} {f : Unit → Checked Unit} {k : Nat}
    {x : core.result.Result Unit error.Error × Std.Usize} (h : Spent x m k) :
    (∃ c : Std.Usize, x = (.Ok (), c) ∧ ∀ y, Spent y (f ()) c.val → Spent y (m >>= f) k) ∨
    ∃ e c, x = (.Err e, c) ∧ Spent x (m >>= f) k := by
  rcases ran_cases h with ⟨s, _, k', rfl, h1, h2⟩ | ⟨e, s, k', rfl, h1, h2⟩
  · refine Or.inl ⟨s, rfl, fun y hy => ?_⟩
    unfold Spent at hy ⊢
    rw [run_bind, h1]
    rw [h2] at hy
    exact hy
  · refine Or.inr ⟨e, s, rfl, ?_⟩
    unfold Spent
    rw [run_bind, h1]
    exact ⟨rfl, h2⟩

theorem permit_element_spec (n : extensions.GeneralName) (hn : GnOk n) (hs : GnShort n)
    (e : reader.Element) {b : GeneralName} (h : subtreeIn (elt e) = .ok b) (s : path.Permitted)
    (a : Bool × Bool) (k : Nat) (h0 : s.checks.val = k ∧ s.same_form = a.1 ∧ s.found = a.2) :
    path.Permit.Insts.X509_verifyScanElementStepAPermitted.element n e s ⦃ x =>
      Ran (fun s a k => s.checks.val = k ∧ s.same_form = a.1 ∧ s.found = a.2)
        (fun s k => s.checks.val = k) x (run (permitStep (gnOf n) a b) k) ⦄ := by
  unfold path.Permit.Insts.X509_verifyScanElementStepAPermitted.element permitStep
  refine WP.spec_bind (checked_base_spec e h) ?_
  rintro _ ⟨base, rfl, rfl, hb⟩
  accepted
  refine WP.spec_bind (compare_spec true n base hn hb hs s.checks) ?_
  rintro ⟨r, c⟩ ⟨hr, hc⟩
  simp only at hr hc
  rw [run_bind]
  obtain ⟨hk, hf, hg⟩ := h0
  rw [hk] at hr hc
  generalize run (compareTo true (gnOf n) (gnOf base)) k = y at hr hc
  obtain ⟨y, k'⟩ := y
  rcases match_cases hr with ⟨o, _, rfl, h1, rfl⟩ | ⟨e, rfl, h1⟩
  · simp only at h1 hc
    subst h1
    accepted
    cases o with
    | none => simpa [Ran] using ⟨hc, hf, hg⟩
    | some v =>
      simp only [hg]
      cases ha : a.2 <;> simp [Ran, hc, ha]
  · simp only at h1 hc
    subst h1
    refused
    exact ⟨rfl, hc⟩

/-- The permitted sets one certificate's constraints hold. -/
def permittedOf (nc : Option NameConstraints) : List (List GeneralName) :=
  (nc.bind (·.permitted)).toList

/-- The excluded subtrees one certificate's constraints hold. -/
def excludedOf (nc : Option NameConstraints) : List GeneralName :=
  (nc.map (·.excluded)).getD []

theorem add_eq (s : ConstraintState) (nc : Option NameConstraints) :
    s.add nc = ⟨s.permitted ++ permittedOf nc, s.excluded ++ excludedOf nc⟩ := by
  cases nc <;> simp [ConstraintState.add, permittedOf, excludedOf]

theorem subtree_parts {c : Slice Std.U8} {l : List GeneralName} (h : ListRel generalSubtree c l) :
    ∃ ts, Elems (bytes c.val) ts ∧ List.Forall₂ (fun t b => subtreeIn t = .ok b) ts l := by
  obtain ⟨ts, h1, h2⟩ := Taken.parts subtree_one (sequenceOf_ok h).1
  exact ⟨ts, h1, h2.imp fun _ _ h => h.2⟩

theorem check_permitted_spec {nc : Option extensions.NameConstraints} {nc' : Option NameConstraints}
    (hnc : Option.Rel NcRel nc nc') (n : extensions.GeneralName) (hn : GnOk n) (hs : GnShort n)
    (checks : Std.Usize) :
    path.check_permitted nc n checks ⦃ x =>
      Spent x ((permittedOf nc').foldlM (fun _ set => permitSet (gnOf n) set) ()) checks.val ⦄ := by
  unfold path.check_permitted permittedOf
  cases hnc with
  | none => simp [Spent, Ran]
  | some h =>
    rename_i nc nc'
    have hp := h.permitted
    simp only [Option.bind_some]
    cases hp' : nc.permitted <;> cases hq' : nc'.permitted <;> rw [hp', hq'] at hp <;>
      first | (exfalso; cases hp; done) | skip
    · simp [Spent, Ran]
    cases hp with
    | some hl =>
    rename_i set l
    obtain ⟨ts, h1, h2⟩ := subtree_parts hl
    simp only [Option.toList_some, List.foldlM_cons, List.foldlM_nil]
    rw [show (permitSet (gnOf n) l >>= fun _ => pure ()) = permitSet (gnOf n) l from bind_pure _]
    unfold permitSet Spent
    rw [run_bind]
    have hloop := each_element_run path.Permit.Insts.X509_verifyScanElementStepAPermitted set n
      { checks, same_form := false, found := false } h1 h2 (permitStep (gnOf n)) (false, false)
      checks.val (R := fun s a k => s.checks.val = k ∧ s.same_form = a.1 ∧ s.found = a.2)
      (E := fun s k => s.checks.val = k) ⟨rfl, rfl, rfl⟩ (by
        intro e b s a k hb _ _ h
        exact permit_element_spec n hn hs e hb s a k h)
    refine WP.spec_bind hloop ?_
    rintro ⟨r, st⟩ hr
    rcases ran_cases hr with ⟨s2, a2, k2, he, h3, h4, h5, h6⟩ | ⟨er, s2, k2, he, h3, h4⟩
    · cases he
      rw [h3]
      accepted
      obtain ⟨a, b⟩ := a2
      simp only at h5 h6
      cases a <;> cases b <;> simp [h5, h6, Ran, h4, errE]
    · cases he
      rw [h3]
      refused
      exact ⟨rfl, h4⟩

theorem exclude_element_spec (n : extensions.GeneralName) (hn : GnOk n) (hs : GnShort n)
    (e : reader.Element) {b : GeneralName} (h : subtreeIn (elt e) = .ok b) (s : Std.Usize) :
    path.Exclude.Insts.X509_verifyScanElementStepAUsize.element n e s ⦃ x =>
      Spent x (excludeStep (gnOf n) () b) s.val ⦄ := by
  unfold path.Exclude.Insts.X509_verifyScanElementStepAUsize.element excludeStep Spent
  refine WP.spec_bind (checked_base_spec e h) ?_
  rintro _ ⟨base, rfl, rfl, hb⟩
  accepted
  refine WP.spec_bind (compare_spec false n base hn hb hs s) ?_
  rintro ⟨r, c⟩ ⟨hr, hc⟩
  simp only at hr hc
  rw [run_bind]
  generalize run (compareTo false (gnOf n) (gnOf base)) s.val = y at hr hc
  obtain ⟨y, k'⟩ := y
  rcases match_cases hr with ⟨o, _, rfl, h1, rfl⟩ | ⟨e, rfl, h1⟩
  · simp only at h1 hc
    subst h1
    accepted
    rcases o with _ | _ | _ <;> simp [Ran, hc, errE]
  · simp only at h1 hc
    subst h1
    refused
    exact ⟨rfl, hc⟩

theorem check_excluded_spec {nc : Option extensions.NameConstraints} {nc' : Option NameConstraints}
    (hnc : Option.Rel NcRel nc nc') (n : extensions.GeneralName) (hn : GnOk n) (hs : GnShort n)
    (checks : Std.Usize) :
    path.check_excluded nc n checks ⦃ x =>
      Spent x ((excludedOf nc').foldlM (excludeStep (gnOf n)) ()) checks.val ⦄ := by
  unfold path.check_excluded excludedOf
  cases hnc with
  | none => simp [Spent, Ran]
  | some h =>
    rename_i nc nc'
    have hp := h.excluded
    simp only [Option.map_some, Option.getD_some]
    cases hp' : nc.excluded with
    | none =>
      rw [hp'] at hp
      rw [hp]; simp [Spent, Ran]
    | some set =>
    rw [hp'] at hp
    obtain ⟨ts, h1, h2⟩ := subtree_parts hp
    exact each_element_run path.Exclude.Insts.X509_verifyScanElementStepAUsize set n checks h1 h2
      (excludeStep (gnOf n)) () checks.val
      (R := fun s _ k => s.val = k) (E := fun s k => s.val = k) rfl (by
        rintro e b s ⟨⟩ _ hb - - rfl
        exact exclude_element_spec n hn hs e hb s)

end X509Verify
