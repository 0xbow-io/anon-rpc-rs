import X509Verify.Proofs.PathSearch

/-!
# `verify_server` is the specification's

The search's theorem holds for anything that tries the trust anchors as the specification does.
`Search` does, by path validation's theorem and the end entity's checks, so `verify_server` is
`X509.Spec.verifyServer`.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## One candidate path -/

/-- The issuers' extended key usages, in order. -/
def issuerEkus : List Parsed → Except X509.Spec.Error Unit
  | [] => .ok ()
  | p :: l => checkIssuerEku p >>= fun _ => issuerEkus l

theorem tryPath_eq (a : TrustAnchor) {ee : Parsed} {chain l : List Parsed} (hc : chain = ee :: l)
    (time : DateTime) (ref : ReferenceId) :
    tryPath bd a chain time ref = validatePathWith bd a chain.reverse time >>= fun _ =>
      Checked.lift (issuerEkus (chain.drop 1)) >>= fun _ =>
        Checked.lift (checkEndEntity ee ref) >>= fun _ => pure () := by
  unfold tryPath
  congr 1
  funext _
  have h : ∀ l : List Parsed, (forIn l PUnit.unit fun p _ => do
      checkIssuerEku p
      pure (ForInStep.yield PUnit.unit) : Except X509.Spec.Error PUnit) = issuerEkus l := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.forIn_cons]
      unfold issuerEkus
      cases checkIssuerEku p with
      | error e => rfl
      | ok u => exact ih
  rw [h]
  subst hc
  simp only [List.drop_one, List.tail_cons]
  cases issuerEkus l with
  | error e => rfl
  | ok u => cases checkEndEntity ee ref <;> rfl

theorem issuer_ekus_spec (certs : Slice path.Parsed) {all : List Parsed} (hc : AllRel certs all)
    {c : path.Chain} {is : List Std.Usize} {ps : List Parsed} (h : ChainOk all c is ps)
    (hne : is ≠ []) :
    scan.each path.IssuerEku.Insts.X509_verifyScanStepTuple { certs := certs, chain := c } 1#usize
      c.len () ⦃ x => Match (fun _ _ => True) x.1 (issuerEkus (ps.drop 1)) ⦄ := by
  have hlen := h.len
  have hpos := List.length_pos_iff.mpr hne
  have hll := h.rel.length_eq
  refine WP.spec_mono (each_spec _ _ 1#usize _ () (by simp; omega)
    (fun i _ => issuerEkus (ps.drop 1) = issuerEkus (ps.drop i))
    (fun e _ => issuerEkus (ps.drop 1) = .error (errE e)) rfl ?_) ?_
  · intro i _ _ hi hinv
    change path.IssuerEku.Insts.X509_verifyScanStepTuple.at _ i () ⦃ _ ⦄
    unfold path.IssuerEku.Insts.X509_verifyScanStepTuple.at
    obtain ⟨j, hj⟩ : ∃ j, is[i.val]? = some j := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨f, hf1, hf2⟩ := h.certs _ _ hj
    have hil : i.val < ps.length := by omega
    have hjp : all[j.val]? = some ps[i.val] := by
      have h2 := (List.forall₂_iff_get.mp h.rel).2 i.val (by omega) hil
      simp only [List.get_eq_getElem] at h2
      rw [List.getElem?_eq_getElem (by omega)] at hj
      cases hj; exact h2
    obtain ⟨a, ha1, ha2⟩ := hc.2 _ _ hjp
    rw [array_get hf1]
    simp only [bind_ok]
    rw [hf2, show Slice.index_usize certs j = ok a from index_some ha1]
    simp only [bind_ok]
    refine WP.spec_bind (check_issuer_eku_spec a ha2) ?_
    intro r hr
    simp only [WP.spec_ok]
    rw [List.drop_eq_getElem_cons hil, show issuerEkus (ps[i.val] :: ps.drop (i.val + 1)) =
      (checkIssuerEku ps[i.val] >>= fun _ => issuerEkus (ps.drop (i.val + 1))) from rfl] at hinv
    rcases match_cases hr with ⟨⟨⟩, ⟨⟩, rfl, hs, -⟩ | ⟨e, rfl, hs⟩
    · rw [hs] at hinv; exact hinv
    · rw [hs] at hinv; exact hinv
  · rintro ⟨x, u⟩ hx
    cases x with
    | Ok v =>
      simp only at hx
      rw [hx, List.drop_eq_nil_of_le (by omega)]
      trivial
    | Err e =>
      simp only at hx
      rw [hx]
      exact rfl

/-- What the search's theorem takes of the inputs. -/
structure SearchOk {V : Type} (inst : signature.Verifier V) (s : path.Search V)
    (all : List Parsed) (anchors : List TrustAnchor) : Prop where
  sound : Sound inst s.verifier
  certs : AllRel s.certs all
  anchors : List.Forall₂ AnchorRel s.anchors.val anchors

theorem try_path_spec {V : Type} {inst : signature.Verifier V} {s : path.Search V}
    {all : List Parsed} {anchors : List TrustAnchor} (hs : SearchOk inst s all anchors)
    (i : Std.Usize) {a : TrustAnchor} (ha : anchors[i.val]? = some a) {c : path.Chain}
    {is : List Std.Usize} {ps : List Parsed} (h : ChainOk all c is ps) (hne : is ≠ [])
    {ee : Parsed} (hee : all[0]? = some ee) (hhead : ps.head? = some ee) (checks : Std.Usize) :
    path.Search.try_path inst s i c checks ⦃ x =>
      Spent x (tryPath bd a ps (dateTime s.time) (refOf s.reference)) checks.val ⦄ := by
  obtain ⟨l, hl⟩ : ∃ l, ps = ee :: l := by
    cases ps with
    | nil => cases hhead
    | cons p l => cases hhead; exact ⟨l, rfl⟩
  rw [tryPath_eq a hl]
  unfold path.Search.try_path
  refine WP.spec_bind (chain_path_spec h) ?_
  intro order horder
  have hail := (List.getElem?_eq_some_iff.mp ha).1
  have hai := (List.getElem?_eq_some_iff.mp ha).2
  have hal : i.val < s.anchors.val.length := by rw [hs.anchors.length_eq]; exact hail
  have har := (List.forall₂_iff_get.mp hs.anchors).2 i.val hal hail
  simp only [List.get_eq_getElem] at har
  rw [hai] at har
  rw [show Slice.index_usize s.anchors i = ok s.anchors.val[i.val] from
    index_some (List.getElem?_eq_getElem hal)]
  simp only [bind_ok]
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice]
  have hol : order.val.length = 7 := by simpa using order.property
  refine WP.spec_bind (index_to_spec (Array.to_slice order) c.len (by
    show c.len.val ≤ (Array.to_slice order).val.length
    rw [Array.val_to_slice, hol, h.len]; exact h.small)) ?_
  intro p hp
  rw [Array.val_to_slice, horder] at hp
  have hon : OnPath s.certs p.val ps.reverse := by
    rw [hp]
    unfold OnPath
    rw [List.forall₂_reverse_iff]
    refine h.rel.imp ?_
    intro j q hq
    exact hs.certs.2 _ _ hq
  refine spent_spec (run_spec (v := ⟨s.verifier, s.anchors.val[i.val], s.certs, p, s.time⟩)
    ⟨hs.sound, har⟩ hon checks) ?_ (by passes)
  intro k
  accepted
  refine WP.spec_bind (issuer_ekus_spec s.certs hs.certs h hne) ?_
  rintro ⟨r, u⟩ hr
  simp only at hr ⊢
  obtain ⟨e, he1, he2⟩ := hs.certs.2 _ _ hee
  have h0 : Slice.index_usize s.certs 0#usize = ok e := index_some he1
  unfold Spent
  simp only [run_bind, run_lift]
  rcases match_cases hr with ⟨⟨⟩, ⟨⟩, rfl, h1, -⟩ | ⟨e, rfl, h1⟩
  · rw [h1]
    accepted
    rw [h0]
    simp only [bind_ok]
    refine WP.spec_bind (check_end_entity_spec e he2 s.reference) ?_
    intro r hr
    simp only [WP.spec_ok]
    rcases match_cases hr with ⟨⟨⟩, ⟨⟩, rfl, h1, -⟩ | ⟨e, rfl, h1⟩
    · rw [h1]; exact rfl
    · rw [h1]; exact ⟨rfl, rfl⟩
  · rw [h1]
    refused
    exact ⟨rfl, rfl⟩

/-! ## The trust anchors from one chain -/

theorem tryAll_cons (time : DateTime) (ref : ReferenceId) (cur : Parsed) (chain : List Parsed)
    (a : TrustAnchor) (l : List TrustAnchor) (st : Search) :
    tryAll time ref cur chain (a :: l) st =
      if anchoredBy a cur then
        if st.budget = 0 then .error st.stop
        else
          match run (tryPath bd a chain time ref) st.checks with
          | (.ok (), _) => .ok none
          | (.error e, left) => tryAll time ref cur chain l
              { st with budget := st.budget - 1, checks := left,
                        firstError := st.firstError <|> some e }
      else tryAll time ref cur chain l st := rfl

theorem try_anchors_spec {V : Type} {inst : signature.Verifier V} {s : path.Search V}
    {all : List Parsed} {anchors : List TrustAnchor} (hs : SearchOk inst s all anchors)
    {ee : Parsed} (hee : all[0]? = some ee) :
    TryOk (path.Search.Insts.X509_verifyPathTryAnchors inst) s all anchors (dateTime s.time)
      (refOf s.reference) := by
  intro c is ps cur left st hc hcur hl
  have hps : ps ≠ [] := by rintro rfl; cases hcur
  have hne : is ≠ [] := by
    rintro rfl; exact hps (List.length_eq_zero_iff.mp hc.rel.length_eq.symm)
  have hhead : ps.head? = some ee := by
    cases ps with
    | nil => exact absurd rfl hps
    | cons p l => rw [← hee, hc.head p rfl]; rfl
  have hlen := hc.len
  have hpos := List.length_pos_iff.mpr hne
  have hal : (Slice.len s.anchors).val = anchors.length := by
    rw [← hs.anchors.length_eq]; simp [Slice.length]
  change path.Search.Insts.X509_verifyPathTryAnchors.try_anchors inst s c left ⦃ _ ⦄
  unfold path.Search.Insts.X509_verifyPathTryAnchors.try_anchors path.try_each path.try_each_loop
  apply loop.spec_decr_nat (fun (x : path.Left × Std.Usize) => anchors.length - x.2.val)
    (fun x => x.2.val ≤ anchors.length ∧ ∃ st', LeftRel x.1 st' ∧
      tryAll (dateTime s.time) (refOf s.reference) cur ps anchors st =
        tryAll (dateTime s.time) (refOf s.reference) cur ps (anchors.drop x.2.val) st')
  · rintro ⟨l, i⟩ ⟨hi, st', hl, hinv⟩
    simp only at hi hl hinv ⊢
    unfold path.try_each_loop.body
    by_cases hlt : i.val < anchors.length
    · rw [ite_eq_left (by scalar_tac)]
      obtain ⟨a, ha⟩ : ∃ a, anchors[i.val]? = some a := ⟨_, List.getElem?_eq_getElem hlt⟩
      have hai := (List.getElem?_eq_some_iff.mp ha).2
      have hasl : i.val < s.anchors.val.length := by rw [hs.anchors.length_eq]; exact hlt
      have har := (List.forall₂_iff_get.mp hs.anchors).2 i.val hasl hlt
      simp only [List.get_eq_getElem] at har
      rw [hai] at har
      rw [List.drop_eq_getElem_cons hlt, hai] at hinv
      refine WP.spec_bind (Pₘ := fun x => match x.1 with
          | .Valid => tryAll (dateTime s.time) (refOf s.reference) cur ps
              (a :: anchors.drop (i.val + 1)) st' = .ok none
          | .Exhausted => ∃ st2, tryAll (dateTime s.time) (refOf s.reference) cur ps
              (a :: anchors.drop (i.val + 1)) st' = .error st2 ∧
              x.2.first_error.map errE = st2.firstError
          | .None => ∃ st2, LeftRel x.2 st2 ∧ tryAll (dateTime s.time) (refOf s.reference) cur ps
              (a :: anchors.drop (i.val + 1)) st' = tryAll (dateTime s.time) (refOf s.reference) cur
              ps (anchors.drop (i.val + 1)) st2) ?_ ?_
      · change path.Reached.Insts.X509_verifyPathTryAnchor.try_anchor inst _ i l ⦃ _ ⦄
        unfold path.Reached.Insts.X509_verifyPathTryAnchor.try_anchor path.Reached.is_issuer
        step as ⟨last, hlast⟩
        have hlast : last.val = is.length - 1 := by omega
        obtain ⟨j, hj⟩ : ∃ j, is[is.length - 1]? = some j :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨f, hf1, hf2⟩ := hc.certs _ _ hj
        obtain ⟨e, he1, he2⟩ := hs.certs.2 _ _ (hc.last hcur hj)
        rw [array_get (by rw [hlast]; exact hf1)]
        simp only [bind_ok]
        rw [hf2, show Slice.index_usize s.certs j = ok e from index_some he1,
          show Slice.index_usize s.anchors i = ok s.anchors.val[i.val] from
            index_some (List.getElem?_eq_getElem hasl)]
        simp only [bind_ok]
        refine WP.spec_bind (name_matches_spec _ _ har.nameOk he2.ok.tbs.issuer) ?_
        intro b hb
        have hb : b = anchoredBy a cur := by
          rw [hb]; unfold anchoredBy; rw [har.subject, he2.cert]; rfl
        conv => enter [1]; rw [hb]
        simp only [tryAll_cons]
        cases anchoredBy a cur with
        | false =>
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ⟨st', hl, rfl⟩
        | true =>
          simp only [ite_true]
          by_cases hz : st'.budget = 0
          · rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [hl.paths, hz]; rfl))]
            refine WP.spec_bind (note_spec l .PathBudget) ?_
            rintro l2 ⟨-, -, h3⟩
            simp only [WP.spec_ok, hz, ite_true]
            exact ⟨_, rfl, by simp only [Search.stop, h3, hl.first]; rfl⟩
          · rw [ite_eq_right (fun e => hz (by rw [← hl.paths, e]; rfl))]
            simp only [hz, ite_false]
            have hlp := hl.paths
            step as ⟨n, hn⟩
            refine WP.spec_bind (try_path_spec hs i ha hc hne hee hhead l.checks) ?_
            rintro ⟨r, k⟩ hr
            rw [hl.checks] at hr
            rcases ran_cases hr with ⟨k2, u, m, he, h1, h2⟩ | ⟨e, k2, m, he, h1, h2⟩
            · cases he
              cases u
              change (ok (path.Tried.Valid, { l with paths := n, checks := k }) :
                Result (path.Tried × path.Left)) ⦃ _ ⦄
              simp only [WP.spec_ok]
              rw [h1]
            · cases he
              refine WP.spec_bind (note_spec _ e) ?_
              rintro l2 ⟨h3, h4, h5⟩
              simp only [WP.spec_ok, h1]
              refine ⟨_, ⟨?_, ?_, ?_⟩, rfl⟩
              · rw [h3]; simp only; omega
              · rw [h4]; exact h2
              · rw [h5, hl.first]
      · rintro ⟨t, l2⟩ ht
        cases t with
        | Valid =>
          simp only at ht
          change (ok (ControlFlow.done (path.Tried.Valid, l2)) :
            Result (ControlFlow (path.Left × Std.Usize) (path.Tried × path.Left))) ⦃ _ ⦄
          simp only [WP.spec_ok]
          rw [hinv, ht]
          rfl
        | Exhausted =>
          simp only at ht
          obtain ⟨st2, h1, h2⟩ := ht
          change (ok (ControlFlow.done (path.Tried.Exhausted, l2)) :
            Result (ControlFlow (path.Left × Std.Usize) (path.Tried × path.Left))) ⦃ _ ⦄
          simp only [WP.spec_ok]
          rw [hinv, h1]
          exact ⟨rfl, h2⟩
        | None =>
          simp only at ht
          obtain ⟨st2, h1, h2⟩ := ht
          refine WP.spec_bind (usize_succ (n := Slice.len s.anchors) (by omega)) ?_
          intro i1 hi1
          simp only [WP.spec_ok]
          refine ⟨⟨by omega, st2, h1, ?_⟩, by omega⟩
          rw [hinv, h2, hi1]
    · rw [ite_eq_right (by scalar_tac)]
      simp only [WP.spec_ok]
      rw [hinv, List.drop_eq_nil_of_le (by omega)]
      exact ⟨rfl, hl⟩
  · exact ⟨by simp, st, hl, by simp⟩

/-! ## The whole verification -/

theorem verifyServer_eq (anchors : List TrustAnchor) (endEntity : Bytes)
    (intermediates : List Bytes) (time : DateTime) (ref : ReferenceId) :
    verifyServer anchors endEntity intermediates time ref =
      (X509.Spec.Certificate.decode endEntity >>= Parsed.decode) >>= fun ee =>
        if 16 < (decodable intermediates).length then .error .pathBudget
        else match search bd anchors (decodable intermediates) time ref 6 [ee]
            ⟨32, none, 1, 250000, false⟩ with
          | .ok () => .ok ()
          | .error st => .error (st.firstError.getD .unknownIssuer) := by
  unfold verifyServer verifyServerWith
  cases X509.Spec.Certificate.decode endEntity with
  | error e => rfl
  | ok c =>
    simp only [cert_bind_ok]
    cases Parsed.decode c with
    | error e => rfl
    | ok ee =>
      simp only [cert_bind_ok]
      have h : ∀ (l : List Bytes) (acc : List Parsed), (forIn l acc fun b (acc : List Parsed) =>
          match X509.Spec.Certificate.decode b >>= Parsed.decode with
          | .ok p => pure (ForInStep.yield (acc ++ [p]))
          | .error _ => pure (ForInStep.yield acc) : Except X509.Spec.Error (List Parsed)) =
          .ok (acc ++ decodable l) := by
        intro l
        induction l with
        | nil => intro acc; simp [decodable, cert_pure_eq]
        | cons b l ih =>
          intro acc
          rw [List.forIn_cons]
          unfold decodable at ih ⊢
          rw [List.filterMap_cons]
          cases X509.Spec.Certificate.decode b >>= Parsed.decode with
          | error e => exact ih acc
          | ok p =>
            refine (ih (acc ++ [p])).trans ?_
            rw [List.append_assoc]; rfl
      have h := h intermediates []
      rw [List.nil_append] at h
      refine (congrArg (· >>= _) h).trans ?_
      simp only [cert_bind_ok]
      by_cases hl : 16 < (decodable intermediates).length
      · rw [ite_eq_left hl, ite_eq_left (by simpa [Bounds.profile] using hl)]; rfl
      · rw [ite_eq_right hl, ite_eq_right (by simpa [Bounds.profile] using hl)]; rfl

/-- A list of capacity `N` that holds every presented intermediate, or of capacity 17, gives the
specification's verification of the chain after its end entity decodes. -/
theorem verify_with_spec {V : Type} {inst : signature.Verifier V} {v : V} (hv : Sound inst v)
    (anchors : Slice path.TrustAnchor) {anchors' : List TrustAnchor}
    (ha : List.Forall₂ AnchorRel anchors.val anchors') {N : Std.Usize} (hN : 1 ≤ N.val)
    (hN17 : N.val ≤ 17) (p : path.Parsed) {ee : Parsed} (hr : PRel p ee)
    (intermediates : Slice (Slice Std.U8))
    (hcap : N.val = 17 ∨ intermediates.val.length < N.val) (time : der.DateTime)
    (reference : path.ReferenceId) :
    path.verify_with N inst v anchors p intermediates time reference ⦃ x =>
      Match (fun _ _ => True) x
        (if 16 < (decodable (octetsOf intermediates)).length then .error .pathBudget
        else match search bd anchors' (decodable (octetsOf intermediates)) (dateTime time)
            (refOf reference) 6 [ee] ⟨32, none, 1, 250000, false⟩ with
          | .ok () => .ok ()
          | .error st => .error (st.firstError.getD .unknownIssuer)) ⦄ := by
  unfold path.verify_with
  refine WP.spec_bind (certs_spec hN intermediates p hr) ?_
  rintro ⟨x, certs⟩ hx
  cases x with
  | Err e =>
    simp only at hx
    obtain ⟨rfl, hx⟩ := hx
    have hl : 16 < (decodable (octetsOf intermediates)).length := by
      rcases hcap with h | h
      · omega
      · have : (decodable (octetsOf intermediates)).length ≤ intermediates.val.length := by
          unfold decodable octetsOf
          exact (List.length_filterMap_le _ _).trans (by simp)
        omega
    rw [ite_eq_left hl]
    refused
    rfl
  | Ok u =>
    simp only at hx
    obtain ⟨h1, h2, h3⟩ := hx
    rw [ite_eq_right (by simp only [List.length_cons] at h2; omega)]
    accepted
    unfold core.array.Array.index
    simp only [core.ops.index.IndexSlice]
    have hol : certs.list.val.length = N.val := by simpa using certs.list.property
    refine WP.spec_bind (index_to_spec (Array.to_slice certs.list) certs.len (by
      show certs.len.val ≤ (Array.to_slice certs.list).val.length
      rw [Array.val_to_slice, hol, h1]; exact h2)) ?_
    intro s hs
    rw [Array.val_to_slice] at hs
    have hall : AllRel s (ee :: decodable (octetsOf intermediates)) := by
      refine ⟨by rw [hs, List.length_take, hol, h1]; omega, fun i q hq => ?_⟩
      obtain ⟨a, ha1, ha2⟩ := h3 i q hq
      refine ⟨a, ?_, ha2⟩
      rw [hs, List.getElem?_take_of_lt (by
        have := (List.getElem?_eq_some_iff.mp hq).1; omega)]
      exact ha1
    refine WP.spec_bind (graph_spec s hall (by omega) (by simp) anchors ha) ?_
    rintro _ ⟨g, rfl, hg⟩
    accepted
    have hso : SearchOk inst ⟨v, anchors, s, time, reference⟩
        (ee :: decodable (octetsOf intermediates)) anchors' := ⟨hv, hall, ha⟩
    exact search_spec hg (try_anchors_spec hso rfl) rfl

/-- **`verify_server` accepts exactly the chains that the specification's `verifyServer` accepts,
and refuses every other chain with the specification's error**, for every `Verifier` whose
primitives are sound and every set of trust anchors that came from certificates or Merkle Tree
CAs. -/
theorem verify_server_spec {V : Type} {inst : signature.Verifier V} {v : V} (hv : Sound inst v)
    (anchors : Slice path.TrustAnchor) {anchors' : List TrustAnchor}
    (ha : List.Forall₂ AnchorRel anchors.val anchors') (endEntity : Slice Std.U8)
    (intermediates : Slice (Slice Std.U8)) (time : der.DateTime) (reference : path.ReferenceId) :
    path.verify_server inst v anchors endEntity intermediates time reference ⦃ x =>
      Match (fun _ _ => True) x (verifyServer anchors' (bytes endEntity.val)
        (octetsOf intermediates) (dateTime time) (refOf reference)) ⦄ := by
  rw [verifyServer_eq]
  unfold path.verify_server
  matches (parsed_decode_spec endEntity) with p ee hs hr
  have hlen : (Slice.len intermediates).val = intermediates.val.length := by
    simp [Slice.length]
  simp only [path.CERTS_ONE_INTERMEDIATE, path.CERTS_THREE_INTERMEDIATES]
  split
  · rename_i h
    exact verify_with_spec hv anchors ha (by decide) (by decide) p hr intermediates
      (Or.inr (by scalar_tac)) time reference
  · split
    · rename_i _ h
      exact verify_with_spec hv anchors ha (by decide) (by decide) p hr intermediates
        (Or.inr (by scalar_tac)) time reference
    · exact verify_with_spec hv anchors ha (by decide) (by decide) p hr intermediates
        (Or.inl rfl) time reference

end X509Verify
