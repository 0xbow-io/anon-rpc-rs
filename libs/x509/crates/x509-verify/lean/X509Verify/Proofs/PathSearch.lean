import X509Verify.Proofs.PathChain

/-!
# The path search (RFC 4158) is the specification's

The specification's search recurses on the chain, and the code keeps the chain on a stack and
loops. `Meets` says what the loop owes from a position, given the specification's result there,
for any condition on where it ends: a valid path ends it, a spent bound ends it, and any other
refusal leaves it at the caller's position.
-/

open Aeneas Aeneas.Std Result
open x509_verify
open X509.Spec X509.Spec.Der

namespace X509Verify

/-! ## A `for` loop that may return -/

/-- Runs `step` over a list until it refuses or returns. -/
def steps {α σ ε : Type} (step : α → σ → Except ε (Option σ)) : List α → σ → Except ε (Option σ)
  | [], s => .ok (some s)
  | a :: l, s => match step a s with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some s) => steps step l s

/-- The pass of a `for` loop that does what a step does. -/
def Pass {σ ε : Type} (x : Except ε (ForInStep (Option Unit × σ))) :
    Except ε (Option σ) → Prop
  | .error e => x = .error e
  | .ok none => ∃ s, x = .ok (.done (some (), s))
  | .ok (some s) => x = .ok (.yield (none, s))

theorem forIn_steps {α σ ε : Type} {f : α → Option Unit × σ → Except ε (ForInStep (Option Unit × σ))}
    {step : α → σ → Except ε (Option σ)} (h : ∀ a s, Pass (f a (none, s)) (step a s))
    {J : Option Unit × σ → Except ε Unit} {K : σ → Except ε Unit}
    (h1 : ∀ s, J (some (), s) = .ok ()) (h2 : ∀ s, J (none, s) = K s) (l : List α) (s : σ) :
    (forIn l (none, s) f >>= J) = match steps step l s with
      | .error e => .error e
      | .ok none => .ok ()
      | .ok (some s) => K s := by
  induction l generalizing s with
  | nil => exact h2 s
  | cons a l ih =>
    rw [List.forIn_cons]
    unfold steps
    have hp := h a s
    revert hp
    rcases step a s with e | _ | s' <;> intro hp
    · rw [show f a (none, s) = _ from hp]; rfl
    · obtain ⟨s', hp⟩ := hp
      rw [hp]; exact h1 s'
    · rw [show f a (none, s) = _ from hp]; exact ih s'

/-! ## The specification's steps -/

/-- The trust anchors tried from a chain, in order: none is left when a path is valid. -/
def tryAll (time : DateTime) (ref : ReferenceId) (cur : Parsed) (chain : List Parsed) :
    List TrustAnchor → Search → Except Search (Option Search)
  | [], st => .ok (some st)
  | a :: l, st =>
    if anchoredBy a cur then
      if st.budget = 0 then .error st.stop
      else
        match run (tryPath bd a chain time ref) st.checks with
        | (.ok (), _) => .ok none
        | (.error e, left) => tryAll time ref cur chain l
            { st with budget := st.budget - 1, checks := left,
                      firstError := st.firstError <|> some e }
    else tryAll time ref cur chain l st

/-- The intermediates tried from a chain, in order. -/
def descend (rec : List Parsed → Search → Except Search Unit) (cur : Parsed)
    (chain : List Parsed) : List Parsed → Search → Except Search (Option Search)
  | [], st => .ok (some st)
  | i :: l, st =>
    if wanted chain cur i then
      if 65536 < st.nodes + 1 then .error { st with nodes := st.nodes + 1 }.stop
      else
        match rec (chain ++ [i]) { st with nodes := st.nodes + 1 } with
        | .ok () => .ok none
        | .error st' => if st'.stopped then .error st' else descend rec cur chain l st'
    else descend rec cur chain l st

/-- One trust anchor. -/
def tryOne (time : DateTime) (ref : ReferenceId) (cur : Parsed) (chain : List Parsed)
    (a : TrustAnchor) (st : Search) : Except Search (Option Search) :=
  if anchoredBy a cur then
    if st.budget = 0 then .error st.stop
    else
      match run (tryPath bd a chain time ref) st.checks with
      | (.ok (), _) => .ok none
      | (.error e, left) => .ok (some
          { st with budget := st.budget - 1, checks := left,
                    firstError := st.firstError <|> some e })
  else .ok (some st)

theorem tryAll_steps (time : DateTime) (ref : ReferenceId) (cur : Parsed) (chain : List Parsed)
    (l : List TrustAnchor) (st : Search) :
    tryAll time ref cur chain l st = steps (tryOne time ref cur chain) l st := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    unfold tryAll steps tryOne
    split
    · split
      · rfl
      · split
        · rfl
        · exact ih _
    · exact ih st

/-- One intermediate. -/
def descendOne (rec : List Parsed → Search → Except Search Unit) (cur : Parsed)
    (chain : List Parsed) (i : Parsed) (st : Search) : Except Search (Option Search) :=
  if wanted chain cur i then
    if 65536 < st.nodes + 1 then .error { st with nodes := st.nodes + 1 }.stop
    else
      match rec (chain ++ [i]) { st with nodes := st.nodes + 1 } with
      | .ok () => .ok none
      | .error st' => if st'.stopped then .error st' else .ok (some st')
  else .ok (some st)

theorem descend_steps (rec : List Parsed → Search → Except Search Unit) (cur : Parsed)
    (chain l : List Parsed) (st : Search) :
    descend rec cur chain l st = steps (descendOne rec cur chain) l st := by
  induction l generalizing st with
  | nil => rfl
  | cons a l ih =>
    unfold descend steps descendOne
    split
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact ih _
    · exact ih st

/-- The intermediates tried within the depth left. -/
def below (anchors : List TrustAnchor) (inters : List Parsed) (time : DateTime)
    (ref : ReferenceId) (cur : Parsed) (chain l : List Parsed) (st : Search) :
    Nat → Except Search (Option Search)
  | 0 => .ok (some st)
  | d + 1 => descend (search bd anchors inters time ref d) cur chain l st

theorem wanted_iff {chain : List Parsed} {cur i : Parsed} :
    (i.cert.tbs.subject.matchesUpTo bd.rdnAttributes cur.cert.tbs.issuer = true ∧
      (!(chain.any (·.cert.encoding == i.cert.encoding))) = true) ↔ wanted chain cur i = true := by
  unfold wanted issuedBy
  rw [Bool.and_eq_true]
  rfl

theorem search_eq (anchors : List TrustAnchor) (inters : List Parsed) (time : DateTime)
    (ref : ReferenceId) (d : Nat) {chain : List Parsed} {cur : Parsed}
    (hc : chain.getLast? = some cur) (st : Search) :
    search bd anchors inters time ref d chain st =
      match tryAll time ref cur chain anchors st with
      | .error st' => .error st'
      | .ok none => .ok ()
      | .ok (some st') =>
        match below anchors inters time ref cur chain inters st' d with
        | .error st' => .error st'
        | .ok none => .ok ()
        | .ok (some st') => .error st' := by
  unfold search
  simp only [hc]
  rw [tryAll_steps]
  refine (forIn_steps (step := tryOne time ref cur chain)
    (K := fun st' => match below anchors inters time ref cur chain inters st' d with
        | .error st' => .error st'
        | .ok none => .ok ()
        | .ok (some st') => .error st') ?_ (fun _ => rfl) ?_ anchors st).trans ?_
  · intro a st
    unfold tryOne anchoredBy
    simp only [show bd.rdnAttributes = some 16 from rfl]
    split
    · split
      · rfl
      · unfold run
        generalize StateT.run (ExceptT.run (tryPath bd a chain time ref)) st.checks = x
        rcases x with ⟨e | _, left⟩
        · rfl
        · exact ⟨_, rfl⟩
    · rfl
  · intro st
    cases d with
    | zero => rfl
    | succ d =>
      simp only [below]
      rw [descend_steps]
      refine (forIn_steps (step := descendOne (search bd anchors inters time ref d) cur chain)
        (K := fun st' => .error st') ?_ (fun _ => rfl) (fun _ => rfl) inters st).trans ?_
      intro i st
      unfold descendOne
      simp only [wanted_iff]
      split
      · simp only [show bd.searchNodes = some 65536 from rfl, Option.any_some, decide_eq_true_eq]
        split
        · rfl
        · rcases search bd anchors inters time ref d (chain ++ [i])
            { st with nodes := st.nodes + 1 } with st' | _
          · simp only
            split <;> rfl
          · exact ⟨_, rfl⟩
      · rfl
      · rcases steps (descendOne (search bd anchors inters time ref d) cur chain) inters st
          with e | _ | s <;> rfl
  · rcases steps (tryOne time ref cur chain) anchors st with e | _ | s <;> rfl

/-! ## When the specification's search stops -/

/-- A step that went on, or ended: only a spent bound stops the search. -/
def Stops (nodes : Nat) : Except Search (Option Search) → Prop
  | .error st => st.stopped = true
  | .ok none => True
  | .ok (some st) => st.stopped = false ∧ st.nodes = nodes

theorem tryAll_stops (time : DateTime) (ref : ReferenceId) (cur : Parsed) (chain : List Parsed) :
    ∀ (l : List TrustAnchor) (st : Search), st.stopped = false →
      Stops st.nodes (tryAll time ref cur chain l st)
  | [], st, h => ⟨h, rfl⟩
  | a :: l, st, h => by
    unfold tryAll
    split
    · split
      · rfl
      · split
        · trivial
        · exact tryAll_stops time ref cur chain l _ h
    · exact tryAll_stops time ref cur chain l st h

/-- As `Stops`, for a step that may count nodes. -/
def Halts : Except Search (Option Search) → Prop
  | .error st => st.stopped = true
  | .ok none => True
  | .ok (some st) => st.stopped = false

theorem descend_stops (rec : List Parsed → Search → Except Search Unit) (cur : Parsed)
    (chain : List Parsed) : ∀ (l : List Parsed) (st : Search), st.stopped = false →
      Halts (descend rec cur chain l st)
  | [], st, h => h
  | i :: l, st, h => by
    unfold descend
    split
    · split
      · rfl
      · split
        · trivial
        · rename_i st' _
          by_cases hs : st'.stopped = true
          · rw [ite_eq_left hs]; exact hs
          · rw [ite_eq_right hs]
            exact descend_stops rec cur chain l _ (Bool.eq_false_iff.mpr hs)
    · exact descend_stops rec cur chain l st h

theorem below_stops (anchors : List TrustAnchor) (inters : List Parsed) (time : DateTime)
    (ref : ReferenceId) (cur : Parsed) (chain l : List Parsed) (st : Search)
    (h : st.stopped = false) (d : Nat) :
    Halts (below anchors inters time ref cur chain l st d) := by
  cases d with
  | zero => exact h
  | succ d => exact descend_stops _ cur chain l st h

/-- A chain's search as a step of the search before it. -/
def visited : Except Search Unit → Except Search (Option Search)
  | .ok () => .ok none
  | .error st => if st.stopped then .error st else .ok (some st)

theorem visited_eq (anchors : List TrustAnchor) (inters : List Parsed) (time : DateTime)
    (ref : ReferenceId) (d : Nat) {chain : List Parsed} {cur : Parsed}
    (hc : chain.getLast? = some cur) (st : Search) (hst : st.stopped = false) :
    visited (search bd anchors inters time ref d chain st) =
      match tryAll time ref cur chain anchors st with
      | .error st' => .error st'
      | .ok none => .ok none
      | .ok (some st') => below anchors inters time ref cur chain inters st' d := by
  rw [search_eq anchors inters time ref d hc]
  have h1 := tryAll_stops time ref cur chain anchors st hst
  revert h1
  rcases tryAll time ref cur chain anchors st with st' | _ | st' <;> intro h1
  · exact ite_eq_left (show st'.stopped = true from h1)
  · rfl
  · have h1 : st'.stopped = false ∧ st'.nodes = st.nodes := h1
    have h2 := below_stops anchors inters time ref cur chain inters st' h1.1 d
    simp only
    revert h2
    rcases below anchors inters time ref cur chain inters st' d with st2 | _ | st2 <;> intro h2
    · exact ite_eq_left (show st2.stopped = true from h2)
    · rfl
    · exact ite_eq_right (by rw [show st2.stopped = false from h2]; simp)

theorem descend_cons (rec : List Parsed → Search → Except Search Unit) (cur i : Parsed)
    (chain l : List Parsed) (st : Search) (h : wanted chain cur i = true) :
    descend rec cur chain (i :: l) st =
      if 65536 < st.nodes + 1 then .error { st with nodes := st.nodes + 1 }.stop
      else match visited (rec (chain ++ [i]) { st with nodes := st.nodes + 1 }) with
        | .error st' => .error st'
        | .ok none => .ok none
        | .ok (some st') => descend rec cur chain l st' := by
  conv_lhs => unfold descend
  rw [ite_eq_left h]
  split
  · rfl
  · rcases rec (chain ++ [i]) { st with nodes := st.nodes + 1 } with st' | _
    · simp only [visited]
      by_cases hs : st'.stopped = true
      · simp only [hs, ite_true]
      · simp only [hs]; rfl
    · rfl

theorem descend_skip (rec : List Parsed → Search → Except Search Unit) (cur : Parsed)
    (chain all : List Parsed) (st : Search) : ∀ (n next j : Nat), j = next + n →
      (∀ (k : Nat) (q : Parsed), next ≤ k → k < j → all[k]? = some q →
        wanted chain cur q = false) →
      descend rec cur chain (all.drop next) st = descend rec cur chain (all.drop j) st
  | 0, next, j, hj, _ => by rw [hj, Nat.add_zero]
  | n + 1, next, j, hj, h => by
    rw [← descend_skip rec cur chain all st n (next + 1) j (by omega)
      (fun k q h1 h2 => h k q (by omega) h2)]
    by_cases hl : next < all.length
    · rw [List.drop_eq_getElem_cons hl]
      conv_lhs => unfold descend
      rw [h next _ (by omega) (by omega) (List.getElem?_eq_getElem hl)]
      simp
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]

theorem descend_none (rec : List Parsed → Search → Except Search Unit) (cur : Parsed)
    (chain all : List Parsed) (st : Search) (next : Nat)
    (h : ∀ (k : Nat) (q : Parsed), next ≤ k → all[k]? = some q → wanted chain cur q = false) :
    descend rec cur chain (all.drop next) st = .ok (some st) := by
  by_cases hl : next ≤ all.length
  · rw [descend_skip rec cur chain all st (all.length - next) next all.length (by omega)
      (fun k q h1 _ => h k q h1), List.drop_length]
    rfl
  · rw [List.drop_eq_nil_of_le (by omega)]; rfl

/-! ## The loop -/

/-- What the code may still spend is what the specification may. -/
structure LeftRel (l : path.Left) (st : Search) : Prop where
  paths : l.paths.val = st.budget
  checks : l.checks.val = st.checks
  first : l.first_error.map errE = st.firstError

/-- What trying the trust anchors from a chain owes. -/
def Outcome (x : path.Tried × path.Left) : Except Search (Option Search) → Prop
  | .ok none => x.1 = .Valid
  | .ok (some st) => x.1 = .None ∧ LeftRel x.2 st
  | .error st => x.1 = .Exhausted ∧ x.2.first_error.map errE = st.firstError

/-- `inst` tries the trust anchors as the specification does. -/
def TryOk {T : Type} (inst : path.TryAnchors T) (s : T) (all : List Parsed)
    (anchors : List TrustAnchor) (time : DateTime) (ref : ReferenceId) : Prop :=
  ∀ (c : path.Chain) (is : List Std.Usize) (ps : List Parsed) (cur : Parsed) (left : path.Left)
    (st : Search), ChainOk all c is ps → ps.getLast? = some cur → LeftRel left st →
    inst.try_anchors s c left ⦃ x => Outcome x (tryAll time ref cur ps anchors st) ⦄

theorem note_spec (l : path.Left) (e : error.Error) :
    path.Left.note l e ⦃ l' => l'.paths = l.paths ∧ l'.checks = l.checks ∧
      l'.first_error.map errE = (l.first_error.map errE <|> some (errE e)) ⦄ := by
  unfold path.Left.note
  cases h : l.first_error with
  | none => simp [core.option.Option.is_none, h]
  | some e' => simp [core.option.Option.is_none, h]

section
variable {T : Type} (inst : path.TryAnchors T) (s : T) (g : path.Graph)

theorem loop_on {p : path.Position} (h : path.Position.goes_on p = ok true) :
    path.search_loop inst s g p =
      (path.Position.step inst p s g >>= fun q => path.search_loop inst s g q) := by
  conv_lhs => unfold path.search_loop; rw [loop.eq_1]
  simp only [path.search_loop.body, h, bind_ok, ite_true]
  cases path.Position.step inst p s g using Result.cases <;> simp <;> rfl

theorem loop_off {p : path.Position} (h : path.Position.goes_on p = ok false) :
    path.search_loop inst s g p = ok p := by
  unfold path.search_loop; rw [loop.eq_1]
  simp only [path.search_loop.body, h, bind_ok, Bool.false_eq_true, ite_false]

/-- What the loop owes from a position where the specification's search gives the third argument. -/
def Meets (all : List Parsed) (c : path.Chain) (is : List Std.Usize) (ps : List Parsed)
    (Q : path.Position → Prop) : Except Search (Option Search) → Prop
  | .ok none => ∀ p : path.Position, p.tried = .Valid → Q p
  | .error st => ∀ p : path.Position, p.tried = .Exhausted →
      p.left.first_error.map errE = st.firstError → Q p
  | .ok (some st) => ∀ (c' : path.Chain) (nodes : Std.Usize) (left : path.Left),
      ChainOk all c' is.dropLast ps.dropLast →
      (∀ k < is.length - 1, c'.frames.val[k]? = c.frames.val[k]?) → LeftRel left st →
      nodes.val = st.nodes → st.nodes ≤ 65536 →
      path.search_loop inst s g ⟨c', .None, nodes, left⟩ ⦃ Q ⦄

theorem off_spec {p : path.Position} {Q : path.Position → Prop}
    (h : p.tried = .Valid ∨ p.tried = .Exhausted) (hq : Q p) :
    path.search_loop inst s g p ⦃ Q ⦄ := by
  rw [loop_off inst s g (by unfold path.Position.goes_on; rcases h with h | h <;> rw [h])]
  simpa only [WP.spec_ok] using hq

variable (all : List Parsed) (anchors : List TrustAnchor) (time : DateTime) (ref : ReferenceId)

def Below (d : Nat) : Prop :=
  ∀ (c : path.Chain) (is : List Std.Usize) (ps : List Parsed) (cur : Parsed) (nodes : Std.Usize)
    (left : path.Left) (st : Search) (Q : path.Position → Prop) (next : Nat),
    is.length + d = 7 → is ≠ [] → ChainOk all c is ps → ps.getLast? = some cur →
    NextAt c (is.length - 1) next → 1 ≤ next → LeftRel left st → st.stopped = false →
    nodes.val = st.nodes → st.nodes ≤ 65536 →
    Meets inst s g all c is ps Q
      (below anchors (all.drop 1) time ref cur ps (all.drop next) st d) →
    path.search_loop inst s g ⟨c, .None, nodes, left⟩ ⦃ Q ⦄

def Visit (d : Nat) : Prop :=
  ∀ (c : path.Chain) (is : List Std.Usize) (ps : List Parsed) (cur : Parsed) (nodes : Std.Usize)
    (left : path.Left) (st : Search) (Q : path.Position → Prop),
    is.length + d = 7 → is ≠ [] → ChainOk all c is ps → ps.getLast? = some cur →
    NextAt c (is.length - 1) 1 → LeftRel left st → st.stopped = false →
    nodes.val = st.nodes → st.nodes ≤ 65536 →
    Meets inst s g all c is ps Q
      (visited (search bd anchors (all.drop 1) time ref d ps st)) →
    path.Position.try_last inst ⟨c, .None, nodes, left⟩ s g ⦃ p =>
      path.search_loop inst s g p ⦃ Q ⦄ ⦄

variable {inst s g all anchors time ref}

theorem max_nodes : path.MAX_SEARCH_NODES = ok 65536#usize := by
  have h : path.MAX_SEARCH_NODES ⦃ z => z.val = 65536 ⦄ := by
    unfold path.MAX_SEARCH_NODES
    have hs : 2 ^ 16 < Usize.size := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
    refine WP.spec_mono (Usize.ShiftLeft_IScalar_spec 1#usize 16#i32 (by simp) (by
      have : UScalarTy.Usize.numBits = System.Platform.numBits := rfl
      rcases System.Platform.numBits_eq with h | h <;> simp [h])) ?_
    rintro z ⟨hz, -⟩
    rw [hz, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simpa using hs)]
    simp
  obtain ⟨z, h1, h2⟩ := spec_returns h
  rw [h1, show z = 65536#usize from UScalar.eq_of_val_eq h2]

theorem below_of (hg : GraphOk g all anchors) (d : Nat)
    (hv : ∀ d', d = d' + 1 → Visit inst s g all anchors time ref d') :
    Below inst s g all anchors time ref d := by
  intro c is ps cur nodes left st Q next
  induction hm : all.length - next using Nat.strong_induction_on
    generalizing c nodes left st next with
  | _ m ih =>
  intro hd hne hc hcur hn h1 hl hst hnodes hmax hQ
  have hpos := List.length_pos_iff.mpr hne
  have hpl : ps ≠ [] := by rintro rfl; cases hcur
  have hlen := hc.len
  rw [loop_on inst s g (by
    unfold path.Position.goes_on
    exact congrArg ok (decide_eq_true (by scalar_tac)))]
  refine WP.spec_bind (Pₘ := fun p => path.search_loop inst s g p ⦃ Q ⦄) ?_ (fun p hp => hp)
  unfold path.Position.step
  refine WP.spec_bind (next_issuer_spec hg hc hne hcur hn h1) ?_
  rintro ⟨o, c1⟩ hx
  cases o with
  | none =>
    simp only at hx ⊢
    obtain ⟨rfl, hx⟩ := hx
    have hb : below anchors (all.drop 1) time ref cur ps (all.drop next) st d = .ok (some st) := by
      cases d with
      | zero => rfl
      | succ d =>
        rcases hx with hx | hx
        · omega
        · exact descend_none _ cur ps all st next hx
    rw [hb] at hQ
    refine WP.spec_bind (chain_pop_spec hg hc hne) ?_
    rintro c2 ⟨h2, h3⟩
    simp only [WP.spec_ok]
    exact hQ c2 nodes left h2 h3 hl hnodes hmax
  | some j =>
    simp only at hx ⊢
    obtain ⟨hlt, hj1, ⟨q, hq, hw⟩, hskip, hc1, hn1, hf1⟩ := hx
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hjl := (List.getElem?_eq_some_iff.mp hq).1
    have hb : below anchors (all.drop 1) time ref cur ps (all.drop next) st (d + 1) =
        descend (search bd anchors (all.drop 1) time ref d) cur ps
          (q :: all.drop (j.val + 1)) st := by
      change descend _ cur ps (all.drop next) st = _
      rw [descend_skip _ cur ps all st (j.val - next) next j.val (by omega) hskip,
        List.drop_eq_getElem_cons hjl, (List.getElem?_eq_some_iff.mp hq).2]
    rw [hb, descend_cons _ _ _ _ _ _ hw] at hQ
    refine WP.spec_bind (usize_succ (n := 65537#usize) (by simp; omega)) ?_
    intro i hi
    simp only [max_nodes, bind_ok]
    by_cases hov : 65536 < st.nodes + 1
    · rw [ite_eq_left hov] at hQ
      rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (note_spec left .PathBudget) ?_
      rintro l ⟨-, -, h3⟩
      simp only [WP.spec_ok]
      refine off_spec inst s g (Or.inr rfl) (hQ _ rfl ?_)
      simp only [Search.stop, h3, hl.first]
      rfl
    · rw [ite_eq_right hov] at hQ
      rw [ite_eq_right (by scalar_tac)]
      have hun : ps.any (·.cert.encoding == q.cert.encoding) = false := by
        unfold wanted at hw
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hw
        exact hw.2
      refine WP.spec_bind (chain_push_spec hg hc1 hne hlt j hq hun) ?_
      rintro c2 ⟨h2, h3, h4⟩
      refine hv d rfl c2 (is ++ [j]) (ps ++ [q]) q i left { st with nodes := st.nodes + 1 } Q
        (by simp; omega) (by simp) h2 (by simp) (by simpa using h3) ⟨hl.paths, hl.checks, hl.first⟩
        hst (by simp only; omega) (by simp only; omega) ?_
      revert hQ
      rcases hvv : visited (search bd anchors (all.drop 1) time ref d (ps ++ [q])
        { st with nodes := st.nodes + 1 }) with st' | _ | st'
      · exact fun h => h
      · exact fun h => h
      · intro hQ c3 nodes3 left3 h5 h6 h7 h8 h9
        simp only [List.dropLast_concat] at h5
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel] at h6
        have hst' : st'.stopped = false := by
          revert hvv
          generalize search bd anchors (all.drop 1) time ref d (ps ++ [q])
            { st with nodes := st.nodes + 1 } = r
          rcases r with e | _
          · simp only [visited]
            split
            · intro h; cases h
            · intro h; cases h; simp_all
          · intro h; cases h
        obtain ⟨f, hf2, hf3⟩ := hn1
        refine ih (all.length - (j.val + 1)) (by omega) c3 nodes3 left3 st' (j.val + 1) rfl hd hne h5
          hcur ⟨f, ?_, hf3⟩ (by omega) h7 hst' h8 h9 ?_
        · rw [h6 _ (by omega), h4 _ (by omega)]; exact hf2
        · simp only at hQ
          change Meets inst s g all c3 is ps Q (descend _ cur ps (all.drop (j.val + 1)) st')
          revert hQ
          rcases descend (search bd anchors (all.drop 1) time ref d) cur ps
            (all.drop (j.val + 1)) st' with e | _ | e
          · exact fun h => h
          · exact fun h => h
          · intro hQ c4 nodes4 left4 g1 g2 g3 g4 g5
            refine hQ c4 nodes4 left4 g1 (fun k hk => ?_) g3 g4 g5
            rw [g2 k hk, h6 k (by omega), h4 k (by omega), hf1 k hk]

theorem visit_of (hg : GraphOk g all anchors) (ht : TryOk inst s all anchors time ref) (d : Nat)
    (hb : Below inst s g all anchors time ref d) : Visit inst s g all anchors time ref d := by
  intro c is ps cur nodes left st Q hd hne hc hcur hn hl hst hnodes hmax hQ
  have hpos := List.length_pos_iff.mpr hne
  have hlen := hc.len
  rw [visited_eq anchors _ time ref d hcur st hst] at hQ
  have hstop := tryAll_stops time ref cur ps anchors st hst
  unfold path.Position.try_last
  step as ⟨last, hlast⟩
  have hlast : last.val = is.length - 1 := by omega
  obtain ⟨i, hi⟩ : ∃ i, is[is.length - 1]? = some i := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨f, hf1, hf2⟩ := hc.certs _ _ hi
  have hic := hc.last hcur hi
  rw [array_get (by rw [hlast]; exact hf1)]
  simp only [bind_ok]
  rw [hf2, array_get (hg.node _ _ hic).anchored]
  simp only [bind_ok]
  have go : ∀ left' st', LeftRel left' st' → Stops st.nodes (.ok (some st')) →
      Meets inst s g all c is ps Q
        (below anchors (all.drop 1) time ref cur ps (all.drop 1) st' d) →
      path.search_loop inst s g ⟨c, .None, nodes, left'⟩ ⦃ Q ⦄ := by
    intro left' st' h1 h2 h3
    exact hb c is ps cur nodes left' st' Q 1 hd hne hc hcur hn (Nat.le_refl 1) h1 h2.1
      (by rw [h2.2]; exact hnodes) (by rw [h2.2]; exact hmax) h3
  by_cases ha : anchors.any (anchoredBy · cur) = true
  · rw [ite_eq_left ha]
    refine WP.spec_bind (ht c is ps cur left st hc hcur hl) ?_
    rintro ⟨t, l⟩ ho
    change (ok _ : Result path.Position) ⦃ _ ⦄
    simp only [WP.spec_ok]
    revert hQ hstop ho
    rcases tryAll time ref cur ps anchors st with st' | _ | st'
    · rintro hQ - ⟨rfl, h⟩
      exact off_spec inst s g (Or.inr rfl) (hQ _ rfl h)
    · rintro hQ - h
      exact off_spec inst s g (Or.inl h) (hQ _ h)
    · rintro hQ hstop ⟨h1, h2⟩
      simp only at h1 h2
      subst h1
      exact go l st' h2 hstop hQ
  · rw [ite_eq_right ha]
    simp only [WP.spec_ok]
    have hnone : tryAll time ref cur ps anchors st = .ok (some st) := by
      clear ht hb go hstop hQ hg
      induction anchors with
      | nil => rfl
      | cons a l ih =>
        simp only [List.any_cons, Bool.or_eq_true, not_or] at ha
        unfold tryAll
        rw [ite_eq_right ha.1]
        exact ih ha.2
    rw [hnone] at hQ
    exact go left st hl ⟨hst, rfl⟩ hQ

theorem visits (hg : GraphOk g all anchors) (ht : TryOk inst s all anchors time ref) :
    ∀ d, Visit inst s g all anchors time ref d
  | 0 => visit_of hg ht 0 (below_of hg 0 fun _ h => by cases h)
  | d + 1 => visit_of hg ht (d + 1) (below_of hg (d + 1) fun d' h => by
      obtain rfl : d = d' := by omega
      exact visits hg ht d)

/-- **The search is the specification's** (RFC 4158, under the profile's bounds). -/
theorem search_spec (hg : GraphOk g all anchors) (ht : TryOk inst s all anchors time ref)
    {ee : Parsed} (hee : all[0]? = some ee) :
    path.search inst s g ⦃ x => Match (fun _ _ => True) x
      (match search bd anchors (all.drop 1) time ref 6 [ee] ⟨32, none, 1, 250000, false⟩ with
        | .ok () => .ok ()
        | .error st => .error (st.firstError.getD .unknownIssuer)) ⦄ := by
  unfold path.search path.Position.new
  obtain ⟨c, hc, hc1, hc2⟩ := spec_returns (chain_new_spec hee)
  rw [hc]
  simp only [bind_ok]
  set Q : path.Position → Prop := fun p => path.Position.result p ⦃ x => Match (fun _ _ => True) x
      (match search bd anchors (all.drop 1) time ref 6 [ee] ⟨32, none, 1, 250000, false⟩ with
        | .ok () => .ok ()
        | .error st => .error (st.firstError.getD .unknownIssuer)) ⦄ with hQ
  have hres : ∀ (p : path.Position) (st : Search), p.tried ≠ .Valid →
      p.left.first_error.map errE = st.firstError →
      search bd anchors (all.drop 1) time ref 6 [ee] ⟨32, none, 1, 250000, false⟩ = .error st →
      Q p := by
    intro p st h1 h2 h3
    rw [hQ]
    simp only [h3, ← h2]
    unfold path.Position.result
    cases ht : p.tried with
    | Valid => exact absurd ht h1
    | None => cases p.left.first_error <;> simp [errE]
    | Exhausted => cases p.left.first_error <;> simp [errE]
  refine WP.spec_bind (visits hg ht 6 c [0#usize] [ee] ee 1#usize _
    ⟨32, none, 1, 250000, false⟩ Q rfl (by simp) hc1 rfl hc2
    ⟨by simp [path.MAX_CANDIDATE_PATHS], by simp [path.MAX_NAME_CONSTRAINT_CHECKS], rfl⟩ rfl rfl
    (by simp) ?_) ?_
  · rcases hs : search bd anchors (all.drop 1) time ref 6 [ee] ⟨32, none, 1, 250000, false⟩
      with st | _
    · simp only [visited]
      split
      · intro p h1 h2
        exact hres p st (by rw [h1]; simp) h2 hs
      · intro c' nodes left h1 h2 h3 h4 h5
        have h0 : c'.len.val = 0 := h1.len
        rw [loop_off inst s g (by
          unfold path.Position.goes_on
          exact congrArg ok (decide_eq_false (by scalar_tac)))]
        simp only [WP.spec_ok]
        exact hres _ st (by simp) h3.first hs
    · intro p h1
      rw [hQ]
      simp only [hs]
      unfold path.Position.result
      simp [h1]
  · intro p hp
    exact WP.spec_bind hp fun q hq => hq

end

end X509Verify
