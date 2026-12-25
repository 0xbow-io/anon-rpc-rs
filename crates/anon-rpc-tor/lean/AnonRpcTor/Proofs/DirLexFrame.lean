/-
What the dir lexer keeps: every `Lexer` a parse step returns has the text it was given, and every
`str` it hands out is an infix of that text. Partial correctness (`OkSpec`): a property of what a
computation returns when it returns.
-/
import AnonRpcTor.Proofs.DirParse

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Dir

theorem okSpec_ok {α : Type} {x : α} {p : α → Prop} (h : p x) : OkSpec (ok x) p :=
  (okSpec_iff _ _).mpr (fun a ha => by rw [ok.injEq] at ha; exact ha ▸ h)

theorem okSpec_fail {α : Type} {e : Error} {p : α → Prop} : OkSpec (fail e) p :=
  (okSpec_iff _ _).mpr (fun a ha => by simp at ha)

theorem okSpec_any {α : Type} (m : Result α) : OkSpec m (fun _ => True) :=
  (okSpec_iff _ _).mpr (fun _ _ => trivial)

theorem okSpec_of_eq {α : Type} {m : Result α} {p : α → Prop} {a : α} (h : OkSpec m p)
    (hm : m = ok a) : p a := (okSpec_iff _ _).mp h a hm

theorem okSpec_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : OkSpec m p :=
  (okSpec_iff _ _).mpr (fun _ hm => spec_of_eq h hm)

theorem okSpec_mono {α : Type} {m : Result α} {p q : α → Prop} (h : OkSpec m p)
    (hpq : ∀ a, p a → q a) : OkSpec m q :=
  (okSpec_iff _ _).mpr (fun a hm => hpq a (okSpec_of_eq h hm))


/-! ## The text a lexer keeps -/

theorem okSpec_eq {α : Type} (m : Result α) : OkSpec m (fun a => m = ok a) :=
  (okSpec_iff _ _).mpr (fun _ h => h)

@[simp] theorem from_residual_same {T E : Type} (r : core.result.Result Never E)
    (x : core.result.Result T E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) r = ok x ↔ ∃ e, r = .Err e ∧ x = .Err e := by
  cases r with
  | Ok n => cases n
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, eq_comm]

@[simp] theorem from_residual_ok {T E : Type} (r : core.result.Result Never E) (v : T) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) r = ok (.Ok v) ↔ False := by
  simp [from_residual_same]

/-- A `?` that returns early returns the error. -/
theorem okSpec_from_residual {T E : Type} (r : core.result.Result Never E)
    {p : core.result.Result T E → Prop} (h : ∀ e, p (.Err e)) :
    OkSpec (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) r) p := by
  cases r with
  | Ok n => cases n
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    exact okSpec_ok (h e)

@[simp] theorem branch_continue {T E : Type} (r : core.result.Result T E) (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v) ↔ r = .Ok v := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch]


/-- `?` continues with the value of an `Ok`. -/
theorem branch_ok {T E : Type} (r : core.result.Result T E) :
    OkSpec (core.result.Result.Insts.CoreOpsTry.branch r)
      (fun cf => ∀ v, cf = .Continue v → r = .Ok v) := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch] <;> exact okSpec_ok (by simp)


theorem seek_frame (l : dir.lex.Lexer) (p : Std.Usize) :
    OkSpec (dir.lex.Lexer.seek l p) (fun l' => l'.text = l.text) := by
  unfold dir.lex.Lexer.seek
  exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok rfl)

open Lean Elab Tactic Meta in
/-- Takes apart the latest pair-typed local that the goal mentions, so a `let (a, b) := p` on it
reduces. -/
elab "unpair" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    for d in (← getLCtx).decls.toList.reverse do
      if let some d := d then
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``Prod 2 && t.containsFVar d.fvarId then
          let gs ← g.cases d.fvarId
          replaceMainGoal (gs.toList.map (·.mvarId))
          return
    throwError "unpair: no pair to take apart"

open Lean Elab Tactic Meta in
/-- Cases the latest `core.result.Result`-typed local that the goal mentions. -/
elab "unres" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    for d in (← getLCtx).decls.toList.reverse do
      if let some d := d then
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.isAppOfArity ``core.result.Result 2 && t.containsFVar d.fvarId then
          let gs ← g.cases d.fvarId
          replaceMainGoal (gs.toList.map (·.mvarId))
          return
    throwError "unres: nothing to take apart"

/-- Closes what a return must satisfy from the hypotheses. -/
macro "okfin" : tactic => `(tactic| first
  | (rintro _ ⟨⟩; assumption)
  | (rintro _ ⟨⟩; simp; done)
  | (simp only [true_and]; done)
  | (intros; simp_all [branch_continue, from_residual_ok]; done)
  | (simp only [true_and]; intros; simp_all [branch_continue, from_residual_ok]; done))

/-- `okgo` walks a computation: it binds each lexer step with its frame lemma and every other step
with `okSpec_eq`, splits on matches and conditions, takes apart pairs and `Result`s, and closes
returns from the hypotheses. `okgo [h, …]` binds with the lemmas `h` first. -/
syntax "okgo" (" [" term,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| okgo) => `(tactic| okgo [])
  | `(tactic| okgo [$hs,*]) => do
    let mut ext ← `(tactic| fail "okgo: no extra lemma applies")
    for h in hs.getElems.reverse do
      ext ← `(tactic| first
        | (with_reducible refine okSpec_bind $h ?_; intro _ _)
        | $ext:tactic)
    `(tactic| repeat' (first
  | with_reducible exact okSpec_fail
  | (with_reducible refine okSpec_ok ?_; okfin)
  | (refine okSpec_from_residual _ ?_; intro _; simp; done)
  | $ext:tactic
  | (with_reducible refine okSpec_bind (seek_frame _ _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (take_line_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (object_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (next_item_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (cnext_item_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (branch_ok _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (section_text _ _ _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (router_status_frame _ _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (authority_entry_frame _ _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (parse_header_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (authority_section_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (routers_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (footer_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (signatures_frame _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (hrep _ _ _) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (hitem _ _ (by assumption)) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (hentry _ _ (by assumption)) ?_; intro _ _)
  | (with_reducible refine okSpec_bind (section_frame _ _ hsec _ _ (by assumption)) ?_; intro _ _)
  | (unpair; simp only at *)
  | (unpair)
  | (dsimp only)
  | split
  | (refine okSpec_bind (seek_frame _ _) ?_; intro _ _)
  | (refine okSpec_bind (take_line_frame _) ?_; intro _ _)
  | (refine okSpec_bind (object_frame _) ?_; intro _ _)
  | (refine okSpec_bind (next_item_frame _) ?_; intro _ _)
  | (refine okSpec_bind (cnext_item_frame _) ?_; intro _ _)
  | (refine okSpec_bind (section_text _ _ _) ?_; intro _ _)
  | (refine okSpec_bind (router_status_frame _ _) ?_; intro _ _)
  | (refine okSpec_bind (authority_entry_frame _ _) ?_; intro _ _)
  | (refine okSpec_bind (parse_header_frame _) ?_; intro _ _)
  | (refine okSpec_bind (authority_section_frame _) ?_; intro _ _)
  | (refine okSpec_bind (routers_frame _) ?_; intro _ _)
  | (refine okSpec_bind (footer_frame _) ?_; intro _ _)
  | (refine okSpec_bind (signatures_frame _) ?_; intro _ _)
  | (refine okSpec_bind (okSpec_eq _) ?_; intro _ _)
  | (unres; try simp only at *)
  | (refine okSpec_ok ?_; okfin)))

theorem take_line_frame (l : dir.lex.Lexer) :
    OkSpec (dir.lex.Lexer.take_line l) (fun x => x.2.text = l.text) := by
  unfold dir.lex.Lexer.take_line
  okgo

theorem object_frame (l : dir.lex.Lexer) :
    OkSpec (dir.lex.Lexer.object l) (fun x => x.2.text = l.text) := by
  unfold dir.lex.Lexer.object
  okgo

theorem next_item_frame (l : dir.lex.Lexer) :
    OkSpec (dir.lex.Lexer.next_item l) (fun x => x.2.text = l.text) := by
  unfold dir.lex.Lexer.next_item
  okgo

theorem cnext_item_frame (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.next_item l) (fun x => x.2.text = l.text) := by
  unfold dir.consensus.next_item
  okgo


theorem section_step_frame {S : Type} (inst : dir.lex.Section S) (P : S → Prop)
    (hitem : ∀ s i, P s → OkSpec (inst.item s i) (fun x => P x.2))
    (l : dir.lex.Lexer) (s : S) (hs : P s) :
    OkSpec (dir.lex.section_step inst l s) (fun x => x.2.1.text = l.text ∧ P x.2.2) := by
  unfold dir.lex.section_step
  okgo

/-- `section` keeps the lexer's text and every invariant of the section its items keep. -/
theorem section_frame {S : Type} (inst : dir.lex.Section S) (P : S → Prop)
    (hitem : ∀ s i, P s → OkSpec (inst.item s i) (fun x => P x.2))
    (l : dir.lex.Lexer) (s : S) (hs : P s) :
    OkSpec (dir.lex.section inst l s) (fun x => x.2.1.text = l.text ∧ P x.2.2) := by
  unfold dir.lex.section dir.lex.section_loop
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  obtain ⟨⟨t, i, i1, s1, o⟩, hl, h⟩ := bind_eq_ok hx
  change ok (o, ({ text := t, position := i, line_end := i1 } : dir.lex.Lexer), s1) = ok x at h
  rw [ok.injEq] at h
  subst h
  refine loop_partial
    (fun (x : dir.lex.Lexer × S × core.result.Result Unit dir.ParseError × Bool) =>
      x.1.text = l.text ∧ P x.2.1)
    (fun (y : Str × Std.Usize × Std.Usize × S × core.result.Result Unit dir.ParseError) =>
      y.1 = l.text ∧ P y.2.2.2.1) _ ?_ _ ⟨rfl, hs⟩ _ hl
  rintro ⟨lx, sx, ox, opx⟩ ⟨hx1, hx2⟩ r' hr'
  unfold dir.lex.section_loop.body at hr'
  cases opx with
  | false => simp at hr'; subst hr'; exact ⟨hx1, hx2⟩
  | true =>
    simp only [ite_true] at hr'
    obtain ⟨⟨r3, l3, s3⟩, h3, hr'⟩ := bind_eq_ok hr'
    obtain ⟨e3, p3⟩ := okSpec_of_eq (section_step_frame inst P hitem lx sx hx2) h3
    simp only at e3 p3
    cases r3 with
    | Ok b =>
      cases b <;> simp at hr' <;> subst hr' <;> exact ⟨e3.trans hx1, p3⟩
    | Err e => simp at hr'; subst hr'; exact ⟨e3.trans hx1, p3⟩

theorem repeated_step_frame {R : Type} (inst : dir.lex.Repeated R) (P : R → Prop)
    (hentry : ∀ r l, P r → OkSpec (inst.entry r l)
      (fun x => P x.2 ∧ ∀ l', x.1 = .Ok l' → l'.text = l.text))
    (l : dir.lex.Lexer) (kw : Str) (s : R) (hs : P s) :
    OkSpec (dir.lex.repeated_step inst l kw s) (fun x => x.2.1.text = l.text ∧ P x.2.2) := by
  unfold dir.lex.repeated_step
  okgo

theorem repeated_frame {R : Type} (inst : dir.lex.Repeated R) (P : R → Prop)
    (hentry : ∀ r l, P r → OkSpec (inst.entry r l)
      (fun x => P x.2 ∧ ∀ l', x.1 = .Ok l' → l'.text = l.text))
    (l : dir.lex.Lexer) (kw : Str) (s : R) (hs : P s) :
    OkSpec (dir.lex.repeated inst l kw s) (fun x => x.2.1.text = l.text ∧ P x.2.2) := by
  unfold dir.lex.repeated dir.lex.repeated_loop
  refine (okSpec_iff _ _).mpr ?_
  intro x hx
  obtain ⟨⟨t, i, i1, s1, o⟩, hl, h⟩ := bind_eq_ok hx
  change ok (o, ({ text := t, position := i, line_end := i1 } : dir.lex.Lexer), s1) = ok x at h
  rw [ok.injEq] at h
  subst h
  refine loop_partial
    (fun (x : dir.lex.Lexer × R × core.result.Result Unit dir.ParseError × Bool) =>
      x.1.text = l.text ∧ P x.2.1)
    (fun (y : Str × Std.Usize × Std.Usize × R × core.result.Result Unit dir.ParseError) =>
      y.1 = l.text ∧ P y.2.2.2.1) _ ?_ _ ⟨rfl, hs⟩ _ hl
  rintro ⟨lx, sx, ox, opx⟩ ⟨hx1, hx2⟩ r' hr'
  unfold dir.lex.repeated_loop.body at hr'
  cases opx with
  | false => simp at hr'; subst hr'; exact ⟨hx1, hx2⟩
  | true =>
    simp only [ite_true] at hr'
    obtain ⟨⟨r3, l3, s3⟩, h3, hr'⟩ := bind_eq_ok hr'
    obtain ⟨e3, p3⟩ := okSpec_of_eq (repeated_step_frame inst P hentry lx kw sx hx2) h3
    simp only at e3 p3
    cases r3 with
    | Ok b =>
      cases b <;> simp at hr' <;> subst hr' <;> exact ⟨e3.trans hx1, p3⟩
    | Err e => simp at hr'; subst hr'; exact ⟨e3.trans hx1, p3⟩


theorem section_text {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S) :
    OkSpec (dir.lex.section inst l s) (fun x => x.2.1.text = l.text) :=
  okSpec_mono (section_frame inst (fun _ => True) (fun _ _ _ => okSpec_mono (okSpec_any _)
    (fun _ _ => trivial)) l s trivial) (fun _ h => h.1)

theorem router_status_frame (l : dir.lex.Lexer) (sc : dir.consensus.RouterScan) :
    OkSpec (dir.consensus.router_status l sc) (fun x => x.2.1.text = l.text) := by
  unfold dir.consensus.router_status
  okgo

theorem authority_entry_frame (l : dir.lex.Lexer) (i : dir.lex.Item) :
    OkSpec (dir.consensus.authority_entry l i) (fun x => x.2.text = l.text) := by
  unfold dir.consensus.authority_entry
  okgo


theorem auth_entry_frame (r : dir.consensus.AuthoritySection) (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.AuthoritySection.Insts.Anon_rpc_torDirLexRepeated.entry r l)
      (fun x => True ∧ ∀ l', x.1 = .Ok l' → l'.text = l.text) := by
  unfold dir.consensus.AuthoritySection.Insts.Anon_rpc_torDirLexRepeated.entry
  okgo

theorem routers_entry_frame (r : dir.consensus.Routers) (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.Routers.Insts.Anon_rpc_torDirLexRepeated.entry r l)
      (fun x => True ∧ ∀ l', x.1 = .Ok l' → l'.text = l.text) := by
  unfold dir.consensus.Routers.Insts.Anon_rpc_torDirLexRepeated.entry
  okgo

theorem parse_header_frame (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.parse_header l) (fun x => x.2.text = l.text) := by
  unfold dir.consensus.parse_header
  okgo

theorem authority_section_frame (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.authority_section l) (fun x => x.2.text = l.text) := by
  unfold dir.consensus.authority_section
  refine okSpec_bind (repeated_frame dir.consensus.AuthoritySection.Insts.Anon_rpc_torDirLexRepeated (fun _ => True) (fun r l _ => auth_entry_frame r l)
    _ _ _ trivial) ?_
  intro _ _
  okgo

theorem routers_frame (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.routers l) (fun x => x.2.text = l.text) := by
  have hrep := fun l kw s => repeated_frame dir.consensus.Routers.Insts.Anon_rpc_torDirLexRepeated (fun _ => True)
    (fun r l _ => routers_entry_frame r l) l kw s trivial
  unfold dir.consensus.routers
  okgo

theorem footer_frame (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.footer l) (fun x => x.2.text = l.text) := by
  unfold dir.consensus.footer
  okgo

theorem signatures_frame (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.signatures l) (fun x => x.2.text = l.text) := by
  unfold dir.consensus.signatures
  okgo

theorem parse_document_frame (l : dir.lex.Lexer) :
    OkSpec (dir.consensus.parse_document l) (fun x => x.2.text = l.text) := by
  unfold dir.consensus.parse_document
  okgo

end AnonRpcTor.Proofs.Dir
