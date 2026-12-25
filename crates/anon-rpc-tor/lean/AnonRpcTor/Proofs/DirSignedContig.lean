/-
The consensus's signed text meets its first signature (dir-spec section 3.4.1,
`directory-signature`: the hash runs from the initial `network-status-version` item "through
the space after directory-signature"). `parse_document` reads every item up to the first
`directory-signature` before it takes the signed text, so the signed text and the first
signature's `keyword_and_separator` are together one prefix of the document, which ends at that
signature's keyword and the octet after it.
-/
import AnonRpcTor.Proofs.DirSignedPrefix
import AnonRpcTor.Proofs.DirCertDigest

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer

/-- A section's pass either changes nothing and does not go on, or reads the item at the lexer's
line, whose keyword the section does not stop at, and hands it to `item`. -/
theorem section_step_item {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S)
    (r : core.result.Result Bool dir.ParseError) (l' : dir.lex.Lexer) (s' : S)
    (h : dir.lex.section_step inst l s = ok (r, l', s')) :
    (r ≠ .Ok true ∧ s' = s) ∨
    ∃ kw i r2 l1, dir.lex.Lexer.peek_keyword l = ok (.Ok (some kw)) ∧
      inst.stops_at s kw = ok false ∧ dir.lex.Lexer.next_item l = ok (.Ok (some i), l1) ∧
      inst.item s i = ok (r2, s') ∧ (∀ e, r2 = .Err e → r = .Err e) := by
  unfold dir.lex.section_step at h
  obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact .inl ⟨by simp, rfl⟩
  | Ok kw =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  cases kw with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact .inl ⟨by simp, rfl⟩
  | some kw =>
  simp only at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [ite_true, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact .inl ⟨by simp, rfl⟩
  | false =>
  simp only [Bool.false_eq_true, ite_false] at h
  obtain ⟨⟨r1, l1⟩, hl1, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact .inl ⟨by simp, rfl⟩
  | Ok it =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  cases it with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact .inl ⟨by simp, rfl⟩
  | some it =>
  simp only at h
  obtain ⟨⟨r2, s2⟩, hr2, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  refine .inr ⟨kw, it, r2, l1, hr0, hb, hl1, ?_⟩
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨hr2, fun e' he' => by cases he'; rfl⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨hr2, fun e' he' => by cases he'⟩

/-- A section's pass that returns `Ok false` changes nothing, and the section stops there. -/
theorem section_step_false {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S)
    (l1 : dir.lex.Lexer) (s1 : S) (h : dir.lex.section_step inst l s = ok (.Ok false, l1, s1)) :
    l1 = l ∧ s1 = s ∧ Stops inst l s := by
  unfold dir.lex.section_step at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp only at h
    rcases v with _ | k
    · simp only [ok.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.1.symm, h.2.2.symm, .inl hr⟩
    · obtain ⟨b, hb, h⟩ := bind_eq_ok h
      cases b
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨r1, l2⟩, _, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
        rcases r1 with v1 | e1
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
          subst hcf1
          simp only at h
          rcases v1 with _ | i
          · simp at h
          · obtain ⟨⟨r2, s2⟩, _, h⟩ := bind_eq_ok h
            simp only [Aeneas.Std.uncurry_apply_pair] at h
            obtain ⟨cf2, hcf2, h⟩ := bind_eq_ok h
            rcases r2 with v2 | e2
            · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
              subst hcf2; simp at h
            · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf2
              subst hcf2
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1
          subst hcf1
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      · simp only [if_true, ok.injEq, Prod.mk.injEq] at h
        exact ⟨h.2.1.symm, h.2.2.symm, .inr ⟨k, hr, hb⟩⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-- A section that ends without an error has stopped, whatever the lexer it started from. -/
theorem section_ends {S : Type} (inst : dir.lex.Section S) (l : dir.lex.Lexer) (s : S) :
    OkSpec (dir.lex.section inst l s) (fun x => x.1 = .Ok () → Stops inst x.2.1 x.2.2) :=
  section_gen inst (fun l' s' out op => op = false → out = .Ok () → Stops inst l' s')
    (fun l' s' out => out = .Ok () → Stops inst l' s')
    (fun l' s' out _ => (okSpec_iff _ _).mpr (fun x hx => by
      obtain ⟨r, l1, s1⟩ := x
      rcases r with (_ | _) | e
      · obtain ⟨rfl, rfl, hst⟩ := section_step_false inst l' s' l1 s1 hx
        intro _ _; exact hst
      · intro h; cases h
      · intro _ h; cases h))
    (fun _ _ _ h => h rfl) l s (by intro h; cases h)

/-- `next_item`'s item is the line `peek_line_text` gives, with the keyword `keyword` takes. -/
theorem next_item_line_kw (l : dir.lex.Lexer) (i : dir.lex.Item) (l1 : dir.lex.Lexer)
    (h : dir.lex.Lexer.next_item l = ok (.Ok (some i), l1)) :
    dir.lex.Lexer.peek_line_text l = ok (some i.line) ∧ dir.lex.keyword i.line = ok (.Ok i.keyword) := by
  unfold dir.lex.Lexer.next_item at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rcases o with _ | line
  · simp at h
  simp only at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  rcases r with v | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
  simp only at h
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h; simp only [Aeneas.Std.uncurry_apply_pair] at h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h))
  all_goals (try simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq,
    Option.some.injEq, reduceCtorEq, false_and] at h)
  all_goals (try (obtain ⟨⟨rfl⟩, -⟩ := h; exact ⟨ho, hr⟩))
  all_goals (try (obtain ⟨rfl, -⟩ := h; exact ⟨ho, hr⟩))

/-- `peek_keyword` takes its keyword from the line `peek_line_text` gives. -/
theorem peek_keyword_line (l : dir.lex.Lexer) (k : Str)
    (h : dir.lex.Lexer.peek_keyword l = ok (.Ok (some k))) :
    ∃ line, dir.lex.Lexer.peek_line_text l = ok (some line) ∧ dir.lex.keyword line = ok (.Ok k) := by
  unfold dir.lex.Lexer.peek_keyword at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rcases o with _ | line
  · simp at h
  simp only at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  rcases r with v | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
    subst h
    exact ⟨line, ho, hr⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h


/-! ## The first signature -/

theorem sig_stops_at (S : dir.consensus.Signatures) (kw : Str) :
    dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.stops_at S kw =
      ok (decide (sv kw = sv dir.consensus.INTRO)) := rfl

theorem sig_ne_intro : sv dir.consensus.SIGNATURE ≠ sv dir.consensus.INTRO := by
  unfold dir.consensus.SIGNATURE dir.consensus.INTRO sv; decide +kernel

/-- Once a signature is recorded, the signature section keeps it first. -/
theorem sig_item_keep (S : dir.consensus.Signatures) (i : dir.lex.Item) (s0 : dir.consensus.Signature)
    (hS : S.found.val.head? = some s0) :
    OkSpec (dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item S i)
      (fun x => x.2.found.val.head? = some s0) := by
  unfold dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item
  rw [str_ne_eq, bind_ok]
  split
  · exact okSpec_ok hS
  · dsimp only
    split
    · exact okSpec_ok hS
    · refine okSpec_bind (okSpec_any _) (fun r _ => ?_)
      refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
      split
      · refine okSpec_bind (push_ok _ _) (fun v hv => okSpec_ok ?_)
        simp only [hv]
        cases hf : S.found.val with
        | nil => rw [hf] at hS; cases hS
        | cons a t => rw [hf] at hS; simpa using hS
      · exact okSpec_bind (okSpec_any _) (fun _ _ => okSpec_ok hS)

/-- The first `directory-signature` item the section reads becomes its first signature, whose
`keyword_and_separator` is the item's line through the octet after the keyword. -/
theorem sig_item_first (S : dir.consensus.Signatures) (i : dir.lex.Item) (hS : S.found.val = [])
    (hk : sv i.keyword = sv dir.consensus.SIGNATURE) (hs : KasShape i)
    (ha : asciiBounded (nats i.line.val)) :
    OkSpec (dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item S i)
      (fun x => (x.2.found.val = [] ∧ x.1 ≠ .Ok ()) ∨ ∃ s0, x.2.found.val.head? = some s0 ∧
        s0.keyword_and_separator.val = i.line.val.take 20) := by
  have hlen : i.keyword.val.length = 19 := by
    have := congrArg List.length (congrArg nats hk)
    rw [sig_val] at this
    have e : (ascii "directory-signature").length = 19 := by decide +kernel
    simpa [nats, sv, e] using this
  unfold dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.item
  rw [str_ne_eq, bind_ok]
  simp only [hk, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
  have h0 : ¬ (alloc.vec.Vec.len S.found ≥ dir.SIGNATURES_MAX) := by
    simp only [alloc.vec.Vec.len, dir.SIGNATURES_MAX, ge_iff_le, UScalar.le_equiv]
    have : S.found.length = 0 := by simp [alloc.vec.Vec.length, hS]
    scalar_tac
  simp only [h0, ite_false]
  refine okSpec_bind (signature_kas i hs ha) (fun r hr => ?_)
  refine okSpec_bind (branch_ok _) (fun cf hcf => ?_)
  split
  · rename_i sg
    have hsg := hr sg (hcf sg rfl)
    refine okSpec_bind (push_ok _ _) (fun v hv => okSpec_ok (.inr ⟨sg, ?_, ?_⟩))
    · simp [hv, hS]
    · rw [hsg, hlen]
  · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok (.inl ⟨hS, by
      obtain ⟨e, -, rfl⟩ := (from_residual_same _ _).mp hx
      simp⟩))

/-- A first signature read at `l4`: its `keyword_and_separator` is the line at `l4` through the
octet after its `directory-signature` keyword. -/
def SigGood (l4 : dir.lex.Lexer) (s0 : dir.consensus.Signature) : Prop :=
  ∃ L : Str, dir.lex.Lexer.peek_line_text l4 = ok (some L) ∧
    keywordOf (nats L.val) = some (ascii "directory-signature") ∧
    s0.keyword_and_separator.val = L.val.take 20

/-- The signature section's loop state: before a signature is recorded and while it goes on, the
lexer is still at `l4`; a recorded first signature is `SigGood`. -/
def SigInv (l4 : dir.lex.Lexer) (l : dir.lex.Lexer) (S : dir.consensus.Signatures)
    (_out : core.result.Result Unit dir.ParseError) (op : Bool) : Prop :=
  (S.found.val = [] ∧ (op = true → l = l4)) ∨ ∃ s0, S.found.val.head? = some s0 ∧ SigGood l4 s0

/-- Where the lexer stands after the items before the signatures: at the end, or at a
`network-status-version` or `directory-signature` line. -/
def AtSignatures (l : dir.lex.Lexer) : Prop :=
  dir.lex.Lexer.peek_keyword l = ok (.Ok none) ∨ ∃ kw,
    dir.lex.Lexer.peek_keyword l = ok (.Ok (some kw)) ∧
      (sv kw = sv dir.consensus.INTRO ∨ sv kw = sv dir.consensus.SIGNATURE)

theorem sig_step (l4 : dir.lex.Lexer) (ha : asciiBounded (nats l4.text.val)) (h4 : AtSignatures l4)
    (l : dir.lex.Lexer) (S : dir.consensus.Signatures) (out : core.result.Result Unit dir.ParseError)
    (hJ : SigInv l4 l S out true) :
    OkSpec (dir.lex.section_step dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection l S)
      (fun x => match x.1 with
        | .Ok true => SigInv l4 x.2.1 x.2.2 out true
        | .Ok false => SigInv l4 x.2.1 x.2.2 out false
        | .Err e => SigInv l4 x.2.1 x.2.2 (.Err e) false) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, l', S'⟩ hx
  rcases hJ with ⟨hS, hl⟩ | ⟨s0, hs0, hg⟩
  · have hl := hl rfl
    subst hl
    rcases section_step_item _ _ _ _ _ _ hx with ⟨hr, rfl⟩ | ⟨kw, i, r2, l1, hpk, hstop, hni, hit, herr⟩
    · rcases r with (_ | _) | e
      · exact .inl ⟨hS, by simp⟩
      · exact absurd rfl hr
      · exact .inl ⟨hS, by simp⟩
    · have hkw : sv kw = sv dir.consensus.SIGNATURE := by
        change dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection.stops_at S kw = ok false
          at hstop
        rw [sig_stops_at] at hstop
        have hni' : ¬ sv kw = sv dir.consensus.INTRO := by simpa using hstop
        rcases h4 with h4 | ⟨kw', h4, h4'⟩
        · rw [hpk] at h4; simp at h4
        · rw [hpk] at h4
          simp only [ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h4
          subst h4
          exact h4'.resolve_left hni'
      obtain ⟨hpl, hki⟩ := next_item_line_kw l i l1 hni
      obtain ⟨line, hline, hkl⟩ := peek_keyword_line l kw hpk
      rw [hpl, ok.injEq, Option.some.injEq] at hline
      subst hline
      rw [hki, ok.injEq, core.result.Result.Ok.injEq] at hkl
      subst hkl
      have hks := (okSpec_of_eq (next_item_kas l) hni) i rfl
      have hin := (okSpec_of_eq (next_item_line l) hni).2 i rfl
      have hai : asciiBounded (nats i.line.val) := asciiBounded_infix hin ha
      have hfirst := okSpec_of_eq (sig_item_first S i hS hkw hks hai) hit
      rcases hfirst with ⟨hS', hr2⟩ | ⟨s1, hs1, hkas⟩
      · have : ∃ e, r2 = .Err e := by
          rcases r2 with ⟨⟩ | e
          · exact absurd rfl hr2
          · exact ⟨e, rfl⟩
        obtain ⟨e, rfl⟩ := this
        rw [herr e rfl]
        exact .inl ⟨hS', by simp⟩
      · have hgood : SigInv l l' S' out true ∧ SigInv l l' S' out false ∧
            ∀ e, SigInv l l' S' (.Err e) false := by
          have hg : ∃ s0, S'.found.val.head? = some s0 ∧ SigGood l s0 := ⟨s1, hs1,
            i.line, hpl, by rw [hks.1, ← sig_val, ← hkw]; rfl, hkas⟩
          exact ⟨.inr hg, .inr hg, fun _ => .inr hg⟩
        rcases r with (_ | _) | e
        · exact hgood.2.1
        · exact hgood.1
        · exact hgood.2.2 e
  · have hP := section_step_inv dir.consensus.Signatures.Insts.Anon_rpc_torDirLexSection
      (fun S => S.found.val.head? = some s0)
      (fun s i r s' hs h => by
        have := okSpec_of_eq (sig_item_keep s i s0 hs) h
        exact this) l S hs0 r l' S' hx
    rcases r with (_ | _) | e
    · exact .inr ⟨s0, hP, hg⟩
    · exact .inr ⟨s0, hP, hg⟩
    · exact .inr ⟨s0, hP, hg⟩

/-- From `l4`, a first signature the signature section records is `SigGood`. -/
theorem signatures_first (l4 : dir.lex.Lexer) (ha : asciiBounded (nats l4.text.val))
    (h4 : AtSignatures l4) :
    OkSpec (dir.consensus.signatures l4)
      (fun x => ∀ v, x.1 = .Ok v → ∀ s0, v.val.head? = some s0 → SigGood l4 s0) := by
  unfold dir.consensus.signatures
  refine okSpec_bind (section_gen _ (SigInv l4)
    (fun _ S _ => ∀ s0, S.found.val.head? = some s0 → SigGood l4 s0)
    (fun l S out hJ => sig_step l4 ha h4 l S out hJ) ?_ l4 _ (.inl ⟨rfl, fun _ => rfl⟩)) ?_
  · intro l S out hJ s0 hs0
    rcases hJ with ⟨hS, -⟩ | ⟨s1, hs1, hg⟩
    · rw [hS] at hs0; cases hs0
    · rw [hs1] at hs0; cases hs0; exact hg
  · rintro ⟨r, l1, S⟩ hS
    simp only at hS
    refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
    split
    · exact okSpec_ok (by rintro v ⟨⟩; exact hS)
    · exact okSpec_bind (okSpec_eq _) (fun x hx => okSpec_ok (by
        intro v hv; subst hv; simp at hx))

/-! ## The signed text and the first signature line -/

/-- The signed text taken at a lexer whose line has a keyword, and that line: together one prefix
of the text. -/
theorem contig_of_line (l : dir.lex.Lexer) (L signed : Str) (z : Std.Usize) (hz : z.val = 0)
    (hpeek : dir.lex.Lexer.peek_line_text l = ok (some L)) (hkw : keywordOf (nats L.val) ≠ none)
    (hs : dir.lex.Lexer.text_since l z = ok signed) : (signed.val ++ L.val) <+: l.text.val := by
  unfold dir.lex.Lexer.peek_line_text at hpeek
  obtain ⟨n, hn, hpeek⟩ := bind_eq_ok hpeek
  split at hpeek
  · simp at hpeek
  obtain ⟨o, ho, hpeek⟩ := bind_eq_ok hpeek
  simp only [core.str.Str.get,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get] at ho
  simp only [lift, bind_ok, ok.injEq, Option.some.injEq] at hpeek
  split at ho
  swap
  · rw [ok.injEq] at ho
    subst ho
    exfalso
    apply hkw
    rw [← hpeek]
    simp only [core.option.Option.unwrap_or, toStr, Slice.from_val]
    have e : "".toByteArray.toList = [] := by decide +kernel
    rw [e]
    decide +kernel
  rename_i hr
  rw [ok.injEq] at ho
  subst ho
  simp only [core.option.Option.unwrap_or] at hpeek
  subst hpeek
  unfold dir.lex.Lexer.text_since at hs
  obtain ⟨o2, ho2, hs⟩ := bind_eq_ok hs
  simp only [core.str.Str.get,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get] at ho2
  have hr0 : rangeOk l.text z.val l.position.val = true := by
    simp only [rangeOk, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    refine ⟨⟨by omega, by simp [isCharBoundary, hz]⟩, hr.1.2⟩
  rw [if_pos hr0, ok.injEq] at ho2
  subst ho2
  simp only [core.option.Option.unwrap_or, ok.injEq] at hs
  subst hs
  rw [strRange_val, strRange_val, hz, List.drop_zero, Nat.sub_zero]
  refine ⟨((l.text.val.drop l.position.val).drop (l.line_end.val - l.position.val)), ?_⟩
  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem before_stops_at (u : dir.consensus.BeforeSignatures) (kw : Str)
    (h : dir.consensus.BeforeSignatures.Insts.Anon_rpc_torDirLexSection.stops_at u kw = ok true) :
    sv kw = sv dir.consensus.INTRO ∨ sv kw = sv dir.consensus.SIGNATURE := by
  unfold dir.consensus.BeforeSignatures.Insts.Anon_rpc_torDirLexSection.stops_at at h
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at h
  split at h
  · rename_i hb
    left
    simpa [sv, dir.consensus.INTRO] using hb
  · split at h
    · rename_i hb
      right
      simpa [sv, dir.consensus.SIGNATURE] using hb
    · simp at h

theorem atSignatures_of_stops (l : dir.lex.Lexer) (u : dir.consensus.BeforeSignatures)
    (h : Stops dir.consensus.BeforeSignatures.Insts.Anon_rpc_torDirLexSection l u) :
    AtSignatures l := by
  rcases h with h | ⟨kw, h, hs⟩
  · exact .inl h
  · exact .inr ⟨kw, h, before_stops_at u kw hs⟩

/-- dir-spec section 3.4.1's signed range for a parsed consensus: the signed text, and after it
the first signature's line, are one prefix of the document; that line has the keyword
`directory-signature`, and the signature's `keyword_and_separator` is the line's first 20
octets, the keyword and the octet after it. -/
def Contig (T : Str) (c : dir.consensus.Consensus) : Prop :=
  ∀ s0, c.signatures.val.head? = some s0 → ∃ L : Str, (c.signed.val ++ L.val) <+: T.val ∧
    keywordOf (nats L.val) = some (ascii "directory-signature") ∧
    s0.keyword_and_separator.val = L.val.take 20

set_option maxHeartbeats 2000000 in
theorem parse_document_contig (l0 : dir.lex.Lexer) (h0 : l0.position.val = 0)
    (ha : asciiBounded (nats l0.text.val)) :
    OkSpec (dir.consensus.parse_document l0) (fun x => ∀ c, x.1 = .Ok c → Contig l0.text c) := by
  unfold dir.consensus.parse_document
  rw [show dir.lex.Lexer.impl.position l0 = ok l0.position from rfl, bind_ok]
  refine okSpec_bind (parse_header_frame _) ?_
  rintro ⟨r, l1⟩ ht1
  simp only at ht1
  refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
  rcases cf with hd | e
  case Break => simp only; okgo
  simp only
  refine okSpec_bind (authority_section_frame _) ?_
  rintro ⟨r1, l2⟩ ht2
  simp only at ht2
  refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
  rcases cf with ⟨au, sa⟩ | e
  case Break => simp only; okgo
  simp only [Aeneas.Std.uncurry_apply_pair]
  refine okSpec_bind (routers_frame _) ?_
  rintro ⟨r2, l3⟩ ht3
  simp only at ht3
  refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
  rcases cf with rs | e
  case Break => simp only; okgo
  simp only
  refine okSpec_bind (footer_frame _) ?_
  rintro ⟨r3, l4⟩ ht4
  simp only at ht4
  refine okSpec_bind (branch_ok _) (fun cf _ => ?_)
  rcases cf with bw | e
  case Break => simp only; okgo
  simp only
  refine okSpec_bind (okSpec_and (section_text _ _ _) (section_ends _ _ _)) ?_
  rintro ⟨r4, l5, u⟩ ⟨ht5, hst5⟩
  simp only at ht5 hst5
  refine okSpec_bind (branch_ok _) (fun cf4 hcf4 => ?_)
  rcases cf4 with w | e
  case Break => simp only; okgo
  simp only
  have hst := atSignatures_of_stops l5 u (hst5 (hcf4 w rfl))
  have ht : l5.text = l0.text := ht5.trans (ht4.trans (ht3.trans (ht2.trans ht1)))
  refine okSpec_bind (okSpec_eq _) (fun signed hsigned => ?_)
  refine okSpec_bind (signatures_first l5 (by rw [ht]; exact ha) hst) ?_
  rintro ⟨r5, l6⟩ hsig
  simp only at hsig
  refine okSpec_bind (branch_ok _) (fun cf5 hcf5 => ?_)
  rcases cf5 with v | e
  case Break => simp only; okgo
  simp only
  have hv := hsig v (hcf5 v rfl)
  refine okSpec_bind (finish_keeps _ _) (fun r6 hr6 => okSpec_ok ?_)
  intro c hc s0 hs0
  obtain ⟨hcs, hcg⟩ := hr6 c hc
  rw [hcg] at hs0
  obtain ⟨L, hL, hk, hkas⟩ := hv s0 hs0
  refine ⟨L, ?_, hk, hkas⟩
  rw [hcs, ← ht]
  exact contig_of_line l5 L signed l0.position h0 hL (by rw [hk]; simp) hsigned

theorem netdoc_contig (l : dir.lex.Lexer) (hz : l.position.val = 0)
    (ha : asciiBounded (nats l.text.val)) :
    OkSpec (dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document l)
      (fun x => ∀ c, x.1 = .Ok c → Contig l.text c) := by
  unfold dir.consensus.Consensus.Insts.Anon_rpc_torDirLexNetdoc.parse_document
  exact parse_document_contig l hz ha

/-- A consensus `Consensus::parse` accepts signs one prefix of the document: the signed text,
then the first signature's `keyword_and_separator`, which is that signature line's
`directory-signature` keyword and the octet after it (dir-spec section 3.4.1, "through the space
after directory-signature"). -/
theorem consensus_signed_contiguous (text : Str) (c : dir.consensus.Consensus)
    (ha : asciiBounded (nats text.val))
    (h : dir.consensus.Consensus.parse text = ok (.Ok c)) : Contig text c := by
  unfold dir.consensus.Consensus.parse at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  refine okSpec_of_eq (p := fun r => ∀ c, r = .Ok c → Contig text c) ?_ h c rfl
  unfold dir.lex.parse_single
  refine okSpec_bind (len_ok _) (fun _ _ => ?_)
  split
  · exact okSpec_ok (by rintro c ⟨⟩)
  · refine okSpec_bind (new_pos _) ?_
    rintro l ⟨hl, hz⟩
    refine okSpec_bind (netdoc_contig l hz (by rw [hl]; exact ha)) ?_
    rintro ⟨r, l1⟩ hr
    rw [hl] at hr
    refine okSpec_bind (branch_ok _) ?_
    intro cf hcf
    split
    · rename_i v
      have hv := hr v (hcf v rfl)
      refine okSpec_bind (okSpec_any _) ?_
      intro _ _
      refine okSpec_bind (branch_ok _) ?_
      intro cf1 _
      split
      · split
        · exact okSpec_ok (by rintro c ⟨⟩; exact hv)
        · exact okSpec_ok (by rintro c ⟨⟩)
      · exact okSpec_from_residual _ (by intro e; simp)
    · exact okSpec_from_residual _ (by intro e; simp)

/-- The same, for one signature: the signed text and its `keyword_and_separator` are a prefix of
the document, the separator is 20 octets, and it is `directory-signature` and one octet. -/
theorem consensus_first_signature (text : Str) (c : dir.consensus.Consensus)
    (ha : asciiBounded (nats text.val))
    (h : dir.consensus.Consensus.parse text = ok (.Ok c)) (s0 : dir.consensus.Signature)
    (hs0 : c.signatures.val.head? = some s0) :
    (c.signed.val ++ s0.keyword_and_separator.val) <+: text.val ∧
    (nats s0.keyword_and_separator.val).take 19 = ascii "directory-signature" := by
  obtain ⟨L, hL, hk, hkas⟩ := consensus_signed_contiguous text c ha h s0 hs0
  refine ⟨?_, ?_⟩
  · rw [hkas]
    exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _) |>.trans hL
  · obtain ⟨-, -, hpre, -⟩ := keywordOf_some hk
    have e : (ascii "directory-signature").length = 19 := by decide +kernel
    rw [hkas, show nats (L.val.take 20) = (nats L.val).take 20 from List.map_take .., List.take_take,
      show min 19 20 = 19 from rfl, ← e]
    exact (List.prefix_iff_eq_take.mp hpre).symm

end AnonRpcTor.Proofs.Dir
