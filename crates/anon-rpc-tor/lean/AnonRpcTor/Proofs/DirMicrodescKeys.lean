/-
Where a microdescriptor's keys come from (dir-spec computing-microdescriptors.md): the ntor onion
key is the base64 of the first argument of an `ntor-onion-key` line of the text, the ed25519
identity the base64 of the second argument of an `id` line whose first is `ed25519`, and the TAP
key flag says whether the `onion-key` line that opens the document carries an `RSA PUBLIC KEY`
object.
-/
import AnonRpcTor.Proofs.DirPolicy

open Aeneas Aeneas.Std Result
open anon_rpc_tor anon_rpc_tor.stdModel

namespace AnonRpcTor.Proofs.Dir

open AnonRpcTor.Spec.Netdoc AnonRpcTor.Proofs.Lexer AnonRpcTor.Proofs

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem md_lit_ed : nats (toStr "ed25519").val = ascii "ed25519" := by decide +kernel
theorem md_lit_intro : nats dir.microdesc.INTRO.val = ascii "onion-key" := by
  unfold dir.microdesc.INTRO; decide +kernel
theorem md_lit_label : nats dir.microdesc.KEY_LABEL.val = ascii "RSA PUBLIC KEY" := by
  unfold dir.microdesc.KEY_LABEL; decide +kernel

/-- The key an `ntor-onion-key` line of `T` gives: the first argument's base64. -/
def NtorKeyIn (T : Str) (d : Array Std.U8 32#usize) : Prop :=
  ∃ i : dir.lex.Item, StrIn i.line T ∧ nats i.keyword.val = ascii "ntor-onion-key" ∧
    ∃ t : Str, (nextArg (nats i.args.val)).1 = some (nats t.val) ∧
      dir.args.b64_fixed 32#usize t = ok (some d)

/-- The identity an `id ed25519` line of `T` gives: the second argument's base64. -/
def EdIdIn (T : Str) (d : Array Std.U8 32#usize) : Prop :=
  ∃ i : dir.lex.Item, StrIn i.line T ∧ nats i.keyword.val = ascii "id" ∧
    (nextArg (nats i.args.val)).1 = some (ascii "ed25519") ∧
    ∃ t : Str, (nextArg (nextArg (nats i.args.val)).2).1 = some (nats t.val) ∧
      dir.args.b64_fixed 32#usize t = ok (some d)

/-- The keys a microdescriptor's fields hold come from lines of `T`. -/
def MdKeys (T : Str) (f : dir.microdesc.Fields) : Prop :=
  (∀ d, f.ntor_onion_key = some d → NtorKeyIn T d) ∧ (∀ d, f.ed25519_id = some d → EdIdIn T d)

set_option hygiene false in
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h)
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

theorem str_ne_ok (a b : Str) :
    core.cmp.impls.PartialEqShared.ne Str.Insts.CoreCmpPartialEqStr a b =
      ok (!decide (nats a.val = nats b.val)) := by
  simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default, str_eq_ok]

theorem fields_item_mdkeys (T : Str) (ha : asciiBounded (nats T.val)) (s : dir.microdesc.Fields)
    (i : dir.lex.Item) (hs : MdKeys T s) (hin : StrIn i.line T) (hk : KasShape i) :
    OkSpec (dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection.item s i)
      (fun x => MdKeys T x.2) := by
  refine (okSpec_iff _ _).mpr ?_
  rintro ⟨r, s'⟩ h
  have hargs := item_args_ascii ha hin hk
  unfold dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection.item at h
  simp only [dir.lex.Item.impl.args, str_eq_ok, bind_ok, md_lit_ntor, md_lit_family, md_lit_p,
    md_lit_p6, md_lit_id] at h
  by_cases h1 : nats i.keyword.val = ascii "ntor-onion-key"
  · simp only [h1, decide_true, ite_true] at h
    obtain ⟨⟨r0, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    rcases r0 with t | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      have hn := (args_next_ok _ hargs _ t a1 hp).1
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
      split at h
      · have hkey := key_of _ _ _ _ _ ho hr1 hcf1
        obtain ⟨⟨r2, o1⟩, hon, h⟩ := bind_eq_ok h
        have hof := md_once_out _ _ _ _ _ hon
        crunch
        all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h)
        all_goals (refine ⟨fun d hd => ?_, hs.2⟩
                   rcases hof with hc | hc
                   · exact hs.1 d (by simpa [hc] using hd)
                   · simp only [hc, Option.some.injEq] at hd; subst hd
                     exact ⟨i, hin, h1, t, congrArg Prod.fst hn, hkey⟩)
      · crunch
        all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h; exact hs)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      crunch
      all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h; exact hs)
  simp only [h1, decide_false, Bool.false_eq_true, ite_false] at h
  by_cases h5 : nats i.keyword.val = ascii "id"
  · have e1 : decide (ascii "id" = ascii "family-ids") = false := by decide +kernel
    have e2 : decide (ascii "id" = ascii "p") = false := by decide +kernel
    have e3 : decide (ascii "id" = ascii "p6") = false := by decide +kernel
    simp only [h5, e1, e2, e3, decide_true, Bool.false_eq_true, ite_false, ite_true] at h
    obtain ⟨⟨r0, a1⟩, hp, h⟩ := bind_eq_ok h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    rcases r0 with w | e
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      simp only at h
      have hn1 := args_next_ok _ hargs _ w a1 hp
      rw [str_ne_ok, bind_ok, md_lit_ed] at h
      by_cases hw : nats w.val = ascii "ed25519"
      · simp only [hw, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
        have ha1 : asciiBounded (nats a1.rest.val) := asciiBounded_infix hn1.2.isInfix hargs
        obtain ⟨⟨r1, a2⟩, hp2, h⟩ := bind_eq_ok h
        obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
        rcases r1 with t | e
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1; subst hcf1
          simp only at h
          have hn2 := (args_next_ok _ ha1 _ t a2 hp2).1
          obtain ⟨o, ho, h⟩ := bind_eq_ok h
          obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          obtain ⟨cf2, hcf2, h⟩ := bind_eq_ok h
          split at h
          · have hkey := key_of _ _ _ _ _ ho hr2 hcf2
            obtain ⟨⟨r3, o1⟩, hon, h⟩ := bind_eq_ok h
            have hof := md_once_out _ _ _ _ _ hon
            crunch
            all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h)
            all_goals (refine ⟨hs.1, fun d hd => ?_⟩
                       rcases hof with hc | hc
                       · exact hs.2 d (by simpa [hc] using hd)
                       · simp only [hc, Option.some.injEq] at hd; subst hd
                         refine ⟨i, hin, h5, ?_, t, ?_, hkey⟩
                         · rw [congrArg Prod.fst hn1.1, hw]
                         · have e := congrArg Prod.snd hn1.1
                           simp only at e
                           rw [e, hn2])
          · crunch
            all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h
                       exact hs)
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf1; subst hcf1
          crunch
          all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h
                     exact hs)
      · simp only [hw, decide_false, Bool.not_false, ite_true] at h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h; exact hs
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
      crunch
      all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h; exact hs)
  simp only [h5, decide_false, Bool.false_eq_true, ite_false] at h
  crunch
  all_goals (simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, h⟩ := h; subst h; exact hs)

set_option hygiene false in
/-- `crunch` without taking pairs apart. -/
local macro "crunch1" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

/-- The section after the intro line: its fields' keys come from lines of the text. -/
theorem md_section_keys (lexer lexer1 : dir.lex.Lexer) (ha : asciiBounded (nats lexer.text.val))
    (ht : lexer1.text = lexer.text) (f : dir.microdesc.Fields) (r2 : core.result.Result Unit dir.ParseError)
    (lexer2 : dir.lex.Lexer) (f1 : dir.microdesc.Fields)
    (hf : dir.microdesc.Fields.Insts.CoreDefaultDefault.default = ok f)
    (hs : dir.lex.section dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection lexer1 f =
      ok (r2, lexer2, f1)) : MdKeys lexer.text f1 := by
  have hP := (okSpec_of_eq (section_kas _ (MdKeys lexer.text) lexer1
    (fun s i hs hin hk => fields_item_mdkeys lexer.text ha s i hs (ht ▸ hin) hk) f ?_) hs).2
  · exact hP
  simp [dir.microdesc.Fields.Insts.CoreDefaultDefault.default,
    core.option.Option.Insts.CoreDefaultDefault.default] at hf
  subst hf
  exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- What a microdescriptor's keys are, read from `lexer`'s text: the ntor onion key the base64
of the first argument of an `ntor-onion-key` line, the ed25519 identity the base64 of the second
argument of an `id ed25519` line, each the decoding of that argument; and the first item, an
`onion-key` line, has an object exactly when the TAP key flag is set, labelled `RSA PUBLIC KEY`. -/
def MdKeysOf (lexer : dir.lex.Lexer) (md : dir.microdesc.Microdesc) : Prop :=
    (NtorKeyIn lexer.text md.ntor_onion_key ∧ ∀ t : Str,
      dir.args.b64_fixed 32#usize t = ok (some md.ntor_onion_key) →
      _root_.ct_base64.EncodesEither md.ntor_onion_key.val t.val) ∧
    (EdIdIn lexer.text md.ed25519_id ∧ ∀ t : Str,
      dir.args.b64_fixed 32#usize t = ok (some md.ed25519_id) →
      _root_.ct_base64.EncodesEither md.ed25519_id.val t.val) ∧
    (∃ i lexer1, dir.lex.Lexer.next_item lexer = ok (.Ok (some i), lexer1) ∧
      StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "onion-key" ∧
      (md.has_tap_onion_key = true ↔ i.object.isSome = true) ∧
      ∀ o, i.object = some o → nats o.label.val = ascii "RSA PUBLIC KEY")

/-- A microdescriptor `parse_document` returns has the ntor onion key the base64 of the first
argument of an `ntor-onion-key` line of the text, and the ed25519 identity the base64 of the second
argument of an `id ed25519` line; the document opens with an `onion-key` line, and the TAP key flag
is set exactly when that line has an object, whose label is then `RSA PUBLIC KEY`. -/
theorem parse_document_keys (lexer : dir.lex.Lexer) (md : dir.microdesc.Microdesc)
    (l : dir.lex.Lexer) (ha : asciiBounded (nats lexer.text.val))
    (h : dir.microdesc.parse_document lexer = ok (.Ok md, l)) : MdKeysOf lexer md := by
  suffices hk : NtorKeyIn lexer.text md.ntor_onion_key ∧ EdIdIn lexer.text md.ed25519_id ∧
      (∃ i lexer1, dir.lex.Lexer.next_item lexer = ok (.Ok (some i), lexer1) ∧
      StrIn i.line lexer.text ∧ nats i.keyword.val = ascii "onion-key" ∧
      (md.has_tap_onion_key = true ↔ i.object.isSome = true) ∧
      ∀ o, i.object = some o → nats o.label.val = ascii "RSA PUBLIC KEY") by
    exact ⟨⟨hk.1, fun t ht => b64_fixed_some _ _ _ ht⟩,
      ⟨hk.2.1, fun t ht => b64_fixed_some _ _ _ ht⟩, hk.2.2⟩
  unfold dir.microdesc.parse_document at h
  obtain ⟨⟨r, lexer1⟩, hn, h⟩ := bind_eq_ok h
  have hline := okSpec_of_eq (next_item_line lexer) hn
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  rcases r with (_ | i) | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf; subst hcf
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      str_ne_ok, md_lit_intro] at h
    have hin := hline.2 i rfl
    by_cases hkw : nats i.keyword.val = ascii "onion-key"
    · simp only [hkw, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
      cases hob : i.object with
      | none =>
        rw [hob] at h
        simp only at h
        crunch1
        all_goals (try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame] at h; done))
        all_goals (try (obtain ⟨e, he⟩ := residual_err _ _ (by assumption); subst he; simp at h; done))
        all_goals (simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
                   obtain ⟨h, _⟩ := h
                   subst h)
        all_goals (have hk := md_section_keys lexer _ ha hline.1 _ _ _ _ (by assumption) (by assumption)
                   refine ⟨hk.1 _ (by assumption), hk.2 _ (by assumption), i, _, hn, hin, hkw, ?_, ?_⟩
                   · simp [hob]
                   · intro o ho; rw [hob] at ho; cases ho)
      | some ob =>
        rw [hob] at h
        simp only [str_ne_ok, md_lit_label, bind_ok] at h
        by_cases hlb : nats ob.label.val = ascii "RSA PUBLIC KEY"
        · simp only [hlb, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at h
          crunch1
          all_goals (try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame] at h; done))
          all_goals (try (obtain ⟨e, he⟩ := residual_err _ _ (by assumption); subst he; simp at h; done))
          all_goals (simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
                     obtain ⟨h, _⟩ := h
                     subst h)
          all_goals (have hk := md_section_keys lexer _ ha hline.1 _ _ _ _ (by assumption) (by assumption)
                     refine ⟨hk.1 _ (by assumption), hk.2 _ (by assumption), i, _, hn, hin, hkw, ?_, ?_⟩
                     · simp [hob]
                     · intro o ho; rw [hob] at ho; cases ho; exact hlb)
        · simp [hlb] at h
    · simp [hkw] at h
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at hcf h

end AnonRpcTor.Proofs.Dir
