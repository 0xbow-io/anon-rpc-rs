/-
Microdescriptor parsing against dir-spec computing-microdescriptors.md: the `ntor-onion-key`
item carries the base64 of a curve25519 public key (32 bytes), and the `id ed25519` item the
base64 of the relay's ed25519 identity (32 bytes). `parse_document` returns keys decoded from those
arguments.
-/
import AnonRpcTor.Proofs.DirParse

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Dir

theorem md_once_out {T : Type} (slot : Option T) (v : T) (k : Str)
    (r : core.result.Result Unit dir.ParseError) (o : Option T)
    (h : dir.microdesc.once slot v k = ok (r, o)) : o = slot ∨ o = some v := by
  unfold dir.microdesc.once at h
  dsimp only at h
  cases slot with
  | none => simp [core.option.Option.is_some] at h; exact Or.inr h.2.symm
  | some x => simp [core.option.Option.is_some] at h; exact Or.inl h.2.symm

theorem key_of {N : Std.Usize} (t : Str) (o : Option (Array Std.U8 N)) (e : dir.ParseError)
    (r1 : core.result.Result (Array Std.U8 N) dir.ParseError) (v : Array Std.U8 N)
    (h0 : dir.args.b64_fixed N t = ok o) (h1 : core.option.Option.ok_or o e = ok r1)
    (h2 : core.result.Result.Insts.CoreOpsTry.branch r1 =
      ok (core.ops.control_flow.ControlFlow.Continue v)) :
    dir.args.b64_fixed N t = ok (some v) := by
  cases o with
  | none =>
    simp [core.option.Option.ok_or] at h1; subst h1
    simp [core.result.Result.Insts.CoreOpsTry.branch] at h2
  | some w =>
    simp [core.option.Option.ok_or] at h1; subst h1
    simp [core.result.Result.Insts.CoreOpsTry.branch] at h2
    subst h2; exact h0

theorem residual_err {T : Type} (r : core.result.Result Never dir.ParseError)
    (x : core.result.Result T dir.ParseError)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame dir.ParseError) r = ok x) : ∃ e, x = .Err e := by
  cases r with
  | Ok n => cases n
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
    exact ⟨_, h.symm⟩

/-- The keys a microdescriptor's fields hold were decoded by `b64_fixed 32`. -/
def KeysFrom (f : dir.microdesc.Fields) : Prop :=
  (∀ d, f.ntor_onion_key = some d → ∃ t, dir.args.b64_fixed 32#usize t = ok (some d)) ∧
  (∀ d, f.ed25519_id = some d → ∃ t, dir.args.b64_fixed 32#usize t = ok (some d))

set_option hygiene false in
local macro "crunch" : tactic => `(tactic| (
  repeat' (first
    | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
    | (split at h)
    | (dsimp only at h))))

theorem fields_item_keys (s : dir.microdesc.Fields) (i : dir.lex.Item)
    (r : core.result.Result Unit dir.ParseError) (s' : dir.microdesc.Fields) (hs : KeysFrom s)
    (h : dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection.item s i = ok (r, s')) :
    KeysFrom s' := by
  unfold dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection.item at h
  crunch
  all_goals (try (exact absurd ‹none = some _› (by simp)))
  all_goals (try (exact absurd ‹some _ = none› (by simp)))
  all_goals (simp at h; obtain ⟨_, h⟩ := h; subst h)
  all_goals (refine ⟨fun d hd => ?_, fun d hd => ?_⟩)
  all_goals (first
    | exact hs.1 d (by simpa using hd)
    | exact hs.2 d (by simpa using hd)
    | exact absurd ‹none = some _› (by simp)
    | (rcases md_once_out _ _ _ _ _ (by assumption) with hc | hc
       · first
         | exact hs.1 d (by simpa [hc] using hd)
         | exact hs.2 d (by simpa [hc] using hd)
       · simp [hc] at hd; subst hd
         exact ⟨_, key_of _ _ _ _ _ (by assumption) (by assumption) (by assumption)⟩))

/-- A microdescriptor `parse_document` returns has an ntor onion key and an ed25519 identity
that `b64_fixed 32` decoded from an argument; each is the base64 decoding of that argument. -/
theorem parse_document_keys (lexer : dir.lex.Lexer) (md : dir.microdesc.Microdesc)
    (l : dir.lex.Lexer) (h : dir.microdesc.parse_document lexer = ok (.Ok md, l)) :
    (∃ t, dir.args.b64_fixed 32#usize t = ok (some md.ntor_onion_key) ∧
      _root_.ct_base64.EncodesEither md.ntor_onion_key.val t.val) ∧
    (∃ t, dir.args.b64_fixed 32#usize t = ok (some md.ed25519_id) ∧
      _root_.ct_base64.EncodesEither md.ed25519_id.val t.val) := by
  suffices hk : (∃ t, dir.args.b64_fixed 32#usize t = ok (some md.ntor_onion_key)) ∧
      (∃ t, dir.args.b64_fixed 32#usize t = ok (some md.ed25519_id)) by
    obtain ⟨⟨t1, h1⟩, ⟨t2, h2⟩⟩ := hk
    exact ⟨⟨t1, h1, b64_fixed_some _ _ _ h1⟩, ⟨t2, h2, b64_fixed_some _ _ _ h2⟩⟩
  have hsec : ∀ lexer1 f r2 lexer2 f1,
      dir.microdesc.Fields.Insts.CoreDefaultDefault.default = ok f →
      dir.lex.section dir.microdesc.Fields.Insts.Anon_rpc_torDirLexSection lexer1 f =
        ok (r2, lexer2, f1) → KeysFrom f1 := by
    intro lexer1 f r2 lexer2 f1 hf hs
    refine section_inv _ KeysFrom (fun s0 i0 r0 s0' h0 hi0 => fields_item_keys s0 i0 r0 s0' h0 hi0)
      _ _ ?_ _ _ _ hs
    simp [dir.microdesc.Fields.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default] at hf
    subst hf
    exact ⟨fun d hd => by simp at hd, fun d hd => by simp at hd⟩
  unfold dir.microdesc.parse_document at h
  crunch
  all_goals (try (simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame] at h; done))
  all_goals (try (obtain ⟨e, he⟩ := residual_err _ _ (by assumption); subst he; simp at h; done))
  all_goals (simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
             obtain ⟨h, _⟩ := h
             subst h)
  all_goals (have hk := hsec _ _ _ _ _ (by assumption) (by assumption)
             exact ⟨hk.1 _ (by dsimp only; assumption), hk.2 _ (by dsimp only; assumption)⟩)

end AnonRpcTor.Proofs.Dir
