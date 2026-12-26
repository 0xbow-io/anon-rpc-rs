/-
Steps of microdescriptor parsing (dir-spec computing-microdescriptors.md): `once` keeps the first
value of an item, `b64_fixed` decodes a key, and a `?` that returns early returns an error.
`Proofs/DirMicrodescKeys` states where `parse_document`'s keys come from.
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

end AnonRpcTor.Proofs.Dir
