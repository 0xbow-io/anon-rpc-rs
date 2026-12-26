/-
`carryOver`: a theorem about the host extraction, restated and proven for another extraction of the
same crate.

Most of a crate is the same definitions under two namespaces in the two extractions, so a proof
about the host's definitions is a proof about the other target's once each constant is replaced by
its counterpart. `carryOver` does that: it replaces, in the statement and the proof term of a
theorem, every constant that has a counterpart (the extracted definitions, and the theorems that
the target's package proves by hand), carries over every constant that depends on one, and adds the
result under the target's namespace. Constants that don't depend on the target's code, such as the
specification and a curve's group law, stay the host's.

Nothing here is trusted. The kernel checks each carried proof against its carried statement, so a
counterpart that differs in a way the proof relies on is an error. A package states its carried
theorems again in plain Lean, so that what they say is read and checked as any other statement.
-/
import Lean

open Lean Meta Elab Command

namespace EccField.Transport

/-- What a package carries over, and to where. -/
structure Config where
  /-- Whether a module belongs to the host extractions or their proofs, so that its constants can
  have a counterpart. -/
  isHost : Name → Bool
  /-- Whether a single constant of another package can have one, such as a function that the target
  compiles differently. -/
  isHostConst : Name → Bool := fun _ => false
  /-- The modules that the target has by hand: nothing is carried over from them. -/
  isByHand : Name → Bool
  /-- The name a host constant has, or gets, on the target. -/
  counterpart : Name → Name
  /-- The target's modules in the package that carries: its extraction and what that binds. -/
  isTarget : Name → Bool
  /-- The namespace for what the package carries of another package's declarations, so that two
  packages that carry the same one can be imported together. -/
  namespaceOf : Name → Name

/-- A package of the workspace: its Lean library and the namespace of its code. -/
abbrev Package := Name × Name

/-- WebAssembly's extractions and proofs: a package `(Lib, code)` has its host extraction in the
namespace `code` and the other one in `code.wasm32`, under `Lib.Wasm32`, and the modules of its
WebAssembly proofs are called `Wasm32...`. `own` is the package that carries, `others` the ones it
builds on, and `byHand` lists the modules whose theorems the target proves by hand. -/
def wasm32 (own : Package) (others : List Package) (byHand : List Name) : Config where
  isHost m := (own :: others).any fun (lib, _) =>
    lib.isPrefixOf m && m != lib ++ `Transport &&
      !m.components.any fun c => c.toString.startsWith "Wasm32"
  isByHand := byHand.contains
  counterpart n :=
    match (own :: others).find? (fun (lib, code) => code.isPrefixOf n || lib.isPrefixOf n) with
    | some (lib, code) => (n.replacePrefix code (code ++ `wasm32)).replacePrefix lib (lib ++ `Wasm32)
    | none => n
  isTarget m := (own.1 ++ `Wasm32).isPrefixOf m
  namespaceOf m := if own.1.isPrefixOf m then .anonymous else own.2 ++ `wasm32

structure State where
  /-- What each host constant seen so far is replaced by: itself when it is shared. -/
  seen : NameMap Name := {}
  added : Nat := 0

abbrev M := ReaderT Config (StateRefT State MetaM)

/-- The module that declares `n`, if it is imported. -/
def moduleOf (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  return (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)

mutual

/-- `e` with every constant replaced. -/
partial def translate (e : Expr) : M Expr :=
  Core.transform e (pre := fun
    | .const n ls => return .done (.const (← visit n) ls)
    | .proj n i b => return .continue (some (.proj (← visit n) i b))
    | _ => return .continue)

/-- The constant that stands for `n` on the target. -/
partial def visit (n : Name) : M Name := do
  if let some m := (← getThe State).seen.find? n then return m
  let m ← resolve n
  modifyThe State fun s => { s with seen := s.seen.insert n m }
  return m

partial def resolve (n : Name) : M Name := do
  let config ← read
  let some home ← moduleOf n | return n
  unless config.isHost home || config.isHostConst n do return n
  let env ← getEnv
  let m := config.counterpart (privateToUserName n)
  let info ← getConstInfo n
  -- An auxiliary declaration's number says nothing about what it states, and later declarations
  -- share it, so it is read for what it is.
  unless n.isInternalDetail do
    if let some other := env.find? m then
      if info matches .thmInfo _ then
        let type ← translate info.type
        unless ← withTransparency .all <| isDefEq type other.type do
          throwError "carry_over: {m} states{indentExpr other.type}\nand not{indentExpr type}"
      return m
  let type ← translate info.type
  let some value := info.value? (allowOpaque := true) | do
    unless type == info.type do throwError "carry_over: {n} has no counterpart"
    return n
  let value' ← translate value
  if type == info.type && value' == value then return n
  if config.isByHand home then
    unless n.isInternalDetail do
      throwError "carry_over: {n} has no counterpart"
  let m := config.namespaceOf home ++ m
  -- A reserved name, such as an equation lemma's, belongs to the elaborator.
  let env ← getEnv
  let m := if isReservedName env m || env.contains m then m ++ `carried else m
  if env.contains m then return m
  let base : ConstantVal := ⟨m, info.levelParams, type⟩
  let declaration ← match info with
    | .thmInfo _ => pure <| Declaration.thmDecl ⟨base, value', [m]⟩
    | .defnInfo d => pure <| Declaration.defnDecl ⟨base, value', d.hints, d.safety, [m]⟩
    | _ => throwError "carry_over: {n} is neither a theorem nor a definition"
  try withOptions (Elab.async.set · false) <| addDecl declaration
  catch error => throwError "carry_over: {n} doesn't carry over: {error.toMessageData}"
  if info matches .defnInfo _ then setReducibilityStatus m (← getReducibilityStatus n)
  modifyThe State fun s => { s with added := s.added + 1 }
  return m

end

/-- Fails when the target's extraction uses a host definition that has a counterpart: a name that
the extraction leaves external, and that the package doesn't bind, resolves to the host's. -/
def checkBindings (config : Config) : MetaM Unit := do
  let env ← getEnv
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if config.isTarget m then
      for n in data.constNames do
        let info? := env.find? n
        let isTheorem := info?.any (· matches .thmInfo _)
        for used in (info?.map (·.getUsedConstantsAsSet)).getD {} do
          -- A definition's auxiliary proofs say nothing about which code it calls.
          if used.isInternalDetail then continue
          let other := config.counterpart used
          -- The target's theorems about such a constant are proved from the host's.
          let isHost := config.isHost ((← moduleOf used).getD .anonymous) ||
            (config.isHostConst used && !isTheorem)
          if isHost && other != used && env.contains other then
            throwError "carry_over: {n} uses the host's {used}, not {other}"

/-- Carries over each theorem and every declaration it depends on. -/
def carryOver (config : Config) (theorems : Array Syntax) : TermElabM Unit := do
  checkBindings config
  let action : M Unit := do
    let mut shared := #[]
    for id in theorems do
      let n ← realizeGlobalConstNoOverload id
      if (← visit n) == n then shared := shared.push n
    unless shared.isEmpty do throwError "carry_over: the target's code has no part in {shared}"
    logInfo m!"carry_over: {(← getThe State).added} declarations added"
  (action.run config).run' {}

end EccField.Transport
