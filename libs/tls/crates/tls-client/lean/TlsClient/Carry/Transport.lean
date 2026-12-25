/-
`carryOver`: a theorem about the host's extractions, restated and proven for another target's.

The TLS packages' code is the same on every target but for what it calls: ecc-field's DIT guard,
which a target without DIT compiles as `no_dit`, and the other crates, which each target binds to
that crate's own extraction for the target. So a proof about the host's definitions is a proof about
the target's once each constant is replaced by its counterpart, as ecc-field's `EccField.Transport`
does for a curve. `carryOver` replaces, in the statement and the proof term of a theorem, every
constant that has a counterpart, carries over every constant that depends on one, and adds the
result under the target's names.

Another crate's package can prove its target's functions equal to the host's (`t.f.host_eq :
@t.f = @f`) instead of carrying its proofs. Such a crate's functions stand for their target's, and
a theorem of that package about them is not carried but cast along those equations (`castTheorem`),
so its proof is not replayed through the other crate's code. A crate whose package carries its
theorems over instead has its target's theorems found by name.

Nothing here is trusted: the kernel checks each carried proof against its carried statement.
-/
import Lean

open Lean Meta Elab Command

namespace TlsTarget

/-- What a package carries over, and to where. -/
structure Config where
  /-- Whether a module belongs to the host's extractions or their proofs whose constants have
  counterparts, carried over when they depend on one. -/
  isHost : Name → Bool
  /-- The modules that the target has by hand: nothing is carried over from them. -/
  isByHand : Name → Bool
  /-- The name a host constant has, or gets, on the target. -/
  counterpart : Name → Name
  /-- For a function of a crate whose package proves its target's functions equal to the host's,
  the target's function: a theorem `t.f.host_eq : @t.f = @f` must exist. -/
  equalOf : Name → Option Name := fun _ => none
  /-- The target's modules: its extractions and what they bind. -/
  isTarget : Name → Bool
  /-- The namespace for what is carried of another package's declarations. -/
  namespaceOf : Name → Name

structure State where
  /-- What each host constant seen so far is replaced by: itself when it is shared. -/
  seen : NameMap Name := {}
  /-- Each target function that stands for a host function equal to it, with that function. -/
  equal : NameMap Name := {}
  added : Nat := 0

abbrev M := ReaderT Config (StateRefT State MetaM)

/-- The module that declares `n`, if it is imported. -/
def moduleOf (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  return (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)

/-- The target's function for `n` when its package proves the two equal. -/
def equalTarget? (n : Name) : M (Option Name) := do
  let some t := (← read).equalOf n | return none
  if (← getEnv).contains (t ++ `host_eq) then return some t else return none

/-- A proof of `type'`, which is `type` with each function of `pairs` replaced by its target's,
from a proof of `type`: each pair's `host_eq` rewrites it back. -/
def castAlong (pairs : Array (Name × Name)) (type type' : Expr) (proof : Expr) : MetaM Expr := do
  -- Each target function `type'` names, at each choice of universes, is a variable of its own.
  let found ← IO.mkRef (#[] : Array (Expr × Name))
  let _ ← Core.transform type' (pre := fun e => do
    if let .const n _ := e then
      if let some (h, _) := pairs.find? (·.2 == n) then
        unless (← found.get).any (·.1 == e) do found.modify (·.push (e, h))
    return .continue)
  let found ← found.get
  let rec go (i : Nat) (xs : Array Expr) : MetaM Expr := do
    if h : i < found.size then
      withLocalDeclD (.mkSimple s!"f{i}") (← inferType found[i].1) fun x => go (i + 1) (xs.push x)
    else
      let body := type'.replace fun e =>
        if e.isConst then (found.findIdx? (·.1 == e)).map (xs[·]!) else none
      let motive ← mkLambdaFVars xs body
      let mut eq ← mkEqRefl motive
      for (e, _) in found do
        eq ← mkCongr eq (.const (e.constName! ++ `host_eq) e.constLevels!)
      -- `eq : motive targets = motive hosts`, and `motive hosts` is `type`.
      let hosts := found.map fun (e, h) => Expr.const h e.constLevels!
      unless ← isDefEq (motive.beta hosts) type do
        throwError "carry_over: casting along {found.map (·.1)} gives{indentExpr (motive.beta hosts)}\nand not{indentExpr type}"
      mkEqMPR eq proof
  go 0 #[]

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

/-- A theorem of another crate's package about functions that its target has equal: cast. -/
partial def castTheorem (n : Name) (info : ConstantInfo) : M Name := do
  let config ← read
  let type' ← translate info.type
  if type' == info.type then return n
  let m := config.namespaceOf .anonymous ++ privateToUserName n
  let env ← getEnv
  let m := if isReservedName env m then m ++ `carried else m
  if let some other := env.find? m then
    unless ← withTransparency .all <| isDefEq type' other.type do
      throwError "carry_over: {m} states{indentExpr other.type}\nand not{indentExpr type'}"
    return m
  let equal := (← getThe State).equal
  let pairs := type'.getUsedConstants.filterMap fun t => (equal.find? t).map (·, t)
  let ls := info.levelParams.map Level.param
  let value ← castAlong pairs info.type type' (.const n ls)
  try withOptions (Elab.async.set · false) <| addDecl <| .thmDecl ⟨⟨m, info.levelParams, type'⟩, value, [m]⟩
  catch error => throwError "carry_over: {n} doesn't cast: {error.toMessageData}"
  modifyThe State fun s => { s with added := s.added + 1 }
  return m

/-- A constructor's or a recursor's counterpart: its inductive's, under that one's name. -/
partial def componentOf (n induct : Name) : M Name := do
  let t ← visit induct
  return if t == induct then n else n.replacePrefix induct t

/-- An inductive of the proofs, such as a relation, that names a constant with a counterpart: the
same inductive over the counterparts, under the target's name. Its auxiliary definitions, such as
`casesOn`, are carried as any definition is. -/
partial def carryInductive (n : Name) (i : InductiveVal) : M Name := do
  unless i.all.length == 1 && !i.isNested do
    throwError "carry_over: {n} is a mutual or nested inductive"
  let env ← getEnv
  let some home ← moduleOf n | return n
  let config ← read
  let m := config.namespaceOf home ++ config.counterpart (privateToUserName n)
  if env.contains m then return m
  -- First with the inductive standing for itself, to see whether anything in it changes.
  modifyThe State fun s => { s with seen := s.seen.insert n n }
  let ctorTypes ← i.ctors.mapM fun c => do return (← getConstInfo c).type
  let type ← translate i.type
  let ctorTypes' ← ctorTypes.mapM translate
  if type == i.type && ctorTypes' == ctorTypes then return n
  if config.isByHand home then throwError "carry_over: {n} has no counterpart"
  modifyThe State fun s => { s with seen := s.seen.insert n m }
  let ctors ← i.ctors.mapM fun c => do
    let ci ← getConstInfo c
    return { name := c.replacePrefix n m, type := ← translate ci.type : Constructor }
  let decl := Declaration.inductDecl i.levelParams i.numParams
    [{ name := m, type := ← translate i.type, ctors }] i.isUnsafe
  try withOptions (Elab.async.set · false) <| addDecl decl
  catch error => throwError "carry_over: {n} doesn't carry over: {error.toMessageData}"
  modifyThe State fun s => { s with added := s.added + 1 }
  return m

partial def resolve (n : Name) : M Name := do
  let config ← read
  let some home ← moduleOf n | return n
  if let some t ← equalTarget? n then
    modifyThe State fun s => { s with equal := s.equal.insert t n }
    return t
  let info ← getConstInfo n
  unless config.isHost home do
    -- Another crate's theorem about functions its target has equal, or a shared constant.
    if info matches .thmInfo _ then return ← castTheorem n info
    return n
  let env ← getEnv
  let m := config.counterpart (privateToUserName n)
  unless n.isInternalDetail do
    if let some other := env.find? m then
      if info matches .thmInfo _ then
        let type ← translate info.type
        unless ← withTransparency .all <| isDefEq type other.type do
          throwError "carry_over: {m} states{indentExpr other.type}\nand not{indentExpr type}"
      return m
  match info with
  | .ctorInfo c => return ← componentOf n c.induct
  | .recInfo r => return ← componentOf n r.getMajorInduct
  | .inductInfo i => return ← carryInductive n i
  | _ => pure ()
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
        for used in ((env.find? n).map (·.getUsedConstantsAsSet)).getD {} do
          if used.isInternalDetail then continue
          let isHost := config.isHost ((← moduleOf used).getD .anonymous)
          let other := config.counterpart used
          if isHost && other != used && env.contains other then
            throwError "carry_over: {n} uses the host's {used}, not {other}"
          if let some t := config.equalOf used then
            if env.contains (t ++ `host_eq) then
              throwError "carry_over: {n} uses the host's {used}, not {t}"

/-- Carries over each theorem and every declaration it depends on. -/
def carryOver (config : Config) (theorems : Array Syntax) : TermElabM Unit := do
  checkBindings config
  let action : M Unit := do
    let mut shared := #[]
    for id in theorems do
      let n ← realizeGlobalConstNoOverload id
      if (← visit n) == n then shared := shared.push n
    -- These are about the specifications or the shared code only, and hold on the target as stated.
    unless shared.isEmpty do logInfo m!"carry_over: the target's code has no part in {shared}"
    logInfo m!"carry_over: {(← getThe State).added} declarations added"
  (action.run config).run' {}

/-- The name `n` with each `dit_state` component, the DIT guard's module where the CPU has DIT,
named `no_dit`, as a target without DIT compiles it. -/
def noDit : Name → Name
  | .str p "dit_state" => .str (noDit p) "no_dit"
  | .str p s => .str (noDit p) s
  | .num p k => .num (noDit p) k
  | .anonymous => .anonymous

/-- Whether a module has a target's code or proofs, or is a transport. -/
def isTargetSpecific (m : Name) : Bool :=
  m.components.any fun c =>
    ["Wasm32", "Simd128", "Armv7", "I686", "X86", "Carry"].any (c.toString.startsWith ·)

/-- Each crate whose package proves its functions on target `t` equal to the host's, as the code's
namespace on the host and on that target. -/
abbrev Equal := List (Name × Name)

/-- The target function for `n` among `crates`, if `n` is one of their host functions. -/
def Equal.find (crates : Equal) (n : Name) : Option Name :=
  crates.findSome? fun (h, t) =>
    if h.isPrefixOf n && !t.isPrefixOf n then some (n.replacePrefix h t) else none

end TlsTarget
