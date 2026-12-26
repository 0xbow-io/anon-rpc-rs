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
  /-- The name a constant of a host module has, or gets, on the target, by its module. -/
  counterpart : Name → Name → Name
  /-- For a constant of another package, by its module, the target's constant that stands for it,
  if the target has one. When `t.host_eq : @t = @c` exists the two are equal, and theorems about
  `c` are cast along it; otherwise `t` is that package's own constant for the target, and a theorem
  `t` must state what `c` states of the target. -/
  targetOf : Name → Name → Option Name := fun _ _ => none
  /-- The namespaces where other packages put what they carried of a third's declarations. -/
  elsewhere : List Name := []
  /-- The target's modules: its extractions and what they bind. -/
  isTarget : Name → Bool
  /-- The namespace for what is carried of another package's declarations. -/
  namespaceOf : Name → Name

/-- What the carry reads: the configuration, and the premise `h32` when the target has one. -/
structure Context where
  config : Config
  /-- A variable for the premise that the target's theorems may take, `numBits = 32` on a 32-bit
  target: a target theorem whose first binder is `h32` of its type takes it, and so does every
  declaration carried over that comes to use one. -/
  premise : Option Expr := none

structure State where
  /-- What each host constant seen so far is replaced by, itself when it is shared, and whether it
  takes the premise. -/
  seen : NameMap (Name × Bool) := {}
  /-- Each target function that stands for a host function equal to it, with that function. -/
  equal : NameMap Name := {}
  added : Nat := 0

abbrev M := ReaderT Context (StateRefT State MetaM)

/-- The module that declares `n`, if it is imported. -/
def moduleOf (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  return (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)

/-- `e'` with each target function of `pairs` it names replaced by its host function, and a proof
that the two are equal: each pair's `host_eq` rewrites one into the other. -/
def congrAlong (pairs : Array (Name × Name)) (e' : Expr) : MetaM (Expr × Expr) := do
  -- Each target function `e'` names, at each choice of universes, is a variable of its own.
  let found ← IO.mkRef (#[] : Array (Expr × Name))
  let _ ← Core.transform e' (pre := fun e => do
    if let .const n _ := e then
      if let some (h, _) := pairs.find? (·.2 == n) then
        unless (← found.get).any (·.1 == e) do found.modify (·.push (e, h))
    return .continue)
  let found ← found.get
  let rec go (i : Nat) (xs : Array Expr) : MetaM (Expr × Expr) := do
    if h : i < found.size then
      withLocalDeclD (.mkSimple s!"f{i}") (← inferType found[i].1) fun x => go (i + 1) (xs.push x)
    else
      let body := e'.replace fun e =>
        if e.isConst then (found.findIdx? (·.1 == e)).map (xs[·]!) else none
      let motive ← mkLambdaFVars xs body
      let mut eq ← mkEqRefl motive
      for (e, _) in found do
        eq ← mkCongr eq (.const (e.constName! ++ `host_eq) e.constLevels!)
      let hosts := found.map fun (e, h) => Expr.const h e.constLevels!
      return (motive.beta hosts, eq)
  go 0 #[]

/-- A proof of `type'`, which is `type` with each function of `pairs` replaced by its target's,
from a proof of `type`. -/
def castAlong (pairs : Array (Name × Name)) (type type' : Expr) (proof : Expr) : MetaM Expr := do
  let (host, eq) ← congrAlong pairs type'
  -- `eq : type' = host`, and `host` is `type`.
  unless ← isDefEq host type do
    throwError "carry_over: casting gives{indentExpr host}\nand not{indentExpr type}"
  mkEqMPR eq proof

/-- Whether the target's constant `t` takes the premise, and its statement past it. -/
def premised (t : ConstantInfo) : M (Bool × Expr) := do
  let some h := (← read).premise | return (false, t.type)
  if let .forallE `h32 d b _ := t.type then
    if ← isDefEq d (← inferType h) then return (true, b.instantiate1 h)
  return (false, t.type)

/-- A declaration's type and value over the premise, if they use it. -/
def overPremise (type value : Expr) : M (Expr × Expr × Bool) := do
  let some h := (← read).premise | return (type, value, false)
  unless type.containsFVar h.fvarId! || value.containsFVar h.fvarId! do
    return (type, value, false)
  let d ← inferType h
  return (.forallE `h32 d (type.abstract #[h]) .default,
    .lam `h32 d (value.abstract #[h]) .default, true)

/-- Whether `t.host_eq` exists and states `@t = @n`. -/
def equalsHost (t n : Name) : MetaM Bool := do
  let some e := (← getEnv).find? (t ++ `host_eq) | return false
  let some (_, l, r) := e.type.eq? | return false
  return l.isConstOf t && r.isConstOf n

/-- The first of `m` and its places in `elsewhere` that the environment has. -/
def findCounterpart (m : Name) : M (Option ConstantInfo) := do
  let env ← getEnv
  for c in m :: (← read).config.elsewhere.map (· ++ m) do
    if let some info := env.find? c then return some info
  return none

mutual

/-- `e` with every constant replaced. -/
partial def translate (e : Expr) : M Expr :=
  Core.transform e (pre := fun
    | .const n ls => do
      let (m, p) ← visit n
      let c := Expr.const m ls
      match p, (← read).premise with
      | true, some h => return .done (mkApp c h)
      | _, _ => return .done c
    | .proj n i b => return .continue (some (.proj (← visit n).1 i b))
    | _ => return .continue)

/-- The constant that stands for `n` on the target, and whether it takes the premise. -/
partial def visit (n : Name) : M (Name × Bool) := do
  if let some m := (← getThe State).seen.find? n then return m
  let m ← resolve n
  modifyThe State fun s => { s with seen := s.seen.insert n m }
  return m

/-- Checks that the target's theorem `other` states what `n` states, translated. -/
partial def checkStates (n : Name) (info : ConstantInfo) (other : ConstantInfo) : M Bool := do
  let type ← translate info.type
  let (p, stated) ← premised other
  unless ← withTransparency .all <| isDefEq type stated do
    throwError "carry_over: {other.name} states{indentExpr stated}\nand not, as {n} does,{indentExpr type}"
  return p

/-- A theorem of another crate's package about functions that its target has equal: cast. -/
partial def castTheorem (n : Name) (info : ConstantInfo) : M (Name × Bool) := do
  let config := (← read).config
  let type' ← translate info.type
  if type' == info.type then return (n, false)
  let m := config.namespaceOf .anonymous ++ privateToUserName n
  let env ← getEnv
  let m := if isReservedName env m then m ++ `carried else m
  if let some other := env.find? m then return (m, ← checkStates n info other)
  let equal := (← getThe State).equal
  let pairs := type'.getUsedConstants.filterMap fun t => (equal.find? t).map (·, t)
  let ls := info.levelParams.map Level.param
  let value ← castAlong pairs info.type type' (.const n ls)
  let (type', value, p) ← overPremise type' value
  try withOptions (Elab.async.set · false) <| addDecl <| .thmDecl ⟨⟨m, info.levelParams, type'⟩, value, [m]⟩
  catch error => throwError "carry_over: {n} doesn't cast: {error.toMessageData}"
  modifyThe State fun s => { s with added := s.added + 1 }
  return (m, p)

/-- A definition of another crate's package over functions that its target has equal, such as an
abbreviation for a trait instance: the same definition over the target's, proven equal to it. -/
partial def equalDefinition (n : Name) (d : DefinitionVal) : M (Name × Bool) := do
  let type' ← translate d.type
  let value' ← translate d.value
  if type' == d.type && value' == d.value then return (n, false)
  -- A type over another crate's facts, such as a literal's proof, that the target restates.
  unless ← isDefEq type' d.type do
    throwError "carry_over: {n}, of another package, has a type that names the target's constants:{indentExpr type'}"
  let m := (← read).config.namespaceOf .anonymous ++ privateToUserName n
  let env ← getEnv
  let m := if isReservedName env m then m ++ `carried else m
  if env.contains m then return (m, false)
  if let some h := (← read).premise then
    if value'.containsFVar h.fvarId! then throwError "carry_over: {n} would take the premise"
  let equal := (← getThe State).equal
  let pairs := value'.getUsedConstants.filterMap fun t => (equal.find? t).map (·, t)
  let (host, eq) ← congrAlong pairs value'
  unless ← isDefEq host d.value do
    throwError "carry_over: {n}, of another package, names a constant of the target's that isn't equal to the host's"
  let ls := d.levelParams.map Level.param
  try
    withOptions (Elab.async.set · false) do
      addDecl <| .defnDecl ⟨⟨m, d.levelParams, d.type⟩, value', d.hints, d.safety, [m]⟩
      let eqType ← mkEq (.const m ls) (.const n ls)
      addDecl <| .thmDecl ⟨⟨m ++ `host_eq, d.levelParams, eqType⟩, eq, [m ++ `host_eq]⟩
  catch error => throwError "carry_over: {n} doesn't carry over: {error.toMessageData}"
  setReducibilityStatus m (← getReducibilityStatus n)
  modifyThe State fun s => { s with added := s.added + 2, equal := s.equal.insert m n }
  return (m, false)

/-- A constructor's or a recursor's counterpart: its inductive's, under that one's name. -/
partial def componentOf (n induct : Name) : M (Name × Bool) := do
  let t := (← visit induct).1
  return (if t == induct then n else n.replacePrefix induct t, false)

/-- An inductive of the proofs, such as a relation, that names a constant with a counterpart: the
same inductive over the counterparts, under the target's name. Its auxiliary definitions, such as
`casesOn`, are carried as any definition is. -/
partial def carryInductive (n home : Name) (i : InductiveVal) : M (Name × Bool) := do
  unless i.all.length == 1 && !i.isNested do
    throwError "carry_over: {n} is a mutual or nested inductive"
  let env ← getEnv
  let config := (← read).config
  let m := config.namespaceOf home ++ config.counterpart home (privateToUserName n)
  if env.contains m then return (m, false)
  -- First with the inductive standing for itself, to see whether anything in it changes.
  modifyThe State fun s => { s with seen := s.seen.insert n (n, false) }
  let ctorTypes ← i.ctors.mapM fun c => do return (← getConstInfo c).type
  let type ← translate i.type
  let ctorTypes' ← ctorTypes.mapM translate
  if type == i.type && ctorTypes' == ctorTypes then return (n, false)
  if config.isByHand home then throwError "carry_over: {n} has no counterpart"
  if let some h := (← read).premise then
    if (ctorTypes'.any (·.containsFVar h.fvarId!)) then
      throwError "carry_over: {n} would take the premise"
  modifyThe State fun s => { s with seen := s.seen.insert n (m, false) }
  let ctors ← i.ctors.mapM fun c => do
    let ci ← getConstInfo c
    return { name := c.replacePrefix n m, type := ← translate ci.type : Constructor }
  let decl := Declaration.inductDecl i.levelParams i.numParams
    [{ name := m, type := ← translate i.type, ctors }] i.isUnsafe
  try withOptions (Elab.async.set · false) <| addDecl decl
  catch error => throwError "carry_over: {n} doesn't carry over: {error.toMessageData}"
  modifyThe State fun s => { s with added := s.added + 1 }
  return (m, false)

partial def resolve (n : Name) : M (Name × Bool) := do
  let config := (← read).config
  let some home ← moduleOf n | return (n, false)
  let info ← getConstInfo n
  unless config.isHost home do
    if let some t := config.targetOf home n then
      if let some other ← findCounterpart t then
        if ← equalsHost other.name n then
          modifyThe State fun s => { s with equal := s.equal.insert other.name n }
          return (other.name, false)
        if info matches .thmInfo _ then return (other.name, ← checkStates n info other)
        return (other.name, (← premised other).1)
    -- Another crate's theorem about functions its target has equal, or a shared constant.
    if info matches .thmInfo _ then return ← castTheorem n info
    if let .defnInfo d := info then return ← equalDefinition n d
    return (n, false)
  let m := config.counterpart home (privateToUserName n)
  unless n.isInternalDetail || m == n do
    if let some other ← findCounterpart m then
      if info matches .thmInfo _ then return (other.name, ← checkStates n info other)
      return (other.name, (← premised other).1)
  match info with
  | .ctorInfo c => return ← componentOf n c.induct
  | .recInfo r => return ← componentOf n r.getMajorInduct
  | .inductInfo i => return ← carryInductive n home i
  | _ => pure ()
  let type ← translate info.type
  let some value := info.value? (allowOpaque := true) | do
    unless type == info.type do throwError "carry_over: {n} has no counterpart"
    return (n, false)
  let value' ← translate value
  if type == info.type && value' == value then return (n, false)
  if config.isByHand home then
    unless n.isInternalDetail do
      throwError "carry_over: {n} has no counterpart"
  let m := config.namespaceOf home ++ m
  let env ← getEnv
  let m := if isReservedName env m || env.contains m then m ++ `carried else m
  if env.contains m then return (m, (← premised (← getConstInfo m)).1)
  let (type, value', p) ← overPremise type value'
  let base : ConstantVal := ⟨m, info.levelParams, type⟩
  let declaration ← match info with
    | .thmInfo _ => pure <| Declaration.thmDecl ⟨base, value', [m]⟩
    | .defnInfo d => pure <| Declaration.defnDecl ⟨base, value', d.hints, d.safety, [m]⟩
    | _ => throwError "carry_over: {n} is neither a theorem nor a definition"
  try withOptions (Elab.async.set · false) <| addDecl declaration
  catch error => throwError "carry_over: {n} doesn't carry over: {error.toMessageData}"
  if info matches .defnInfo _ then setReducibilityStatus m (← getReducibilityStatus n)
  modifyThe State fun s => { s with added := s.added + 1 }
  return (m, p)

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
          let home := (← moduleOf used).getD .anonymous
          if config.isHost home then
            let other := config.counterpart home used
            if other != used && env.contains other then
              throwError "carry_over: {n} uses the host's {used}, not {other}"
          else if let some t := config.targetOf home used then
            if t != used && env.contains t then
              throwError "carry_over: {n} uses the host's {used}, not {t}"

/-- Carries over each theorem and every declaration it depends on, with `premise`, if given, as
the premise that target theorems may take. -/
def carryOver (config : Config) (theorems : Array Syntax) (premise : Option Syntax := none) :
    TermElabM Unit := do
  checkBindings config
  let action : M Unit := do
    let mut shared := #[]
    for id in theorems do
      let n ← realizeGlobalConstNoOverload id
      if (← visit n).1 == n then shared := shared.push n
    -- These are about the specifications or the shared code only, and hold on the target as stated.
    unless shared.isEmpty do logInfo m!"carry_over: the target's code has no part in {shared}"
    logInfo m!"carry_over: {(← getThe State).added} declarations added"
  match premise with
  | none => (action.run { config }).run' {}
  | some p =>
    let type ← Term.elabType p
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    if type.hasMVar then throwError "carry_over: the premise {type} is not fully elaborated"
    withLocalDeclD `h32 type fun h => (action.run { config, premise := some h }).run' {}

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
