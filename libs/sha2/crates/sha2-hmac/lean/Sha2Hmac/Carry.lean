import Lean

/-!
# Carrying a proof from the host's extraction to another target's

A crate extracted for two targets gives two Lean copies of every function that has no `#[cfg]`, one
in each target's namespace. Inside the namespace `t`, `carry from h` proves, for each definition
`t.f` that has a counterpart `h.f`, the theorem `t.f.host_eq : @t.f = @h.f`, so a theorem about the
host's function holds of the target's after one rewrite. Two definitions with the same body are equal once the functions they
call are, so each proof replaces the calls one by one, and the kernel checks it.

A function with a `#[cfg]` differs between the two. Either a theorem named `t.f.host_eq`, stated and
proved before the command, says the two are equal, or `except` lists it as one that isn't. A function
that calls an excepted one gets `t.g.host_with` instead: `t.g` is `h.g` with the target's excepted
functions in place of the host's. Any other difference fails the command.

A crate that calls another proved crate binds that crate's functions, in its target extraction, to
the other crate's build for the same target: a definition `t.c` whose body is the other crate's
target function, where the host's code calls the other crate's host function `c'` directly. A
theorem `t.c.host_eq : @t.c = @c'`, stated and proved before the command from the other crate's
own `host_eq`, lets the host's calls of `c'` stand for the target's calls of `t.c`.
-/

open Lean Meta Elab Command

namespace Carry

structure Config where
  target : Name
  host : Name
  except : NameSet
  /-- Each host constant of another crate that a target constant binds, with that constant. -/
  bound : NameMap Name := {}

inductive Verdict where
  | equal
  | differs

abbrev CarryM := StateRefT (NameMap Verdict) MetaM

def Config.hostName? (c : Config) (n : Name) : Option Name :=
  if c.target.isPrefixOf n then some (n.replacePrefix c.target c.host) else none

/-- The target's copy of the host constant `n`, when it has one. -/
def Config.targetName? (c : Config) (env : Environment) (n : Name) : Option Name :=
  if let some t := c.bound.find? n then some t
  else if c.host.isPrefixOf n && !c.target.isPrefixOf n then
    let t := n.replacePrefix c.host c.target
    if env.contains t then some t else none
  else none

/-- The bindings of another crate's functions in the target: each theorem `t.c.host_eq : @t.c = @c'`
of the target's namespace whose right side isn't the host's copy of `t.c`. -/
def boundOf (target host : Name) : MetaM (NameMap Name) := do
  let env ← getEnv
  let found := env.constants.fold (init := #[]) fun acc n info =>
    if target.isPrefixOf n && n.components.getLast? == some `host_eq then
      match info with
      | .thmInfo t =>
        match t.type.eq? with
        | some (_, .const a _, .const b _) =>
          if a.replacePrefix target host != b && n == a ++ `host_eq then acc.push (b, a) else acc
        | _ => acc
      | _ => acc
    else acc
  return found.foldl (fun m (b, a) => m.insert b a) {}

/-- The value of a definition with the matchers Lean compiled its `match`es to unfolded, since each
copy can have matchers of its own. -/
def valueOf (n : Name) : MetaM Expr := do
  let .defnInfo d ← getConstInfo n | throwError "carry: {n} isn't a definition"
  let env ← getEnv
  Core.transform d.value (post := fun e => do
    let .const m ls := e.getAppFn | return .continue
    if isMatcherCore env m then
      let info ← getConstInfo m
      return .visit ((info.instantiateValueLevelParams! ls).beta e.getAppArgs)
    return .continue)

/-- Proofs compare equal whatever they are, so they don't take part in the comparison. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if e.hasLooseBVars then return .continue
    match e with
    | .const .. | .app .. => if ← (try isProof e catch _ => pure false) then
        return .done (.const `proof []) else return .continue
    | _ => return .continue)

/-- The host definition's body with each constant the target has a copy of replaced by a variable,
and those constants with the targets' names. -/
def abstractCalls (c : Config) (v : Expr) (k : Array (Expr × Expr) → Expr → MetaM α) : MetaM α := do
  let env ← getEnv
  let calls : Array (Name × List Level × Name) := v.foldConsts #[] fun n acc =>
    match c.targetName? env n with
    | some t => acc.push (n, [], t)
    | none => acc
  -- Each constant at each choice of universes is a variable of its own.
  let found ← IO.mkRef (#[] : Array (Expr × Expr))
  let _ ← Core.transform v (pre := fun e => do
    if let .const n ls := e then
      if let some (_, _, t) := calls.find? (·.1 == n) then
        unless (← found.get).any (·.1 == e) do
          unless ← isProof e do
            found.modify (·.push (e, .const t ls))
    return .continue)
  let pairs ← found.get
  let rec go (i : Nat) (xs : Array Expr) : MetaM α := do
    if h : i < pairs.size then
      withLocalDeclD (.mkSimple s!"f{i}") (← inferType pairs[i].1) fun x => go (i + 1) (xs.push x)
    else
      let body := v.replace fun e =>
        if e.isConst then (pairs.findIdx? (·.1 == e)).map (xs[·]!) else none
      k pairs (← mkLambdaFVars xs body)
  go 0 #[]

partial def visit (c : Config) (t : Name) : CarryM Verdict := do
  if let some v := (← get).find? t then return v
  let some h := c.hostName? t | throwError "carry: {t} isn't a name of the target"
  let finish (v : Verdict) : CarryM Verdict := do modify (·.insert t v); return v
  if (← getEnv).contains (t ++ `host_eq) then return ← finish .equal
  if (← getEnv).contains (t ++ `host_with) then return ← finish .differs
  if c.except.contains t then return ← finish .differs
  let ti ← getConstInfo t
  let hi ← getConstInfo h
  unless ← isDefEq ti.type
      (hi.type.instantiateLevelParams hi.levelParams (ti.levelParams.map .param)) do
    throwError "carry: the types of {t} and {h} differ"
  let ls := ti.levelParams.map Level.param
  let hv := (← valueOf h).instantiateLevelParams hi.levelParams ls
  let tv ← valueOf t
  let (pairs, f) ← abstractCalls c hv fun pairs f => pure (pairs, f)
  let body := f.beta (pairs.map (·.2))
  unless (← eraseProofs body) == (← eraseProofs tv) do
    -- Each copy can also name an auxiliary definition of its own, such as `read_discriminant`.
    unless ← isDefEq body tv do
      throwError "carry: {t} and {h} differ; prove {t ++ `host_eq} or except it"
  let mut proof ← mkEqRefl f
  let mut rhs := #[]
  let mut equal := true
  for (he, te) in pairs do
    match ← visit c te.constName! with
    | .equal =>
      proof ← mkCongr proof (.const (te.constName! ++ `host_eq) te.constLevels!)
      rhs := rhs.push he
    | .differs =>
      proof ← mkCongrFun proof te
      rhs := rhs.push te
      equal := false
  let (name, right) := if equal then (t ++ `host_eq, .const h ls) else (t ++ `host_with, f.beta rhs)
  addDecl <| .thmDecl {
    name, levelParams := ti.levelParams
    type := ← mkEq (.const t ls) right
    value := proof }
  finish (if equal then .equal else .differs)

/-- `carry_def f from h` carries one function of the current namespace and the ones it calls, for a
proof that needs them before the whole target is carried. -/
elab "carry_def " f:ident " from " h:ident : command => do
  let target ← getCurrNamespace
  liftTermElabM do
    let bound ← boundOf target h.getId
    discard <| (visit { target, host := h.getId, except := {}, bound } (target ++ f.getId)).run {}

/-- `carry from h except f, g` carries every function of the current namespace: see the module's
documentation. -/
elab "carry " "from " h:ident " except " es:ident,* : command => do
  let target ← getCurrNamespace
  liftTermElabM do
    let c : Config :=
      { target, host := h.getId
        except := es.getElems.foldl (fun s e => s.insert (target ++ e.getId)) {}
        bound := ← boundOf target h.getId }
    let env ← getEnv
    let names := env.constants.map₁.fold (init := #[]) fun acc n info =>
      match info, c.hostName? n with
      | .defnInfo _, some h =>
        if env.contains h && !isMatcherCore env n && !n.isInternal then acc.push n else acc
      | _, _ => acc
    if names.isEmpty then throwError "carry: {target} has no definition of {c.host}'s"
    let ((), verdicts) ← (names.forM fun n => discard (visit c n)).run {}
    let differing := verdicts.toList.countP fun (_, v) => v matches .differs
    logInfo m!"carry: {names.size} definitions of {target}, all the host's but the {differing} that \
      reach an excepted one"

end Carry
