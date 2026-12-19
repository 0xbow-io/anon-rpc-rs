/-
The axiom audit. `#audit_axioms` walks every declaration of every `CtWipe` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import CtWipe.Proofs.Model

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`CtWipe).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no CtWipe declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms ct_wipe.fill_spec
#print axioms ct_wipe.fill_volatile_spec
#print axioms ct_wipe.plain_wipes
#print axioms ct_wipe.default_wipes
#print axioms ct_wipe.slice_wipe
#print axioms ct_wipe.array_wipes
#print axioms ct_wipe.option_wipes
#print axioms ct_wipe.pair_wipes
#print axioms ct_wipe.triple_wipes
#print axioms ct_wipe.str_wipe
#print axioms ct_wipe.secret_wipes
#print axioms ct_wipe.secret_drop
#print axioms ct_wipe.secret_clone_from
#print axioms ct_wipe.plain_wipe_model
#print axioms ct_wipe.slice_wipe_model
#print axioms ct_wipe.array_wipe_model
