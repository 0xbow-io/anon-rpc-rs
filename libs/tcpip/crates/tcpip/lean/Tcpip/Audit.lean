/-
The axiom audit. `#audit_axioms` walks every declaration of every `Tcpip` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`.
-/
import Tcpip.Proofs.Seq
import Tcpip.Proofs.Sum

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Tcpip).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Tcpip declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms tcpip.lt_spec
#print axioms tcpip.lt_irrefl
#print axioms tcpip.lt_asymm
#print axioms tcpip.lt_add
#print axioms tcpip.lt_shift
#print axioms tcpip.lt_trans
#print axioms tcpip.le_spec
#print axioms tcpip.within_spec
#print axioms tcpip.max_spec
#print axioms tcpip.min_spec
#print axioms tcpip.halves_spec
#print axioms tcpip.fold32_spec
#print axioms tcpip.fold_spec
#print axioms tcpip.verifies_spec
#print axioms tcpip.blockSum_mod
