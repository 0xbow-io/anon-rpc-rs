/-
The axiom audit. `#audit_axioms` walks every declaration of every `AnonRpcTor` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below
are the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom
is a visible change.
-/
import AnonRpcTor.Proofs.Cell

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`AnonRpcTor).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no AnonRpcTor declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms


#print axioms AnonRpcTor.Proofs.u8_spec
#print axioms AnonRpcTor.Proofs.u16_spec
#print axioms AnonRpcTor.Proofs.u32_spec
#print axioms AnonRpcTor.Proofs.u64_spec
#print axioms AnonRpcTor.Proofs.take_spec
#print axioms AnonRpcTor.Proofs.array_spec
#print axioms AnonRpcTor.Proofs.rest_spec
#print axioms AnonRpcTor.Proofs.decode_total_spec
#print axioms AnonRpcTor.Proofs.decode_spec
#print axioms AnonRpcTor.Proofs.encode_fixed_spec
#print axioms AnonRpcTor.Proofs.encode_var_spec
#print axioms AnonRpcTor.Proofs.decode_encode_fixed
#print axioms AnonRpcTor.Proofs.decode_encode_var
#print axioms AnonRpcTor.Spec.frame_prefix_pending
#print axioms AnonRpcTor.Spec.frame_append
#print axioms AnonRpcTor.Spec.frame_used_le
#print axioms AnonRpcTor.Spec.accept_allowed
