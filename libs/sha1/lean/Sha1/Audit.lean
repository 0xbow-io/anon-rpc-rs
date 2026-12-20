/-
The axiom audit. `#audit_axioms` walks every declaration of every `Sha1` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change. `FunsExternal`'s `cpuHasSha1` and `kernelCompress` are opaque constants, not
axioms: the theorems about the FEAT_SHA1 path take `KernelOk` as a hypothesis instead.
-/
import Sha1.Proofs.Hash

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Sha1).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Sha1 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms Sha1.portable_spec
#print axioms Sha1.portable_bytes_spec
#print axioms Sha1.compress_portable_spec
#print axioms Sha1.compress_spec
#print axioms Sha1.new_spec
#print axioms Sha1.update_spec
#print axioms Sha1.finalize_spec
#print axioms Sha1.update_finalize_spec
#print axioms Sha1.sha1_spec
#print axioms Sha1.SpecBytes.sha1_eq
#print axioms Sha1.SpecBytes.sha1Compress_eq
