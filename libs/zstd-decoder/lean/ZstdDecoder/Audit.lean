/-
The axiom audit. `#audit_axioms` walks every declaration of every `ZstdDecoder` module, the
generated `Types` and `Funs` and private lemmas included, collects the axioms each depends on
transitively, and fails the compile when any is not one of Lean's three standard axioms. The
`#print axioms` lines below are the headline theorems; `check.sh` compares their output with
`axioms.expected`, so a new axiom is a visible change.
-/

import ZstdDecoder.Proofs.Header
import ZstdDecoder.Proofs.Spread

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`ZstdDecoder).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no ZstdDecoder declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms zstd_decoder.read_spec
#print axioms zstd_decoder.read_total
#print axioms zstd_decoder.spec.table_count
#print axioms zstd_decoder.spec.table_low
#print axioms zstd_decoder.spec.table_visit
#print axioms zstd_decoder.lay_out_spec
#print axioms zstd_decoder.scatter_spec
#print axioms zstd_decoder.spread_spec
#print axioms zstd_decoder.spread_rfc
