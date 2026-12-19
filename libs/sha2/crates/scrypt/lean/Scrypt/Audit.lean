/-
The axiom audit. `#audit_axioms` walks every declaration of every `Scrypt` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import Scrypt.Funs
import Scrypt.Proofs.Salsa
import Scrypt.Proofs.RoMix
import Scrypt.Proofs.Scrypt

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Scrypt).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Scrypt declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms Scrypt.ScryptP.salsa20_8_spec
#print axioms Scrypt.ScryptP.blockMix_eq
#print axioms Scrypt.ScryptP.integerify_eq
#print axioms Scrypt.ScryptP.xor_block_spec
#print axioms Scrypt.ScryptP.masked_spec
#print axioms Scrypt.ScryptP.block_mix_spec
#print axioms Scrypt.ScryptP.block_mix_masked_spec
#print axioms Scrypt.ScryptP.block_mix_bytes
#print axioms Scrypt.ScryptP.block_mix_masked_bytes
#print axioms Scrypt.ScryptP.integerify_spec
#print axioms Scrypt.ScryptP.ro_mix_spec
#print axioms Scrypt.ScryptP.word_spec
#print axioms Scrypt.ScryptP.block_in_spec
#print axioms Scrypt.ScryptP.block_out_spec
#print axioms Scrypt.ScryptP.expand_spec
#print axioms Scrypt.ScryptP.absorb_spec
#print axioms Scrypt.ScryptP.scratch_blocks_spec
#print axioms Scrypt.ScryptP.scrypt_loop_spec
#print axioms Scrypt.ScryptP.scrypt_spec
