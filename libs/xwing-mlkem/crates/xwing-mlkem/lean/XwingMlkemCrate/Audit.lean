/-
The axiom audit. `#audit_axioms` walks every declaration of every `XwingMlkemCrate` module,
the generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import XwingMlkemCrate.Proofs.Labels
import XwingMlkemCrate.Proofs.Combiner
import XwingMlkemCrate.Proofs.Wipe
import XwingMlkemCrate.Proofs.XWing
import XwingMlkemCrate.Proofs.MlKem1024P384
import XwingMlkemCrate.Proofs.MlKem1024P384Cg

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`XwingMlkemCrate).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no XwingMlkemCrate declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

open XwingMlkemCrate

#print axioms xwing_label
#print axioms mlkem1024_p384_label
#print axioms combiner_spec
#print axioms mlkem1024_p384_combiner_spec
#print axioms wipe_u8
#print axioms first_party_x25519_ok
#print axioms xwing_from_seed_spec
#print axioms xwing_encapsulation_key_bytes_spec
#print axioms xwing_ek_from_bytes_spec
#print axioms xwing_encapsulate_derand_spec
#print axioms xwing_decapsulate_spec
#print axioms xwing_first_party_from_seed
#print axioms xwing_first_party_encapsulate_derand
#print axioms xwing_first_party_decapsulate
#print axioms decapsulate_single
#print axioms decapsulate_batch_spec
#print axioms p384_ek_from_bytes_spec
#print axioms p384_from_seed_spec
#print axioms p384_encapsulation_key_bytes_spec
#print axioms p384_encapsulation_key_spec
#print axioms p384_ek_to_bytes_spec
#print axioms p384_from_bytes_spec
#print axioms p384_encapsulate_derand_spec
#print axioms p384_decapsulate_spec
#print axioms p384_decapsulate_batch_spec
