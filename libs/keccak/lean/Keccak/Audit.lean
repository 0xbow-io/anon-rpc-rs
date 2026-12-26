/-
The axiom audit. `#audit_axioms` walks every declaration of every `Keccak` module, collects the
axioms each depends on transitively, and fails the compile when any is not one of Lean's three
standard axioms. The `#print axioms` lines below are the theorems the compiled code relies on:
the `@[csimp]` lemmas, through which every runner evaluates the lane-level permutation in place of
the spec's. `check.sh` compares their output with `axioms.expected`, so a new axiom is a visible
change.
-/
import Lean
import Keccak

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Keccak).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Keccak declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms Keccak.Spec.w_eq_wTable
#print axioms Keccak.Spec.rhoOffsets_eq_table2
#print axioms Keccak.Lanes.bit_eq_bitFast
#print axioms Keccak.Lanes.keccakP_ofLanes
#print axioms Keccak.Lanes.keccakP_eq_keccakPFast
#print axioms Keccak.Lanes.keccakF_eq_keccakFFast
#print axioms Keccak.Lanes.keccakP1600_eq_keccakP1600Fast
#print axioms Keccak.Lanes.squeeze_ofLanes
#print axioms Keccak.Lanes.keccakC_eq_keccakCL
#print axioms Keccak.Lanes.h2b_eq_h2bFast
#print axioms Keccak.Lanes.b2h_eq_b2hFast
-- SP 800-185 on byte strings, the statements keccak-kmac's proof meets.
#print axioms Keccak.Sp800185Bytes.leftEncode_bytes
#print axioms Keccak.Sp800185Bytes.rightEncode_bytes
#print axioms Keccak.Sp800185Bytes.encodeString_bytes
#print axioms Keccak.Sp800185Bytes.bytepad_bytes
#print axioms Keccak.Sp800185Bytes.cshake128_bytes
#print axioms Keccak.Sp800185Bytes.cshake128_bytes_empty
#print axioms Keccak.Sp800185Bytes.cshake256_bytes
#print axioms Keccak.Sp800185Bytes.cshake256_bytes_empty
#print axioms Keccak.Sp800185Bytes.kmac128_bytes
#print axioms Keccak.Sp800185Bytes.kmac256_bytes
#print axioms Keccak.Sp800185Bytes.kmacxof128_bytes
#print axioms Keccak.Sp800185Bytes.kmacxof256_bytes
#print axioms Keccak.SpongeBytes.hash_eq
#print axioms Keccak.SpongeBytes.sha3_224_hash
#print axioms Keccak.SpongeBytes.sha3_256_hash
#print axioms Keccak.SpongeBytes.sha3_384_hash
#print axioms Keccak.SpongeBytes.sha3_512_hash
#print axioms Keccak.SpongeBytes.shake128_hash
#print axioms Keccak.SpongeBytes.shake256_hash
#print axioms Keccak.SpongeBytes.keccak256_hash
#print axioms Keccak.SpongeBytes.cshake128_hash
#print axioms Keccak.SpongeBytes.cshake256_hash
#print axioms Keccak.SpongeBytes.kmac128_hash
#print axioms Keccak.SpongeBytes.kmac256_hash
#print axioms Keccak.SpongeBytes.kmacxof128_hash
#print axioms Keccak.SpongeBytes.kmacxof256_hash
