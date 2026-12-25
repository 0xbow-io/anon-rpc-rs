/-
The axiom audit. `#audit_axioms` walks every declaration of every `EccEcdsa` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and
fails the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines
below are the headline theorems; `check.sh` compares their output with `axioms.expected`, so any
new axiom shows as a change there.
-/
import EccEcdsa.Proofs.Digest
import EccEcdsa.Proofs.DerSignature
import EccEcdsa.Proofs.DerEncode
import EccEcdsa.Proofs.Nonces
import EccEcdsa.Proofs.Wasm32
import EccEcdsa.Proofs.Armv7
import EccEcdsa.Proofs.I686
import EccEcdsa.Proofs.X86

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`EccEcdsa).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no EccEcdsa declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms ecc_ecdsa.Der.decode_signature_spec
#print axioms ecc_ecdsa.Der.encode_signature_spec
#print axioms ecc_ecdsa.Digest.bitsToInt_eq
#print axioms ecc_ecdsa.Rfc.hmacSha256_eq
#print axioms ecc_ecdsa.Rfc.generate_eq
#print axioms ecc_ecdsa.Rfc.new_spec
#print axioms ecc_ecdsa.Rfc.candidate_spec
#print axioms ecc_ecdsa.Rfc.reject_spec
#print axioms ecc_ecdsa.Rfc.candidates_succ
#print axioms ecc_ecdsa.Rfc.max_candidates_eq
#print axioms ecc_ecdsa.wasm32.Der.decode_signature_spec
#print axioms ecc_ecdsa.wasm32.Der.encode_signature_spec
#print axioms ecc_ecdsa.wasm32.Rfc.new_spec
#print axioms ecc_ecdsa.wasm32.Rfc.candidate_spec
#print axioms ecc_ecdsa.wasm32.Rfc.reject_spec
#print axioms ecc_ecdsa.wasm32.Rfc.max_candidates_eq
#print axioms ecc_ecdsa.armv7.Der.decode_signature_spec
#print axioms ecc_ecdsa.armv7.Der.encode_signature_spec
#print axioms ecc_ecdsa.armv7.Rfc.new_spec
#print axioms ecc_ecdsa.armv7.Rfc.candidate_spec
#print axioms ecc_ecdsa.armv7.Rfc.reject_spec
#print axioms ecc_ecdsa.armv7.Rfc.max_candidates_eq
#print axioms ecc_ecdsa.i686.Der.decode_signature_spec
#print axioms ecc_ecdsa.i686.Der.encode_signature_spec
#print axioms ecc_ecdsa.i686.Rfc.new_spec
#print axioms ecc_ecdsa.i686.Rfc.candidate_spec
#print axioms ecc_ecdsa.i686.Rfc.reject_spec
#print axioms ecc_ecdsa.i686.Rfc.max_candidates_eq
#print axioms ecc_ecdsa.x86.Der.decode_signature_spec
#print axioms ecc_ecdsa.x86.Der.encode_signature_spec
#print axioms ecc_ecdsa.x86.Rfc.new_spec
#print axioms ecc_ecdsa.x86.Rfc.candidate_spec
#print axioms ecc_ecdsa.x86.Rfc.reject_spec
#print axioms ecc_ecdsa.x86.Rfc.max_candidates_eq
