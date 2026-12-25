/-
The axiom audit. `#audit_axioms` walks every declaration of every `Ed25519` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so any new axiom
shows as a change there.
-/
import Ed25519.Funs
import Ed25519.Proofs.EdwardsRoundtrip
import Ed25519.Proofs.Ed25519SignOk
import Ed25519.Proofs.Ed25519Secret
import Ed25519.Proofs.Ed25519Strict
import Ed25519.Wasm32.Proofs.CarryOver
import Ed25519.Armv7.Proofs.CarryOver
import Ed25519.I686.Proofs.CarryOver
import Ed25519.Simd128.Proofs.Ed25519
import Ed25519.X86.Proofs.CarryOver

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Ed25519).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Ed25519 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms
#print axioms ed25519.hash_spec
#print axioms ed25519.prune_spec
#print axioms ed25519.from_seed_spec
#print axioms ed25519.split_spec
#print axioms ed25519.verify_strict_spec
#print axioms ed25519.curve_smul_8L
#print axioms ed25519.decode_encode
#print axioms ed25519.decode_encode_strict
#print axioms ed25519.verify_spec
#print axioms ed25519.sign_unchecked_spec
#print axioms ed25519.sign_unhardened_spec
#print axioms ed25519.sign_hardened_spec
#print axioms ed25519.verifies_true_spec
#print axioms ed25519.sign_ok_spec
#print axioms ed25519.verify_strict_secret_spec
#print axioms ed25519.wasm32.CarryOver.key_of
#print axioms ed25519.wasm32.CarryOver.from_seed_key
#print axioms ed25519.wasm32.CarryOver.sign_unhardened_spec
#print axioms ed25519.wasm32.CarryOver.sign_hardened_spec
#print axioms ed25519.wasm32.CarryOver.sign_ok_spec
#print axioms ed25519.wasm32.CarryOver.verify_spec
#print axioms ed25519.wasm32.CarryOver.verify_strict_spec
#print axioms ed25519.wasm32.CarryOver.verify_strict_secret_spec
#print axioms ed25519.armv7.CarryOver.key_of
#print axioms ed25519.armv7.CarryOver.from_seed_key
#print axioms ed25519.armv7.CarryOver.sign_unhardened_spec
#print axioms ed25519.armv7.CarryOver.sign_hardened_spec
#print axioms ed25519.armv7.CarryOver.sign_ok_spec
#print axioms ed25519.armv7.CarryOver.verify_spec
#print axioms ed25519.armv7.CarryOver.verify_strict_spec
#print axioms ed25519.armv7.CarryOver.verify_strict_secret_spec
#print axioms ed25519.wasm32.simd128.from_seed_key
#print axioms ed25519.wasm32.simd128.sign_unhardened_spec
#print axioms ed25519.wasm32.simd128.sign_hardened_spec
#print axioms ed25519.wasm32.simd128.sign_ok_spec
#print axioms ed25519.wasm32.simd128.verify_spec
#print axioms ed25519.wasm32.simd128.verify_strict_spec
#print axioms ed25519.wasm32.simd128.verify_strict_secret_spec
#print axioms ed25519.x86.hash_spec
#print axioms ed25519.x86.prune_spec
#print axioms ed25519.x86.from_seed_spec
#print axioms ed25519.x86.from_seed_key
#print axioms ed25519.x86.split_spec
#print axioms ed25519.x86.verify_strict_spec
#print axioms ed25519.x86.verify_spec
#print axioms ed25519.x86.sign_unchecked_spec
#print axioms ed25519.x86.sign_unhardened_spec
#print axioms ed25519.x86.sign_hardened_spec
#print axioms ed25519.x86.verifies_true_spec
#print axioms ed25519.x86.sign_ok_spec
#print axioms ed25519.x86.verify_strict_secret_spec
#print axioms ed25519.x86.CarryOver.key_of
#print axioms ed25519.x86.CarryOver.from_seed_key
#print axioms ed25519.x86.CarryOver.from_seed_spec
#print axioms ed25519.x86.CarryOver.sign_unhardened_spec
#print axioms ed25519.x86.CarryOver.sign_hardened_spec
#print axioms ed25519.x86.CarryOver.sign_ok_spec
#print axioms ed25519.x86.CarryOver.verify_spec
#print axioms ed25519.x86.CarryOver.verify_strict_spec
#print axioms ed25519.x86.CarryOver.verify_strict_secret_spec
#print axioms ed25519.i686.CarryOver.key_of
#print axioms ed25519.i686.CarryOver.from_seed_key
#print axioms ed25519.i686.CarryOver.sign_unhardened_spec
#print axioms ed25519.i686.CarryOver.sign_hardened_spec
#print axioms ed25519.i686.CarryOver.sign_ok_spec
#print axioms ed25519.i686.CarryOver.verify_spec
#print axioms ed25519.i686.CarryOver.verify_strict_spec
#print axioms ed25519.i686.CarryOver.verify_strict_secret_spec
