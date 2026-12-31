/-
The axiom audit. `#audit_axioms` walks every declaration of every `AesGcmSiv` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import AesGcmSiv.Funs
import AesGcmSiv.Proofs.Vec
import AesGcmSiv.X86.Funs
import AesGcmSiv.Proofs.X86.Vec
import AesGcmSiv.Wasm32.Funs
import AesGcmSiv.Proofs.Wasm32.Vec
import AesGcmSiv.Armv7.Funs
import AesGcmSiv.Proofs.Armv7.Vec
import AesGcmSiv.I686.Funs
import AesGcmSiv.Proofs.I686.Vec
import AesGcmSiv.Android.Funs
import AesGcmSiv.Proofs.Android.Vec

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`AesGcmSiv).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no AesGcmSiv declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms AesGcmSiv.Host.new_spec
#print axioms AesGcmSiv.Host.record_spec
#print axioms AesGcmSiv.Host.tag_spec
#print axioms AesGcmSiv.Host.ctr_spec
#print axioms AesGcmSiv.Host.check_lengths_spec
#print axioms AesGcmSiv.Host.ctr_ctr
#print axioms AesGcmSiv.Host.decrypt_encrypt
#print axioms AesGcmSiv.Host.seal_spec
#print axioms AesGcmSiv.Host.open_spec
#print axioms AesGcmSiv.Host.open_unauthentic
#print axioms AesGcmSiv.Host.seal_too_long
#print axioms AesGcmSiv.Host.open_too_long
#print axioms AesGcmSiv.Host.open_seal
#print axioms AesGcmSiv.Host.seal_vec_spec
#print axioms AesGcmSiv.Host.open_vec_spec
#print axioms AesGcmSiv.X86.new_spec
#print axioms AesGcmSiv.X86.record_spec
#print axioms AesGcmSiv.X86.tag_spec
#print axioms AesGcmSiv.X86.ctr_spec
#print axioms AesGcmSiv.X86.seal_spec
#print axioms AesGcmSiv.X86.open_spec
#print axioms AesGcmSiv.X86.open_unauthentic
#print axioms AesGcmSiv.X86.seal_too_long
#print axioms AesGcmSiv.X86.open_too_long
#print axioms AesGcmSiv.X86.open_seal
#print axioms AesGcmSiv.X86.seal_vec_spec
#print axioms AesGcmSiv.X86.open_vec_spec
#print axioms AesGcmSiv.Wasm32.new_spec
#print axioms AesGcmSiv.Wasm32.record_spec
#print axioms AesGcmSiv.Wasm32.tag_spec
#print axioms AesGcmSiv.Wasm32.ctr_spec
#print axioms AesGcmSiv.Wasm32.seal_spec
#print axioms AesGcmSiv.Wasm32.open_spec
#print axioms AesGcmSiv.Wasm32.open_unauthentic
#print axioms AesGcmSiv.Wasm32.seal_too_long
#print axioms AesGcmSiv.Wasm32.open_too_long
#print axioms AesGcmSiv.Wasm32.open_seal
#print axioms AesGcmSiv.Wasm32.seal_vec_spec
#print axioms AesGcmSiv.Wasm32.open_vec_spec
#print axioms AesGcmSiv.Armv7.new_spec
#print axioms AesGcmSiv.Armv7.record_spec
#print axioms AesGcmSiv.Armv7.tag_spec
#print axioms AesGcmSiv.Armv7.ctr_spec
#print axioms AesGcmSiv.Armv7.seal_spec
#print axioms AesGcmSiv.Armv7.open_spec
#print axioms AesGcmSiv.Armv7.open_unauthentic
#print axioms AesGcmSiv.Armv7.seal_too_long
#print axioms AesGcmSiv.Armv7.open_too_long
#print axioms AesGcmSiv.Armv7.open_seal
#print axioms AesGcmSiv.Armv7.seal_vec_spec
#print axioms AesGcmSiv.Armv7.open_vec_spec
#print axioms AesGcmSiv.I686.new_spec
#print axioms AesGcmSiv.I686.record_spec
#print axioms AesGcmSiv.I686.tag_spec
#print axioms AesGcmSiv.I686.ctr_spec
#print axioms AesGcmSiv.I686.seal_spec
#print axioms AesGcmSiv.I686.open_spec
#print axioms AesGcmSiv.I686.open_unauthentic
#print axioms AesGcmSiv.I686.seal_too_long
#print axioms AesGcmSiv.I686.open_too_long
#print axioms AesGcmSiv.I686.open_seal
#print axioms AesGcmSiv.I686.seal_vec_spec
#print axioms AesGcmSiv.I686.open_vec_spec
#print axioms AesGcmSiv.Android.new_spec
#print axioms AesGcmSiv.Android.record_spec
#print axioms AesGcmSiv.Android.tag_spec
#print axioms AesGcmSiv.Android.ctr_spec
#print axioms AesGcmSiv.Android.seal_spec
#print axioms AesGcmSiv.Android.open_spec
#print axioms AesGcmSiv.Android.open_unauthentic
#print axioms AesGcmSiv.Android.seal_too_long
#print axioms AesGcmSiv.Android.open_too_long
#print axioms AesGcmSiv.Android.open_seal
#print axioms AesGcmSiv.Android.seal_vec_spec
#print axioms AesGcmSiv.Android.open_vec_spec
