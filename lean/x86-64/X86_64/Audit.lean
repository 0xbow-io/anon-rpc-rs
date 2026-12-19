/-
The axiom audit. `#audit_axioms` walks every declaration of every `X86_64` module, collects the
axioms each depends on transitively, and fails the compile when any is not one of Lean's three
standard axioms. The `#print axioms` lines at the end are the lane theorems the kernel proofs in
aes-gcm and sha2-hmac build on; `check.sh` compares their output with `axioms.expected`.
-/
import Lean
import X86_64.Intrinsics
import X86_64.Lanes
import X86_64.ShaLanes

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`X86_64).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no X86_64 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms X86_64.AESENC_eq
#print axioms X86_64.AESENCLAST_eq
#print axioms X86_64.PCLMUL128_getLsbD
#print axioms X86_64.set_epi64x_low
#print axioms X86_64.set_epi64x_high
#print axioms X86_64.set_epi32_lanes
#print axioms X86_64.add_epi32_lanes
#print axioms X86_64.shuffle_epi32_0e
#print axioms X86_64.shuffle_epi32_b1
#print axioms X86_64.shuffle_epi32_1b
#print axioms X86_64.shuffle_epi8_swap
#print axioms X86_64.alignr_epi8_4
#print axioms X86_64.alignr_epi8_8
#print axioms X86_64.blend_epi16_f0
#print axioms X86_64.extract_epi32_0
#print axioms X86_64.extract_epi32_1
#print axioms X86_64.extract_epi32_2
#print axioms X86_64.extract_epi32_3
#print axioms X86_64.sha256rnds2_lanes
#print axioms X86_64.sha256msg1_lanes
#print axioms X86_64.sha256msg2_lanes
