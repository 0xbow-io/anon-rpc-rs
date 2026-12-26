/-
The axiom audit. `#audit_axioms` walks every declaration of every `WasmSimd128` module, collects
the axioms each depends on transitively, and fails the compile when any is not one of Lean's three
standard axioms. The `#print axioms` lines at the end are the lane theorems that the crates' kernel
proofs build on; `check.sh` compares their output with `axioms.expected`.
-/
import Lean
import WasmSimd128.Intrinsics
import WasmSimd128.Kat
import WasmSimd128.Lanes
import WasmSimd128.Lanes16

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`WasmSimd128).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no WasmSimd128 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms WasmSimd128.lane32_ofLanes32
#print axioms WasmSimd128.lane32_splat
#print axioms WasmSimd128.lane32_add
#print axioms WasmSimd128.lane32_sub
#print axioms WasmSimd128.lane32_mul
#print axioms WasmSimd128.lane32_and
#print axioms WasmSimd128.lane32_xor
#print axioms WasmSimd128.lane32_shl
#print axioms WasmSimd128.lane32_shr
#print axioms WasmSimd128.ext32
#print axioms WasmSimd128.lane32_shuffle_low
#print axioms WasmSimd128.extmul_low
#print axioms WasmSimd128.extmul_high
#print axioms WasmSimd128.lane16_ofLanes16
#print axioms WasmSimd128.lane16_splat
#print axioms WasmSimd128.lane16_add
#print axioms WasmSimd128.lane16_extadd_pairwise
#print axioms WasmSimd128.lane16_extend_low
#print axioms WasmSimd128.lane16_extend_high
#print axioms WasmSimd128.lane32_extadd_pairwise
#print axioms WasmSimd128.lane32_extmul_low16
#print axioms WasmSimd128.lane32_extmul_high16
#print axioms WasmSimd128.octet_u64x2
