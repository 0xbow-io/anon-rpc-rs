/-
The axiom audit. `#audit_axioms` walks every declaration of every `X25519` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so any new axiom
shows as a change there.
-/
import X25519.Funs
import X25519.Proofs.LadderX25519
import X25519.Proofs.X25519Batch
import X25519.Proofs.X25519Contributory
import X25519.Proofs.X25519Group
import X25519.Proofs.UnclampedGroup
import X25519.Wasm32.Proofs.CarryOver
import X25519.Armv7.Proofs.CarryOver
import X25519.X86.Proofs.CarryOver
import X25519.I686.Proofs.CarryOver
import X25519.Simd128.Proofs.LanesBatch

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
    unless (`X25519).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no X25519 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms
#print axioms x25519.x25519_spec
#print axioms x25519.x25519_base_spec
#print axioms x25519.rfcLadder_montU
#print axioms x25519.x25519_group
#print axioms x25519.x25519_base_rfc_spec
#print axioms x25519.invert_batch_spec
#print axioms x25519.run_chunk_spec
#print axioms x25519.x25519_batch_in_place_spec
#print axioms x25519.x25519_batch_spec
#print axioms x25519.x25519_batch_array_spec
#print axioms x25519.is_contributory_spec
#print axioms x25519.x25519_integer_spec
#print axioms x25519.x25519_unclamped_spec
#print axioms x25519.x25519_base_unclamped_spec
#print axioms x25519.cofactor_integer_spec
#print axioms x25519.clamped_chain_new_spec
#print axioms x25519.clamped_chain_blind_spec
#print axioms x25519.clamped_chain_x25519_spec
#print axioms x25519.clamped_chain_drop_spec
#print axioms x25519.x25519_integer_group
#print axioms x25519.x25519_unclamped_group
#print axioms x25519.x25519_base_unclamped_group
#print axioms x25519.clamped_chain_group
#print axioms x25519.clamped_chain_matches_chain
#print axioms x25519.clamped_chain_new_chain
#print axioms x25519.clamped_chain_blind_chain
#print axioms x25519.wasm32.CarryOver.x25519_spec
#print axioms x25519.wasm32.CarryOver.x25519_base_spec
#print axioms x25519.wasm32.CarryOver.x25519_base_rfc_spec
#print axioms x25519.wasm32.CarryOver.batch_of
#print axioms x25519.wasm32.CarryOver.x25519_batch_in_place_spec
#print axioms x25519.wasm32.CarryOver.x25519_batch_spec
#print axioms x25519.wasm32.CarryOver.x25519_batch_array_spec
#print axioms x25519.wasm32.CarryOver.is_contributory_spec
#print axioms x25519.wasm32.CarryOver.x25519_integer_spec
#print axioms x25519.wasm32.CarryOver.x25519_unclamped_spec
#print axioms x25519.wasm32.CarryOver.x25519_base_unclamped_spec
#print axioms x25519.wasm32.CarryOver.cofactor_integer_spec
#print axioms x25519.wasm32.CarryOver.clamped_chain_new_spec
#print axioms x25519.wasm32.CarryOver.clamped_chain_blind_spec
#print axioms x25519.wasm32.CarryOver.clamped_chain_x25519_spec
#print axioms x25519.wasm32.CarryOver.clamped_chain_drop_spec
#print axioms x25519.wasm32.CarryOver.x25519_integer_group
#print axioms x25519.wasm32.CarryOver.x25519_unclamped_group
#print axioms x25519.wasm32.CarryOver.x25519_base_unclamped_group
#print axioms x25519.wasm32.CarryOver.clamped_chain_group
#print axioms x25519.wasm32.CarryOver.clamped_chain_matches_chain
#print axioms x25519.wasm32.CarryOver.clamped_chain_new_chain
#print axioms x25519.wasm32.CarryOver.clamped_chain_blind_chain
#print axioms x25519.armv7.CarryOver.x25519_spec
#print axioms x25519.armv7.CarryOver.x25519_base_spec
#print axioms x25519.armv7.CarryOver.x25519_base_rfc_spec
#print axioms x25519.armv7.CarryOver.batch_of
#print axioms x25519.armv7.CarryOver.x25519_batch_in_place_spec
#print axioms x25519.armv7.CarryOver.x25519_batch_spec
#print axioms x25519.armv7.CarryOver.x25519_batch_array_spec
#print axioms x25519.armv7.CarryOver.is_contributory_spec
#print axioms x25519.armv7.CarryOver.x25519_integer_spec
#print axioms x25519.armv7.CarryOver.x25519_unclamped_spec
#print axioms x25519.armv7.CarryOver.x25519_base_unclamped_spec
#print axioms x25519.armv7.CarryOver.cofactor_integer_spec
#print axioms x25519.armv7.CarryOver.clamped_chain_new_spec
#print axioms x25519.armv7.CarryOver.clamped_chain_blind_spec
#print axioms x25519.armv7.CarryOver.clamped_chain_x25519_spec
#print axioms x25519.armv7.CarryOver.clamped_chain_drop_spec
#print axioms x25519.armv7.CarryOver.x25519_integer_group
#print axioms x25519.armv7.CarryOver.x25519_unclamped_group
#print axioms x25519.armv7.CarryOver.x25519_base_unclamped_group
#print axioms x25519.armv7.CarryOver.clamped_chain_group
#print axioms x25519.armv7.CarryOver.clamped_chain_matches_chain
#print axioms x25519.armv7.CarryOver.clamped_chain_new_chain
#print axioms x25519.armv7.CarryOver.clamped_chain_blind_chain
#print axioms x25519.wasm32.simd128.lanes_mul_spec
#print axioms x25519.wasm32.simd128.lanes_square_spec
#print axioms x25519.wasm32.simd128.lanes_mul_a24_spec
#print axioms x25519.wasm32.simd128.lanes_add_spec
#print axioms x25519.wasm32.simd128.lanes_sub_spec
#print axioms x25519.wasm32.simd128.lanes_swap_spec
#print axioms x25519.wasm32.simd128.from_elements_spec
#print axioms x25519.wasm32.simd128.to_elements_spec
#print axioms x25519.wasm32.simd128.lanes_ladder_spec
#print axioms x25519.wasm32.simd128.lane_ladders_spec
#print axioms x25519.wasm32.simd128.run_chunk_spec
#print axioms x25519.wasm32.simd128.x25519_batch_in_place_spec
#print axioms x25519.wasm32.simd128.x25519_batch_spec
#print axioms x25519.wasm32.simd128.x25519_batch_array_spec
#print axioms x25519.i686.CarryOver.x25519_spec
#print axioms x25519.i686.CarryOver.x25519_base_spec
#print axioms x25519.i686.CarryOver.x25519_base_rfc_spec
#print axioms x25519.i686.CarryOver.batch_of
#print axioms x25519.i686.CarryOver.x25519_batch_in_place_spec
#print axioms x25519.i686.CarryOver.x25519_batch_spec
#print axioms x25519.i686.CarryOver.x25519_batch_array_spec
#print axioms x25519.i686.CarryOver.is_contributory_spec
#print axioms x25519.i686.CarryOver.x25519_integer_spec
#print axioms x25519.i686.CarryOver.x25519_unclamped_spec
#print axioms x25519.i686.CarryOver.x25519_base_unclamped_spec
#print axioms x25519.i686.CarryOver.cofactor_integer_spec
#print axioms x25519.i686.CarryOver.clamped_chain_new_spec
#print axioms x25519.i686.CarryOver.clamped_chain_blind_spec
#print axioms x25519.i686.CarryOver.clamped_chain_x25519_spec
#print axioms x25519.i686.CarryOver.clamped_chain_drop_spec
#print axioms x25519.i686.CarryOver.x25519_integer_group
#print axioms x25519.i686.CarryOver.x25519_unclamped_group
#print axioms x25519.i686.CarryOver.x25519_base_unclamped_group
#print axioms x25519.i686.CarryOver.clamped_chain_group
#print axioms x25519.i686.CarryOver.clamped_chain_matches_chain
#print axioms x25519.i686.CarryOver.clamped_chain_new_chain
#print axioms x25519.i686.CarryOver.clamped_chain_blind_chain
#print axioms x25519.x86.CarryOver.x25519_spec
#print axioms x25519.x86.CarryOver.x25519_base_spec
#print axioms x25519.x86.CarryOver.x25519_base_rfc_spec
#print axioms x25519.x86.CarryOver.batch_of
#print axioms x25519.x86.CarryOver.x25519_batch_in_place_spec
#print axioms x25519.x86.CarryOver.x25519_batch_spec
#print axioms x25519.x86.CarryOver.x25519_batch_array_spec
#print axioms x25519.x86.CarryOver.is_contributory_spec
#print axioms x25519.x86.CarryOver.x25519_integer_spec
#print axioms x25519.x86.CarryOver.x25519_unclamped_spec
#print axioms x25519.x86.CarryOver.x25519_base_unclamped_spec
#print axioms x25519.x86.CarryOver.cofactor_integer_spec
#print axioms x25519.x86.CarryOver.clamped_chain_new_spec
#print axioms x25519.x86.CarryOver.clamped_chain_blind_spec
#print axioms x25519.x86.CarryOver.clamped_chain_x25519_spec
#print axioms x25519.x86.CarryOver.clamped_chain_drop_spec
#print axioms x25519.x86.CarryOver.x25519_integer_group
#print axioms x25519.x86.CarryOver.x25519_unclamped_group
#print axioms x25519.x86.CarryOver.x25519_base_unclamped_group
#print axioms x25519.x86.CarryOver.clamped_chain_group
#print axioms x25519.x86.CarryOver.clamped_chain_matches_chain
#print axioms x25519.x86.CarryOver.clamped_chain_new_chain
#print axioms x25519.x86.CarryOver.clamped_chain_blind_chain
