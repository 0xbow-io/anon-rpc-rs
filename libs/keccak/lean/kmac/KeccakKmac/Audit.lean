/-
The axiom audit. `#audit_axioms` walks every declaration of every `KeccakKmac` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import KeccakKmac.Proofs.Neon
import KeccakKmac.Proofs.Spec
import KeccakKmac.Proofs.Permutation
import KeccakKmac.Proofs.Sponge
import KeccakKmac.Proofs.NeonX2
import KeccakKmac.Proofs.NeonPlain
import KeccakKmac.Proofs.Sp800185
import KeccakKmac.Proofs.Keccak256
import KeccakKmac.Proofs.Wasm
import KeccakKmac.Proofs.NeonXar
import KeccakKmac.Proofs.Multi
import KeccakKmac.Proofs.Targets

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`KeccakKmac).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no KeccakKmac declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms keccak_kmac.keccak256_64_eq
#print axioms keccak_kmac.lanes_0_to_3_eq
#print axioms keccak_kmac.padded_block_eq
#print axioms keccak_kmac.digest_bytes_eq
#print axioms keccak_kmac.Neon.neon_scalar_eq
#print axioms keccak_kmac.Neon.neon_lanes_0_to_3_eq
#print axioms keccak_kmac.Spec.round_spec
#print axioms keccak_kmac.Spec.keccak_p1600_spec
#print axioms keccak_kmac.Spec.portable_spec
#print axioms keccak_kmac.Neon.x1_eq
#print axioms keccak_kmac.Spec.keccak_f1600_spec
#print axioms keccak_kmac.Sponge.xor_bytes_spec
#print axioms keccak_kmac.Sponge.pad_spec
#print axioms keccak_kmac.Sponge.absorb_spec
#print axioms keccak_kmac.Sponge.read_bytes_eq
#print axioms keccak_kmac.Sponge.squeeze_then
#print axioms keccak_kmac.Sponge.absorb_squeeze
#print axioms keccak_kmac.Sponge.shake128_spec
#print axioms keccak_kmac.Sponge.shake256_spec
#print axioms keccak_kmac.Sponge.xor_message_spec
#print axioms keccak_kmac.Sponge.hash_one_block_then
#print axioms keccak_kmac.Sponge.hash_fixed_then
#print axioms keccak_kmac.Sponge.one_call
#print axioms keccak_kmac.Sponge.finalize_fixed
#print axioms keccak_kmac.Sponge.sha3_224_spec
#print axioms keccak_kmac.Sponge.sha3_256_spec
#print axioms keccak_kmac.Sponge.sha3_384_spec
#print axioms keccak_kmac.Sponge.sha3_512_spec
#print axioms keccak_kmac.Sponge.keccak256_spec
#print axioms keccak_kmac.Sponge.keccak256_spec_64
#print axioms keccak_kmac.Sponge.keccak256_all
#print axioms keccak_kmac.Sponge.sha3_224_finalize
#print axioms keccak_kmac.Sponge.sha3_256_finalize
#print axioms keccak_kmac.Sponge.sha3_384_finalize
#print axioms keccak_kmac.Sponge.sha3_512_finalize
#print axioms keccak_kmac.Sponge.keccak256_finalize
#print axioms keccak_kmac.Neon.x2_eq
#print axioms keccak_kmac.Neon.x4_eq
#print axioms keccak_kmac.Spec.keccak_f1600_x2_spec
#print axioms keccak_kmac.Spec.keccak_f1600_x4_spec
#print axioms keccak_kmac.Neon.x2_hybrid_eq
#print axioms keccak_kmac.Neon.x4_hybrid_eq
#print axioms keccak_kmac.Spec.keccak_f1600_x2_hybrid_spec
#print axioms keccak_kmac.Spec.keccak_f1600_x4_hybrid_spec
#print axioms keccak_kmac.Sp800185.left_encode_spec
#print axioms keccak_kmac.Sp800185.right_encode_spec
#print axioms keccak_kmac.Sp800185.absorb_es_spec
#print axioms keccak_kmac.Sp800185.absorb_bytepad_spec
#print axioms keccak_kmac.Sp800185.cshake_sponge_spec
#print axioms keccak_kmac.Sp800185.kmac_start_spec
#print axioms keccak_kmac.Sp800185.cshake128_spec
#print axioms keccak_kmac.Sp800185.cshake256_spec
#print axioms keccak_kmac.Sp800185.kmac128_spec
#print axioms keccak_kmac.Sp800185.kmac256_spec
#print axioms keccak_kmac.Sp800185.kmacxof128_spec
#print axioms keccak_kmac.Sp800185.kmacxof256_spec
#print axioms keccak_kmac.Sp800185.cshake128_new_spec
#print axioms keccak_kmac.Sp800185.cshake128_update_spec
#print axioms keccak_kmac.Sp800185.cshake128_finalize_spec
#print axioms keccak_kmac.Sp800185.cshake128_squeeze_spec
#print axioms keccak_kmac.Sp800185.cshake256_new_spec
#print axioms keccak_kmac.Sp800185.cshake256_update_spec
#print axioms keccak_kmac.Sp800185.cshake256_finalize_spec
#print axioms keccak_kmac.Sp800185.cshake256_squeeze_spec
#print axioms keccak_kmac.Sp800185.kmac128_new_spec
#print axioms keccak_kmac.Sp800185.kmac128_update_spec
#print axioms keccak_kmac.Sp800185.kmac128_finalize_into_spec
#print axioms keccak_kmac.Sp800185.kmac128_finalize_xof_spec
#print axioms keccak_kmac.Sp800185.kmac128_squeeze_spec
#print axioms keccak_kmac.Sp800185.kmac256_new_spec
#print axioms keccak_kmac.Sp800185.kmac256_update_spec
#print axioms keccak_kmac.Sp800185.kmac256_finalize_into_spec
#print axioms keccak_kmac.Sp800185.kmac256_finalize_xof_spec
#print axioms keccak_kmac.Sp800185.kmac256_squeeze_spec
#print axioms keccak_kmac.x86.avx2_eq
#print axioms keccak_kmac.x86.avx2_spec
#print axioms keccak_kmac.x86.x4_loop_spec
#print axioms keccak_kmac.x86.keccak_f1600_x4_spec
#print axioms keccak_kmac.x86.keccak_f1600_x2_spec
#print axioms keccak_kmac.x86.keccak_f1600_spec
#print axioms keccak_kmac.x86.lanes_0_to_3_eq
#print axioms keccak_kmac.wasm32.x2_eq
#print axioms keccak_kmac.wasm32.x4_eq
#print axioms keccak_kmac.wasm32.keccak_f1600_x2_spec
#print axioms keccak_kmac.wasm32.keccak_f1600_x4_spec
#print axioms keccak_kmac.wasm32.keccak_f1600_spec
#print axioms keccak_kmac.wasm32.lanes_0_to_3_eq
#print axioms keccak_kmac.Neon.Xar.x1_eq
#print axioms keccak_kmac.Neon.Xar.x2_eq
#print axioms keccak_kmac.Neon.Xar.x4_eq
#print axioms keccak_kmac.Neon.Xar.neon_lanes_0_to_3_eq
#print axioms keccak_kmac.Neon.Xar.x1_spec
#print axioms keccak_kmac.Neon.Xar.x2_spec
#print axioms keccak_kmac.Neon.Xar.x4_spec
#print axioms keccak_kmac.Multi.keccak_f1600_x2_eq
#print axioms keccak_kmac.Multi.keccak_f1600_x4_eq
#print axioms keccak_kmac.Multi.keccak_f1600_x4_lanes
#print axioms keccak_kmac.Multi.absorb_single_block_spec
#print axioms keccak_kmac.Multi.x2_absorb_final_spec
#print axioms keccak_kmac.Multi.x2_squeeze_blocks_spec
#print axioms keccak_kmac.Multi.x4_absorb_final_spec
#print axioms keccak_kmac.Multi.absorb_single_block_refuses
#print axioms keccak_kmac.Multi.x2_absorb_final_refuses
#print axioms keccak_kmac.Multi.x4_absorb_final_refuses
#print axioms keccak_kmac.Multi.x4_squeeze_blocks_spec
#print axioms keccak_kmac.Multi.squeeze_block_spec
#print axioms keccak_kmac.Multi.single_start
#print axioms keccak_kmac.Multi.x2_eq_single
#print axioms keccak_kmac.Multi.x4_eq_single
#print axioms keccak_kmac.Multi.stream_shake128
#print axioms keccak_kmac.Multi.stream_shake256
#print axioms keccak_kmac.Multi.block_hash
#print axioms keccak_kmac.Multi.x2_shake128_blocks
#print axioms keccak_kmac.Multi.x2_shake256_blocks
#print axioms keccak_kmac.Multi.x4_shake128_blocks
#print axioms keccak_kmac.Multi.x4_shake256_blocks
#print axioms keccak_kmac.Multi.x2_drop_spec
#print axioms keccak_kmac.Multi.x4_drop_spec

-- The other targets: each permutation and the node path equal to the host's, then every public
-- function by `carry`, and the one-call functions' specifications restated (`Proofs/Targets.lean`).
#print axioms keccak_kmac.x86.permutation.permute.host_eq
#print axioms keccak_kmac.x86.x2.permute_x2.host_eq
#print axioms keccak_kmac.x86.x4.permute_x4.host_eq
#print axioms keccak_kmac.x86.node.keccak256_64.host_eq
#print axioms keccak_kmac.x86.permutation.keccak_f1600.host_eq
#print axioms keccak_kmac.x86.permutation.keccak_f1600_unwiped.host_eq
#print axioms keccak_kmac.x86.x2.keccak_f1600_x2.host_eq
#print axioms keccak_kmac.x86.x4.keccak_f1600_x4.host_eq
#print axioms keccak_kmac.x86.x4.keccak_f1600_x4_unwiped.host_eq
#print axioms keccak_kmac.x86.fips202.sha3_224.host_eq
#print axioms keccak_kmac.x86.fips202.sha3_256.host_eq
#print axioms keccak_kmac.x86.fips202.sha3_384.host_eq
#print axioms keccak_kmac.x86.fips202.sha3_512.host_eq
#print axioms keccak_kmac.x86.fips202.keccak256.host_eq
#print axioms keccak_kmac.x86.fips202.shake128.host_eq
#print axioms keccak_kmac.x86.fips202.shake256.host_eq
#print axioms keccak_kmac.x86.sp800_185.cshake128.host_eq
#print axioms keccak_kmac.x86.sp800_185.cshake256.host_eq
#print axioms keccak_kmac.x86.sp800_185.kmac128.host_eq
#print axioms keccak_kmac.x86.sp800_185.kmac256.host_eq
#print axioms keccak_kmac.x86.sp800_185.kmacxof128.host_eq
#print axioms keccak_kmac.x86.sp800_185.kmacxof256.host_eq
#print axioms keccak_kmac.x86.sha3_224_spec
#print axioms keccak_kmac.x86.sha3_256_spec
#print axioms keccak_kmac.x86.sha3_384_spec
#print axioms keccak_kmac.x86.sha3_512_spec
#print axioms keccak_kmac.x86.keccak256_spec
#print axioms keccak_kmac.x86.shake128_spec
#print axioms keccak_kmac.x86.shake256_spec
#print axioms keccak_kmac.x86.cshake128_spec
#print axioms keccak_kmac.x86.cshake256_spec
#print axioms keccak_kmac.x86.kmac128_spec
#print axioms keccak_kmac.x86.kmac256_spec
#print axioms keccak_kmac.x86.kmacxof128_spec
#print axioms keccak_kmac.x86.kmacxof256_spec
#print axioms keccak_kmac.wasm32.permutation.permute.host_eq
#print axioms keccak_kmac.wasm32.x2.permute_x2.host_eq
#print axioms keccak_kmac.wasm32.x4.permute_x4.host_eq
#print axioms keccak_kmac.wasm32.node.keccak256_64.host_eq
#print axioms keccak_kmac.wasm32.permutation.keccak_f1600.host_eq
#print axioms keccak_kmac.wasm32.permutation.keccak_f1600_unwiped.host_eq
#print axioms keccak_kmac.wasm32.x2.keccak_f1600_x2.host_eq
#print axioms keccak_kmac.wasm32.x4.keccak_f1600_x4.host_eq
#print axioms keccak_kmac.wasm32.x4.keccak_f1600_x4_unwiped.host_eq
#print axioms keccak_kmac.wasm32.fips202.sha3_224.host_eq
#print axioms keccak_kmac.wasm32.fips202.sha3_256.host_eq
#print axioms keccak_kmac.wasm32.fips202.sha3_384.host_eq
#print axioms keccak_kmac.wasm32.fips202.sha3_512.host_eq
#print axioms keccak_kmac.wasm32.fips202.keccak256.host_eq
#print axioms keccak_kmac.wasm32.fips202.shake128.host_eq
#print axioms keccak_kmac.wasm32.fips202.shake256.host_eq
#print axioms keccak_kmac.wasm32.sp800_185.cshake128.host_eq
#print axioms keccak_kmac.wasm32.sp800_185.cshake256.host_eq
#print axioms keccak_kmac.wasm32.sp800_185.kmac128.host_eq
#print axioms keccak_kmac.wasm32.sp800_185.kmac256.host_eq
#print axioms keccak_kmac.wasm32.sp800_185.kmacxof128.host_eq
#print axioms keccak_kmac.wasm32.sp800_185.kmacxof256.host_eq
#print axioms keccak_kmac.wasm32.sha3_224_spec
#print axioms keccak_kmac.wasm32.sha3_256_spec
#print axioms keccak_kmac.wasm32.sha3_384_spec
#print axioms keccak_kmac.wasm32.sha3_512_spec
#print axioms keccak_kmac.wasm32.keccak256_spec
#print axioms keccak_kmac.wasm32.shake128_spec
#print axioms keccak_kmac.wasm32.shake256_spec
#print axioms keccak_kmac.wasm32.cshake128_spec
#print axioms keccak_kmac.wasm32.cshake256_spec
#print axioms keccak_kmac.wasm32.kmac128_spec
#print axioms keccak_kmac.wasm32.kmac256_spec
#print axioms keccak_kmac.wasm32.kmacxof128_spec
#print axioms keccak_kmac.wasm32.kmacxof256_spec
#print axioms keccak_kmac.armv7.permutation.permute.host_eq
#print axioms keccak_kmac.armv7.x2.permute_x2.host_eq
#print axioms keccak_kmac.armv7.x4.permute_x4.host_eq
#print axioms keccak_kmac.armv7.node.keccak256_64.host_eq
#print axioms keccak_kmac.armv7.permutation.keccak_f1600.host_eq
#print axioms keccak_kmac.armv7.permutation.keccak_f1600_unwiped.host_eq
#print axioms keccak_kmac.armv7.x2.keccak_f1600_x2.host_eq
#print axioms keccak_kmac.armv7.x4.keccak_f1600_x4.host_eq
#print axioms keccak_kmac.armv7.x4.keccak_f1600_x4_unwiped.host_eq
#print axioms keccak_kmac.armv7.fips202.sha3_224.host_eq
#print axioms keccak_kmac.armv7.fips202.sha3_256.host_eq
#print axioms keccak_kmac.armv7.fips202.sha3_384.host_eq
#print axioms keccak_kmac.armv7.fips202.sha3_512.host_eq
#print axioms keccak_kmac.armv7.fips202.keccak256.host_eq
#print axioms keccak_kmac.armv7.fips202.shake128.host_eq
#print axioms keccak_kmac.armv7.fips202.shake256.host_eq
#print axioms keccak_kmac.armv7.sp800_185.cshake128.host_eq
#print axioms keccak_kmac.armv7.sp800_185.cshake256.host_eq
#print axioms keccak_kmac.armv7.sp800_185.kmac128.host_eq
#print axioms keccak_kmac.armv7.sp800_185.kmac256.host_eq
#print axioms keccak_kmac.armv7.sp800_185.kmacxof128.host_eq
#print axioms keccak_kmac.armv7.sp800_185.kmacxof256.host_eq
#print axioms keccak_kmac.armv7.lanes_0_to_3_eq
#print axioms keccak_kmac.armv7.x4.permute_x4_loop_eq
#print axioms keccak_kmac.armv7.sha3_224_spec
#print axioms keccak_kmac.armv7.sha3_256_spec
#print axioms keccak_kmac.armv7.sha3_384_spec
#print axioms keccak_kmac.armv7.sha3_512_spec
#print axioms keccak_kmac.armv7.keccak256_spec
#print axioms keccak_kmac.armv7.shake128_spec
#print axioms keccak_kmac.armv7.shake256_spec
#print axioms keccak_kmac.armv7.cshake128_spec
#print axioms keccak_kmac.armv7.cshake256_spec
#print axioms keccak_kmac.armv7.kmac128_spec
#print axioms keccak_kmac.armv7.kmac256_spec
#print axioms keccak_kmac.armv7.kmacxof128_spec
#print axioms keccak_kmac.armv7.kmacxof256_spec
#print axioms keccak_kmac.i686.permutation.permute.host_eq
#print axioms keccak_kmac.i686.x2.permute_x2.host_eq
#print axioms keccak_kmac.i686.x4.permute_x4.host_eq
#print axioms keccak_kmac.i686.node.keccak256_64.host_eq
#print axioms keccak_kmac.i686.permutation.keccak_f1600.host_eq
#print axioms keccak_kmac.i686.permutation.keccak_f1600_unwiped.host_eq
#print axioms keccak_kmac.i686.x2.keccak_f1600_x2.host_eq
#print axioms keccak_kmac.i686.x4.keccak_f1600_x4.host_eq
#print axioms keccak_kmac.i686.x4.keccak_f1600_x4_unwiped.host_eq
#print axioms keccak_kmac.i686.fips202.sha3_224.host_eq
#print axioms keccak_kmac.i686.fips202.sha3_256.host_eq
#print axioms keccak_kmac.i686.fips202.sha3_384.host_eq
#print axioms keccak_kmac.i686.fips202.sha3_512.host_eq
#print axioms keccak_kmac.i686.fips202.keccak256.host_eq
#print axioms keccak_kmac.i686.fips202.shake128.host_eq
#print axioms keccak_kmac.i686.fips202.shake256.host_eq
#print axioms keccak_kmac.i686.sp800_185.cshake128.host_eq
#print axioms keccak_kmac.i686.sp800_185.cshake256.host_eq
#print axioms keccak_kmac.i686.sp800_185.kmac128.host_eq
#print axioms keccak_kmac.i686.sp800_185.kmac256.host_eq
#print axioms keccak_kmac.i686.sp800_185.kmacxof128.host_eq
#print axioms keccak_kmac.i686.sp800_185.kmacxof256.host_eq
#print axioms keccak_kmac.i686.lanes_0_to_3_eq
#print axioms keccak_kmac.i686.x4.permute_x4_loop_eq
#print axioms keccak_kmac.i686.sha3_224_spec
#print axioms keccak_kmac.i686.sha3_256_spec
#print axioms keccak_kmac.i686.sha3_384_spec
#print axioms keccak_kmac.i686.sha3_512_spec
#print axioms keccak_kmac.i686.keccak256_spec
#print axioms keccak_kmac.i686.shake128_spec
#print axioms keccak_kmac.i686.shake256_spec
#print axioms keccak_kmac.i686.cshake128_spec
#print axioms keccak_kmac.i686.cshake256_spec
#print axioms keccak_kmac.i686.kmac128_spec
#print axioms keccak_kmac.i686.kmac256_spec
#print axioms keccak_kmac.i686.kmacxof128_spec
#print axioms keccak_kmac.i686.kmacxof256_spec
