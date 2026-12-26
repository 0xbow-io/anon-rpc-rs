/-
The axiom audit. `#audit_axioms` walks every declaration of every `Sha2Hmac` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import Sha2Hmac.Funs
import Sha2Hmac.Proofs.Armv7
import Sha2Hmac.Proofs.Hash256
import Sha2Hmac.Proofs.Hash512
import Sha2Hmac.Proofs.I686
import Sha2Hmac.Proofs.Inst512
import Sha2Hmac.Proofs.Mgf1
import Sha2Hmac.Proofs.Pair256
import Sha2Hmac.Proofs.Pair512
import Sha2Hmac.Proofs.Simd128
import Sha2Hmac.Proofs.Wasm32
import Sha2Hmac.Proofs.X86

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Sha2Hmac).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Sha2Hmac declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms Sha2Hmac.C256.compress_block_spec
#print axioms Sha2Hmac.C256.compress_spec
#print axioms Sha2Hmac.C512.compress_block_spec
#print axioms Sha2Hmac.C512.compress_spec
#print axioms Sha2Hmac.Hw256.blocks_spec
#print axioms Sha2Hmac.Hw256.sha256_compress_spec
#print axioms Sha2Hmac.Hw512.blocks_spec
#print axioms Sha2Hmac.Hw512.sha512_compress_spec
#print axioms Sha2Hmac.Hw256.block_pair_spec
#print axioms Sha2Hmac.Hw256.sha256_compress_pair_spec
#print axioms Sha2Hmac.Hw512.block_pair_spec
#print axioms Sha2Hmac.Hw512.sha512_compress_pair_spec
#print axioms Sha2Hmac.SpecBytes.sha224_eq
#print axioms Sha2Hmac.SpecBytes.sha256_eq
#print axioms Sha2Hmac.SpecBytes.sha384_eq
#print axioms Sha2Hmac.SpecBytes.sha512_eq
#print axioms Sha2Hmac.SpecBytes.sha512_224_eq
#print axioms Sha2Hmac.SpecBytes.sha512_256_eq
#print axioms Sha2Hmac.SpecBytes.sha256Compress_eq
#print axioms Sha2Hmac.SpecBytes.sha512Compress_eq
#print axioms Sha2Hmac.C256.sha256_spec
#print axioms Sha2Hmac.C256.sha256_new_spec
#print axioms Sha2Hmac.C256.sha256_update_spec
#print axioms Sha2Hmac.C256.sha256_finalize_spec
#print axioms Sha2Hmac.C256.sha224_spec
#print axioms Sha2Hmac.C256.sha224_new_spec
#print axioms Sha2Hmac.C256.sha224_update_spec
#print axioms Sha2Hmac.C256.sha224_finalize_spec
#print axioms Sha2Hmac.C256.sha256_compress_spec
#print axioms Sha2Hmac.C256.sha256_compress_portable_spec
#print axioms Sha2Hmac.C256.sha256_compress_pair_spec
#print axioms Sha2Hmac.C256.sha256_from_state_spec
#print axioms Sha2Hmac.C256.sha224_from_state_spec
#print axioms Sha2Hmac.C256.counter_pairs_spec
#print axioms Sha2Hmac.C512.sha512_spec
#print axioms Sha2Hmac.C512.sha512_new_spec
#print axioms Sha2Hmac.C512.sha512_update_spec
#print axioms Sha2Hmac.C512.sha512_finalize_spec
#print axioms Sha2Hmac.C512.sha384_spec
#print axioms Sha2Hmac.C512.sha384_new_spec
#print axioms Sha2Hmac.C512.sha384_update_spec
#print axioms Sha2Hmac.C512.sha384_finalize_spec
#print axioms Sha2Hmac.C512.sha512_224_spec
#print axioms Sha2Hmac.C512.sha512_224_new_spec
#print axioms Sha2Hmac.C512.sha512_224_update_spec
#print axioms Sha2Hmac.C512.sha512_224_finalize_spec
#print axioms Sha2Hmac.C512.sha512_256_spec
#print axioms Sha2Hmac.C512.sha512_256_new_spec
#print axioms Sha2Hmac.C512.sha512_256_update_spec
#print axioms Sha2Hmac.C512.sha512_256_finalize_spec
#print axioms Sha2Hmac.C512.sha512_compress_spec
#print axioms Sha2Hmac.C512.sha512_compress_portable_spec
#print axioms Sha2Hmac.C512.sha512_from_state_spec
#print axioms Sha2Hmac.C512.sha384_from_state_spec
#print axioms Sha2Hmac.C512.sha512_224_from_state_spec
#print axioms Sha2Hmac.C512.sha512_256_from_state_spec
#print axioms Sha2Hmac.C512.counter_pairs_spec
#print axioms Sha2Hmac.C256.lawful256
#print axioms Sha2Hmac.C256.lawful224
#print axioms Sha2Hmac.C512.lawful_sha512
#print axioms Sha2Hmac.C512.lawful_sha384
#print axioms Sha2Hmac.C512.lawful_sha512_224
#print axioms Sha2Hmac.C512.lawful_sha512_256
#print axioms Sha2Hmac.HmacP.hmac_eq
#print axioms Sha2Hmac.HmacP.new_spec
#print axioms Sha2Hmac.HmacP.update_spec
#print axioms Sha2Hmac.HmacP.finalize_spec
#print axioms Sha2Hmac.HmacP.verify_truncated_spec
#print axioms Sha2Hmac.HmacP.verify_spec
#print axioms Sha2Hmac.HmacP.hmac_spec
#print axioms Sha2Hmac.C256.sha256_compress_unwiped_spec
#print axioms Sha2Hmac.C256.sha256_compress_pair_unwiped_spec
#print axioms Sha2Hmac.C256.i256_update_unwiped
#print axioms Sha2Hmac.C256.i256_finalize_unwiped
#print axioms Sha2Hmac.C256.i224_update_unwiped
#print axioms Sha2Hmac.C256.i224_finalize_unwiped
#print axioms Sha2Hmac.C512.sha512_compress_unwiped_spec
#print axioms Sha2Hmac.C512.sha512_update_unwiped
#print axioms Sha2Hmac.C512.sha512_finalize_unwiped
#print axioms Sha2Hmac.C512.sha384_update_unwiped
#print axioms Sha2Hmac.C512.sha384_finalize_unwiped
#print axioms Sha2Hmac.C512.sha512_224_update_unwiped
#print axioms Sha2Hmac.C512.sha512_224_finalize_unwiped
#print axioms Sha2Hmac.C512.sha512_256_update_unwiped
#print axioms Sha2Hmac.C512.sha512_256_finalize_unwiped
#print axioms Sha2Hmac.HmacP.new_unwiped_spec
#print axioms Sha2Hmac.HmacP.update_unwiped_spec
#print axioms Sha2Hmac.HmacP.finalize_unwiped_spec
#print axioms Sha2Hmac.C256.hmac_sha224_spec
#print axioms Sha2Hmac.C256.hmac_sha256_spec
#print axioms Sha2Hmac.C512.hmac_sha384_spec
#print axioms Sha2Hmac.C512.hmac_sha512_spec
#print axioms Sha2Hmac.C512.hmac_sha512_224_spec
#print axioms Sha2Hmac.C512.hmac_sha512_256_spec
#print axioms Sha2Hmac.Mgf1P.mgf1_eq
#print axioms Sha2Hmac.Mgf1P.check_len_spec
#print axioms Sha2Hmac.Mgf1P.outer_spec
#print axioms Sha2Hmac.Mgf1P.mgf1_xor_spec
#print axioms Sha2Hmac.Mgf1P.mgf1_spec

/-! The backends of the other targets. -/

#print axioms Sha2Hmac.X86Hw256.sha256_compress_spec
#print axioms Sha2Hmac.Simd256.sha256_compress_spec
#print axioms Sha2Hmac.Simd512.sha512_compress_spec

/-! The x86_64 build: each compression, hash and caller. -/

#print axioms sha2_hmac.x86.sha256.compress.host_eq
#print axioms sha2_hmac.x86.sha256.compress_spec
#print axioms sha2_hmac.x86.sha256.compress_pair.host_eq
#print axioms sha2_hmac.x86.sha512.compress.host_eq
#print axioms sha2_hmac.x86.sha512.compress_spec
#print axioms sha2_hmac.x86.sha512.compress_pair.host_eq
#print axioms sha2_hmac.x86.sha256.sha224.host_eq
#print axioms sha2_hmac.x86.lawful_sha224
#print axioms sha2_hmac.x86.hmac_sha224_spec
#print axioms sha2_hmac.x86.sha256.sha256.host_eq
#print axioms sha2_hmac.x86.lawful_sha256
#print axioms sha2_hmac.x86.hmac_sha256_spec
#print axioms sha2_hmac.x86.sha512.sha384.host_eq
#print axioms sha2_hmac.x86.lawful_sha384
#print axioms sha2_hmac.x86.hmac_sha384_spec
#print axioms sha2_hmac.x86.sha512.sha512.host_eq
#print axioms sha2_hmac.x86.lawful_sha512
#print axioms sha2_hmac.x86.hmac_sha512_spec
#print axioms sha2_hmac.x86.sha512.sha512_224.host_eq
#print axioms sha2_hmac.x86.lawful_sha512_224
#print axioms sha2_hmac.x86.hmac_sha512_224_spec
#print axioms sha2_hmac.x86.sha512.sha512_256.host_eq
#print axioms sha2_hmac.x86.lawful_sha512_256
#print axioms sha2_hmac.x86.hmac_sha512_256_spec
#print axioms sha2_hmac.x86.hmac.hmac.host_eq
#print axioms sha2_hmac.x86.hmac.Hmac.verify.host_eq
#print axioms sha2_hmac.x86.hmac.Hmac.verify_truncated.host_eq
#print axioms sha2_hmac.x86.mgf1.mgf1.host_eq
#print axioms sha2_hmac.x86.mgf1.mgf1_xor.host_eq

/-! The wasm32 build: each compression, hash and caller. -/

#print axioms sha2_hmac.wasm32.sha256.compress.host_eq
#print axioms sha2_hmac.wasm32.sha256.compress_spec
#print axioms sha2_hmac.wasm32.sha256.compress_pair.host_eq
#print axioms sha2_hmac.wasm32.sha512.compress.host_eq
#print axioms sha2_hmac.wasm32.sha512.compress_spec
#print axioms sha2_hmac.wasm32.sha512.compress_pair.host_eq
#print axioms sha2_hmac.wasm32.sha256.sha224.host_eq
#print axioms sha2_hmac.wasm32.lawful_sha224
#print axioms sha2_hmac.wasm32.hmac_sha224_spec
#print axioms sha2_hmac.wasm32.sha256.sha256.host_eq
#print axioms sha2_hmac.wasm32.lawful_sha256
#print axioms sha2_hmac.wasm32.hmac_sha256_spec
#print axioms sha2_hmac.wasm32.sha512.sha384.host_eq
#print axioms sha2_hmac.wasm32.lawful_sha384
#print axioms sha2_hmac.wasm32.hmac_sha384_spec
#print axioms sha2_hmac.wasm32.sha512.sha512.host_eq
#print axioms sha2_hmac.wasm32.lawful_sha512
#print axioms sha2_hmac.wasm32.hmac_sha512_spec
#print axioms sha2_hmac.wasm32.sha512.sha512_224.host_eq
#print axioms sha2_hmac.wasm32.lawful_sha512_224
#print axioms sha2_hmac.wasm32.hmac_sha512_224_spec
#print axioms sha2_hmac.wasm32.sha512.sha512_256.host_eq
#print axioms sha2_hmac.wasm32.lawful_sha512_256
#print axioms sha2_hmac.wasm32.hmac_sha512_256_spec
#print axioms sha2_hmac.wasm32.hmac.hmac.host_eq
#print axioms sha2_hmac.wasm32.hmac.Hmac.verify.host_eq
#print axioms sha2_hmac.wasm32.hmac.Hmac.verify_truncated.host_eq
#print axioms sha2_hmac.wasm32.mgf1.mgf1.host_eq
#print axioms sha2_hmac.wasm32.mgf1.mgf1_xor.host_eq

/-! The 32-bit ARM build: each compression, hash and caller. -/

#print axioms sha2_hmac.armv7.sha256.compress.host_eq
#print axioms sha2_hmac.armv7.sha256.compress_spec
#print axioms sha2_hmac.armv7.sha256.compress_pair.host_eq
#print axioms sha2_hmac.armv7.sha512.compress.host_eq
#print axioms sha2_hmac.armv7.sha512.compress_spec
#print axioms sha2_hmac.armv7.sha512.compress_pair.host_eq
#print axioms sha2_hmac.armv7.sha256.sha224.host_eq
#print axioms sha2_hmac.armv7.lawful_sha224
#print axioms sha2_hmac.armv7.hmac_sha224_spec
#print axioms sha2_hmac.armv7.sha256.sha256.host_eq
#print axioms sha2_hmac.armv7.lawful_sha256
#print axioms sha2_hmac.armv7.hmac_sha256_spec
#print axioms sha2_hmac.armv7.sha512.sha384.host_eq
#print axioms sha2_hmac.armv7.lawful_sha384
#print axioms sha2_hmac.armv7.hmac_sha384_spec
#print axioms sha2_hmac.armv7.sha512.sha512.host_eq
#print axioms sha2_hmac.armv7.lawful_sha512
#print axioms sha2_hmac.armv7.hmac_sha512_spec
#print axioms sha2_hmac.armv7.sha512.sha512_224.host_eq
#print axioms sha2_hmac.armv7.lawful_sha512_224
#print axioms sha2_hmac.armv7.hmac_sha512_224_spec
#print axioms sha2_hmac.armv7.sha512.sha512_256.host_eq
#print axioms sha2_hmac.armv7.lawful_sha512_256
#print axioms sha2_hmac.armv7.hmac_sha512_256_spec
#print axioms sha2_hmac.armv7.hmac.hmac.host_eq
#print axioms sha2_hmac.armv7.hmac.Hmac.verify.host_eq
#print axioms sha2_hmac.armv7.hmac.Hmac.verify_truncated.host_eq
#print axioms sha2_hmac.armv7.mgf1.mgf1.host_eq
#print axioms sha2_hmac.armv7.mgf1.mgf1_xor.host_eq

/-! The i686 build: each compression, hash and caller. -/

#print axioms sha2_hmac.i686.sha256.compress.host_eq
#print axioms sha2_hmac.i686.sha256.compress_spec
#print axioms sha2_hmac.i686.sha256.compress_pair.host_eq
#print axioms sha2_hmac.i686.sha512.compress.host_eq
#print axioms sha2_hmac.i686.sha512.compress_spec
#print axioms sha2_hmac.i686.sha512.compress_pair.host_eq
#print axioms sha2_hmac.i686.sha256.sha224.host_eq
#print axioms sha2_hmac.i686.lawful_sha224
#print axioms sha2_hmac.i686.hmac_sha224_spec
#print axioms sha2_hmac.i686.sha256.sha256.host_eq
#print axioms sha2_hmac.i686.lawful_sha256
#print axioms sha2_hmac.i686.hmac_sha256_spec
#print axioms sha2_hmac.i686.sha512.sha384.host_eq
#print axioms sha2_hmac.i686.lawful_sha384
#print axioms sha2_hmac.i686.hmac_sha384_spec
#print axioms sha2_hmac.i686.sha512.sha512.host_eq
#print axioms sha2_hmac.i686.lawful_sha512
#print axioms sha2_hmac.i686.hmac_sha512_spec
#print axioms sha2_hmac.i686.sha512.sha512_224.host_eq
#print axioms sha2_hmac.i686.lawful_sha512_224
#print axioms sha2_hmac.i686.hmac_sha512_224_spec
#print axioms sha2_hmac.i686.sha512.sha512_256.host_eq
#print axioms sha2_hmac.i686.lawful_sha512_256
#print axioms sha2_hmac.i686.hmac_sha512_256_spec
#print axioms sha2_hmac.i686.hmac.hmac.host_eq
#print axioms sha2_hmac.i686.hmac.Hmac.verify.host_eq
#print axioms sha2_hmac.i686.hmac.Hmac.verify_truncated.host_eq
#print axioms sha2_hmac.i686.mgf1.mgf1.host_eq
#print axioms sha2_hmac.i686.mgf1.mgf1_xor.host_eq

/-! The wasm32 `simd128` build: each compression, hash and caller. -/

#print axioms sha2_hmac.simd128.sha256.compress.host_eq
#print axioms sha2_hmac.simd128.sha256.compress_spec
#print axioms sha2_hmac.simd128.sha256.compress_pair.host_eq
#print axioms sha2_hmac.simd128.sha512.compress.host_eq
#print axioms sha2_hmac.simd128.sha512.compress_spec
#print axioms sha2_hmac.simd128.sha512.compress_pair.host_eq
#print axioms sha2_hmac.simd128.sha256.sha224.host_eq
#print axioms sha2_hmac.simd128.lawful_sha224
#print axioms sha2_hmac.simd128.hmac_sha224_spec
#print axioms sha2_hmac.simd128.sha256.sha256.host_eq
#print axioms sha2_hmac.simd128.lawful_sha256
#print axioms sha2_hmac.simd128.hmac_sha256_spec
#print axioms sha2_hmac.simd128.sha512.sha384.host_eq
#print axioms sha2_hmac.simd128.lawful_sha384
#print axioms sha2_hmac.simd128.hmac_sha384_spec
#print axioms sha2_hmac.simd128.sha512.sha512.host_eq
#print axioms sha2_hmac.simd128.lawful_sha512
#print axioms sha2_hmac.simd128.hmac_sha512_spec
#print axioms sha2_hmac.simd128.sha512.sha512_224.host_eq
#print axioms sha2_hmac.simd128.lawful_sha512_224
#print axioms sha2_hmac.simd128.hmac_sha512_224_spec
#print axioms sha2_hmac.simd128.sha512.sha512_256.host_eq
#print axioms sha2_hmac.simd128.lawful_sha512_256
#print axioms sha2_hmac.simd128.hmac_sha512_256_spec
#print axioms sha2_hmac.simd128.hmac.hmac.host_eq
#print axioms sha2_hmac.simd128.hmac.Hmac.verify.host_eq
#print axioms sha2_hmac.simd128.hmac.Hmac.verify_truncated.host_eq
#print axioms sha2_hmac.simd128.mgf1.mgf1.host_eq
#print axioms sha2_hmac.simd128.mgf1.mgf1_xor.host_eq
