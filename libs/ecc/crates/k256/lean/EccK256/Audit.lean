/-
The axiom audit. `#audit_axioms` walks every declaration of every `EccK256` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and
fails the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines
below are the headline theorems; `check.sh` compares their output with `axioms.expected`, so any
new axiom shows as a change there.
-/
import EccK256.Proofs.BaseTable
import EccK256.Proofs.BaseField
import EccK256.Proofs.Card
import EccK256.Proofs.Correct
import EccK256.Proofs.DoubleMul
import EccK256.Proofs.Encode
import EccK256.Proofs.Endomorphism
import EccK256.Proofs.Keys
import EccK256.Proofs.LowS
import EccK256.Proofs.MulBase
import EccK256.Proofs.MulVar
import EccK256.Proofs.Negate
import EccK256.Proofs.Order
import EccK256.Proofs.Point
import EccK256.Proofs.Primes
import EccK256.Proofs.Recover
import EccK256.Proofs.Recovered
import EccK256.Proofs.Reduce52
import EccK256.Proofs.Scalar
import EccK256.Proofs.Sec1
import EccK256.Proofs.SecretKey
import EccK256.Proofs.Sign
import EccK256.Proofs.Split
import EccK256.Proofs.Verify
import EccK256.Proofs.Wasm32
import EccK256.Proofs.Armv7
import EccK256.Proofs.I686
import EccK256.Proofs.X86

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`EccK256).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no EccK256 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms EccK256.Primes.p_prime
#print axioms EccK256.Primes.n_prime
#print axioms EccK256.Order.n_smul_g
#print axioms EccK256.Order.g_ne_infinity
#print axioms EccK256.BaseTable.rows_ok
#print axioms EccK256.BaseTable.first_ok
#print axioms EccK256.BaseTable.next_ok
#print axioms ecc_k256.base_modulus
#print axioms ecc_k256.scalar_modulus
#print axioms ecc_k256.mul_spec
#print axioms ecc_k256.square_spec
#print axioms ecc_k256.addB
#print axioms ecc_k256.subB
#print axioms ecc_k256.negB
#print axioms ecc_k256.invert_spec
#print axioms ecc_k256.sqrt_spec
#print axioms ecc_k256.from_be_bytesB
#print axioms ecc_k256.write_be_bytesB
#print axioms EccK256.Curve.card_E
#print axioms EccK256.Curve.n_smul
#print axioms EccK256.Curve.smul_ne_infinity
#print axioms EccK256.Curve.ι_phi
#print axioms ecc_k256.add_spec
#print axioms ecc_k256.add_affine_spec
#print axioms ecc_k256.double_spec
#print axioms ecc_k256.to_affine_spec
#print axioms ecc_k256.generator_spec
#print axioms ecc_k256.base_table_spec
#print axioms ecc_k256.mul_base_spec
#print axioms ecc_k256.split_spec
#print axioms ecc_k256.magnitude_spec
#print axioms ecc_k256.mul_variable_spec
#print axioms ecc_k256.double_mul_vartime_spec
#print axioms ecc_k256.decodePoint_onCurve
#print axioms ecc_k256.decompress_spec
#print axioms ecc_k256.from_coordinates_spec
#print axioms ecc_k256.from_sec1_spec
#print axioms ecc_k256.to_uncompressed_spec
#print axioms ecc_k256.to_compressed_spec
#print axioms ecc_k256.full_eq_partial
#print axioms ecc_k256.public_key_from_sec1_spec
#print axioms ecc_k256.pkRes_onCurve
#print axioms ecc_k256.reduce_once_spec
#print axioms ecc_k256.scalar_reduced_spec
#print axioms ecc_k256.reduce_scalar_spec
#print axioms ecc_k256.with_public_spec
#print axioms ecc_k256.secret_key_from_bytes_spec
#print axioms ecc_k256.from_scalar_spec
#print axioms ecc_k256.decode_encode
#print axioms ecc_k256.secret_key_to_bytes_spec
#print axioms ecc_k256.from_scalars_spec
#print axioms ecc_k256.from_be_bytes_spec
#print axioms ecc_k256.from_bytes_spec
#print axioms ecc_k256.signature_to_bytes_spec
#print axioms ecc_k256.decodeFixed_encodeFixed
#print axioms ecc_k256.digest_scalar_spec
#print axioms ecc_k256.verify_prehash_spec
#print axioms ecc_k256.verify_fixed_spec
#print axioms ecc_k256.is_low_s_eq
#print axioms ecc_k256.normalize_s_spec
#print axioms ecc_k256.verify_prehash_low_s_spec
#print axioms EccK256.Curve.verify_sign
#print axioms EccK256.Curve.verifyDigest_neg_s
#print axioms EccK256.Curve.rPoint_neg
#print axioms ecc_k256.nonces_spec
#print axioms ecc_k256.sign_unchecked_spec
#print axioms ecc_k256.verifies_with_recovery_spec
#print axioms ecc_k256.check_spec
#print axioms ecc_k256.low_s_spec
#print axioms ecc_k256.specSign_signature
#print axioms ecc_k256.specSign_lowS
#print axioms ecc_k256.sign_prehash_spec
#print axioms ecc_k256.sign_prehash_unhardened_spec
#print axioms ecc_k256.sign_prehash_unnormalized_spec
#print axioms ecc_k256.recoverPublicKey_eq
#print axioms ecc_k256.recover_prehash_spec
#print axioms ecc_k256.recover_prehash_secret_spec
#print axioms EccK256.Curve.decompress_point
#print axioms ecc_k256.recoverAt_confirmed
#print axioms ecc_k256.recover_signed
#print axioms ecc_k256.recovered_verifies
#print axioms ecc_k256.to_byte_spec
#print axioms ecc_k256.from_byte_spec
#print axioms ecc_k256.point_mul_spec
#print axioms ecc_k256.point_mul_base_spec
#print axioms ecc_k256.to_point_spec
#print axioms ecc_k256.point_projective_spec
#print axioms ecc_k256.x_bytes_spec
#print axioms ecc_k256.y_bytes_spec
#print axioms ecc_k256.affine_generator_spec
#print axioms ecc_k256.wasm32.Arith.wide_spec
#print axioms ecc_k256.wasm32.CarryOver.base_modulus
#print axioms ecc_k256.wasm32.CarryOver.scalar_modulus
#print axioms ecc_k256.wasm32.CarryOver.mul_spec
#print axioms ecc_k256.wasm32.CarryOver.square_spec
#print axioms ecc_k256.wasm32.CarryOver.addB
#print axioms ecc_k256.wasm32.CarryOver.subB
#print axioms ecc_k256.wasm32.CarryOver.negB
#print axioms ecc_k256.wasm32.CarryOver.invert_spec
#print axioms ecc_k256.wasm32.CarryOver.sqrt_spec
#print axioms ecc_k256.wasm32.CarryOver.from_be_bytesB
#print axioms ecc_k256.wasm32.CarryOver.write_be_bytesB
#print axioms ecc_k256.wasm32.CarryOver.add_spec
#print axioms ecc_k256.wasm32.CarryOver.add_affine_spec
#print axioms ecc_k256.wasm32.CarryOver.double_spec
#print axioms ecc_k256.wasm32.CarryOver.to_affine_spec
#print axioms ecc_k256.wasm32.CarryOver.generator_spec
#print axioms ecc_k256.wasm32.CarryOver.base_table_spec
#print axioms ecc_k256.wasm32.CarryOver.mul_base_spec
#print axioms ecc_k256.wasm32.CarryOver.split_spec
#print axioms ecc_k256.wasm32.CarryOver.magnitude_spec
#print axioms ecc_k256.wasm32.CarryOver.mul_variable_spec
#print axioms ecc_k256.wasm32.CarryOver.double_mul_vartime_spec
#print axioms ecc_k256.wasm32.CarryOver.decompress_spec
#print axioms ecc_k256.wasm32.CarryOver.from_coordinates_spec
#print axioms ecc_k256.wasm32.CarryOver.from_sec1_spec
#print axioms ecc_k256.wasm32.CarryOver.to_uncompressed_spec
#print axioms ecc_k256.wasm32.CarryOver.to_compressed_spec
#print axioms ecc_k256.wasm32.CarryOver.public_key_from_sec1_spec
#print axioms ecc_k256.wasm32.CarryOver.reduce_once_spec
#print axioms ecc_k256.wasm32.CarryOver.scalar_reduced_spec
#print axioms ecc_k256.wasm32.CarryOver.reduce_scalar_spec
#print axioms ecc_k256.wasm32.CarryOver.with_public_spec
#print axioms ecc_k256.wasm32.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_k256.wasm32.CarryOver.from_scalar_spec
#print axioms ecc_k256.wasm32.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_k256.wasm32.CarryOver.from_scalars_spec
#print axioms ecc_k256.wasm32.CarryOver.from_be_bytes_spec
#print axioms ecc_k256.wasm32.CarryOver.from_bytes_spec
#print axioms ecc_k256.wasm32.CarryOver.signature_to_bytes_spec
#print axioms ecc_k256.wasm32.CarryOver.digest_scalar_spec
#print axioms ecc_k256.wasm32.CarryOver.verify_prehash_spec
#print axioms ecc_k256.wasm32.CarryOver.verify_fixed_spec
#print axioms ecc_k256.wasm32.CarryOver.is_low_s_eq
#print axioms ecc_k256.wasm32.CarryOver.normalize_s_spec
#print axioms ecc_k256.wasm32.CarryOver.verify_prehash_low_s_spec
#print axioms ecc_k256.wasm32.CarryOver.nonces_spec
#print axioms ecc_k256.wasm32.CarryOver.sign_unchecked_spec
#print axioms ecc_k256.wasm32.CarryOver.verifies_with_recovery_spec
#print axioms ecc_k256.wasm32.CarryOver.check_spec
#print axioms ecc_k256.wasm32.CarryOver.low_s_spec
#print axioms ecc_k256.wasm32.CarryOver.sign_prehash_spec
#print axioms ecc_k256.wasm32.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_k256.wasm32.CarryOver.sign_prehash_unnormalized_spec
#print axioms ecc_k256.wasm32.CarryOver.recover_prehash_spec
#print axioms ecc_k256.wasm32.CarryOver.recover_prehash_secret_spec
#print axioms ecc_k256.wasm32.CarryOver.recover_signed
#print axioms ecc_k256.wasm32.CarryOver.to_byte_spec
#print axioms ecc_k256.wasm32.CarryOver.from_byte_spec
#print axioms ecc_k256.wasm32.CarryOver.point_mul_spec
#print axioms ecc_k256.wasm32.CarryOver.point_mul_base_spec
#print axioms ecc_k256.wasm32.CarryOver.to_point_spec
#print axioms ecc_k256.wasm32.CarryOver.point_projective_spec
#print axioms ecc_k256.wasm32.CarryOver.x_bytes_spec
#print axioms ecc_k256.wasm32.CarryOver.y_bytes_spec
#print axioms ecc_k256.wasm32.CarryOver.affine_generator_spec
#print axioms ecc_k256.armv7.CarryOver.base_modulus
#print axioms ecc_k256.armv7.CarryOver.scalar_modulus
#print axioms ecc_k256.armv7.CarryOver.mul_spec
#print axioms ecc_k256.armv7.CarryOver.square_spec
#print axioms ecc_k256.armv7.CarryOver.addB
#print axioms ecc_k256.armv7.CarryOver.subB
#print axioms ecc_k256.armv7.CarryOver.negB
#print axioms ecc_k256.armv7.CarryOver.invert_spec
#print axioms ecc_k256.armv7.CarryOver.sqrt_spec
#print axioms ecc_k256.armv7.CarryOver.from_be_bytesB
#print axioms ecc_k256.armv7.CarryOver.write_be_bytesB
#print axioms ecc_k256.armv7.CarryOver.add_spec
#print axioms ecc_k256.armv7.CarryOver.add_affine_spec
#print axioms ecc_k256.armv7.CarryOver.double_spec
#print axioms ecc_k256.armv7.CarryOver.to_affine_spec
#print axioms ecc_k256.armv7.CarryOver.generator_spec
#print axioms ecc_k256.armv7.CarryOver.base_table_spec
#print axioms ecc_k256.armv7.CarryOver.mul_base_spec
#print axioms ecc_k256.armv7.CarryOver.split_spec
#print axioms ecc_k256.armv7.CarryOver.magnitude_spec
#print axioms ecc_k256.armv7.CarryOver.mul_variable_spec
#print axioms ecc_k256.armv7.CarryOver.double_mul_vartime_spec
#print axioms ecc_k256.armv7.CarryOver.decompress_spec
#print axioms ecc_k256.armv7.CarryOver.from_coordinates_spec
#print axioms ecc_k256.armv7.CarryOver.from_sec1_spec
#print axioms ecc_k256.armv7.CarryOver.to_uncompressed_spec
#print axioms ecc_k256.armv7.CarryOver.to_compressed_spec
#print axioms ecc_k256.armv7.CarryOver.public_key_from_sec1_spec
#print axioms ecc_k256.armv7.CarryOver.reduce_once_spec
#print axioms ecc_k256.armv7.CarryOver.scalar_reduced_spec
#print axioms ecc_k256.armv7.CarryOver.reduce_scalar_spec
#print axioms ecc_k256.armv7.CarryOver.with_public_spec
#print axioms ecc_k256.armv7.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_k256.armv7.CarryOver.from_scalar_spec
#print axioms ecc_k256.armv7.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_k256.armv7.CarryOver.from_scalars_spec
#print axioms ecc_k256.armv7.CarryOver.from_be_bytes_spec
#print axioms ecc_k256.armv7.CarryOver.from_bytes_spec
#print axioms ecc_k256.armv7.CarryOver.signature_to_bytes_spec
#print axioms ecc_k256.armv7.CarryOver.digest_scalar_spec
#print axioms ecc_k256.armv7.CarryOver.verify_prehash_spec
#print axioms ecc_k256.armv7.CarryOver.verify_fixed_spec
#print axioms ecc_k256.armv7.CarryOver.is_low_s_eq
#print axioms ecc_k256.armv7.CarryOver.normalize_s_spec
#print axioms ecc_k256.armv7.CarryOver.verify_prehash_low_s_spec
#print axioms ecc_k256.armv7.CarryOver.nonces_spec
#print axioms ecc_k256.armv7.CarryOver.sign_unchecked_spec
#print axioms ecc_k256.armv7.CarryOver.verifies_with_recovery_spec
#print axioms ecc_k256.armv7.CarryOver.check_spec
#print axioms ecc_k256.armv7.CarryOver.low_s_spec
#print axioms ecc_k256.armv7.CarryOver.sign_prehash_spec
#print axioms ecc_k256.armv7.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_k256.armv7.CarryOver.sign_prehash_unnormalized_spec
#print axioms ecc_k256.armv7.CarryOver.recover_prehash_spec
#print axioms ecc_k256.armv7.CarryOver.recover_prehash_secret_spec
#print axioms ecc_k256.armv7.CarryOver.recover_signed
#print axioms ecc_k256.armv7.CarryOver.to_byte_spec
#print axioms ecc_k256.armv7.CarryOver.from_byte_spec
#print axioms ecc_k256.armv7.CarryOver.point_mul_spec
#print axioms ecc_k256.armv7.CarryOver.point_mul_base_spec
#print axioms ecc_k256.armv7.CarryOver.to_point_spec
#print axioms ecc_k256.armv7.CarryOver.point_projective_spec
#print axioms ecc_k256.armv7.CarryOver.x_bytes_spec
#print axioms ecc_k256.armv7.CarryOver.y_bytes_spec
#print axioms ecc_k256.armv7.CarryOver.affine_generator_spec
#print axioms ecc_k256.i686.CarryOver.base_modulus
#print axioms ecc_k256.i686.CarryOver.scalar_modulus
#print axioms ecc_k256.i686.CarryOver.mul_spec
#print axioms ecc_k256.i686.CarryOver.square_spec
#print axioms ecc_k256.i686.CarryOver.addB
#print axioms ecc_k256.i686.CarryOver.subB
#print axioms ecc_k256.i686.CarryOver.negB
#print axioms ecc_k256.i686.CarryOver.invert_spec
#print axioms ecc_k256.i686.CarryOver.sqrt_spec
#print axioms ecc_k256.i686.CarryOver.from_be_bytesB
#print axioms ecc_k256.i686.CarryOver.write_be_bytesB
#print axioms ecc_k256.i686.CarryOver.add_spec
#print axioms ecc_k256.i686.CarryOver.add_affine_spec
#print axioms ecc_k256.i686.CarryOver.double_spec
#print axioms ecc_k256.i686.CarryOver.to_affine_spec
#print axioms ecc_k256.i686.CarryOver.generator_spec
#print axioms ecc_k256.i686.CarryOver.base_table_spec
#print axioms ecc_k256.i686.CarryOver.mul_base_spec
#print axioms ecc_k256.i686.CarryOver.split_spec
#print axioms ecc_k256.i686.CarryOver.magnitude_spec
#print axioms ecc_k256.i686.CarryOver.mul_variable_spec
#print axioms ecc_k256.i686.CarryOver.double_mul_vartime_spec
#print axioms ecc_k256.i686.CarryOver.decompress_spec
#print axioms ecc_k256.i686.CarryOver.from_coordinates_spec
#print axioms ecc_k256.i686.CarryOver.from_sec1_spec
#print axioms ecc_k256.i686.CarryOver.to_uncompressed_spec
#print axioms ecc_k256.i686.CarryOver.to_compressed_spec
#print axioms ecc_k256.i686.CarryOver.public_key_from_sec1_spec
#print axioms ecc_k256.i686.CarryOver.reduce_once_spec
#print axioms ecc_k256.i686.CarryOver.scalar_reduced_spec
#print axioms ecc_k256.i686.CarryOver.reduce_scalar_spec
#print axioms ecc_k256.i686.CarryOver.with_public_spec
#print axioms ecc_k256.i686.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_k256.i686.CarryOver.from_scalar_spec
#print axioms ecc_k256.i686.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_k256.i686.CarryOver.from_scalars_spec
#print axioms ecc_k256.i686.CarryOver.from_be_bytes_spec
#print axioms ecc_k256.i686.CarryOver.from_bytes_spec
#print axioms ecc_k256.i686.CarryOver.signature_to_bytes_spec
#print axioms ecc_k256.i686.CarryOver.digest_scalar_spec
#print axioms ecc_k256.i686.CarryOver.verify_prehash_spec
#print axioms ecc_k256.i686.CarryOver.verify_fixed_spec
#print axioms ecc_k256.i686.CarryOver.is_low_s_eq
#print axioms ecc_k256.i686.CarryOver.normalize_s_spec
#print axioms ecc_k256.i686.CarryOver.verify_prehash_low_s_spec
#print axioms ecc_k256.i686.CarryOver.nonces_spec
#print axioms ecc_k256.i686.CarryOver.sign_unchecked_spec
#print axioms ecc_k256.i686.CarryOver.verifies_with_recovery_spec
#print axioms ecc_k256.i686.CarryOver.check_spec
#print axioms ecc_k256.i686.CarryOver.low_s_spec
#print axioms ecc_k256.i686.CarryOver.sign_prehash_spec
#print axioms ecc_k256.i686.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_k256.i686.CarryOver.sign_prehash_unnormalized_spec
#print axioms ecc_k256.i686.CarryOver.recover_prehash_spec
#print axioms ecc_k256.i686.CarryOver.recover_prehash_secret_spec
#print axioms ecc_k256.i686.CarryOver.recover_signed
#print axioms ecc_k256.i686.CarryOver.to_byte_spec
#print axioms ecc_k256.i686.CarryOver.from_byte_spec
#print axioms ecc_k256.i686.CarryOver.point_mul_spec
#print axioms ecc_k256.i686.CarryOver.point_mul_base_spec
#print axioms ecc_k256.i686.CarryOver.to_point_spec
#print axioms ecc_k256.i686.CarryOver.point_projective_spec
#print axioms ecc_k256.i686.CarryOver.x_bytes_spec
#print axioms ecc_k256.i686.CarryOver.y_bytes_spec
#print axioms ecc_k256.i686.CarryOver.affine_generator_spec
#print axioms ecc_k256.x86.CarryOver.base_modulus
#print axioms ecc_k256.x86.CarryOver.scalar_modulus
#print axioms ecc_k256.x86.CarryOver.mul_spec
#print axioms ecc_k256.x86.CarryOver.square_spec
#print axioms ecc_k256.x86.CarryOver.addB
#print axioms ecc_k256.x86.CarryOver.subB
#print axioms ecc_k256.x86.CarryOver.negB
#print axioms ecc_k256.x86.CarryOver.invert_spec
#print axioms ecc_k256.x86.CarryOver.sqrt_spec
#print axioms ecc_k256.x86.CarryOver.from_be_bytesB
#print axioms ecc_k256.x86.CarryOver.write_be_bytesB
#print axioms ecc_k256.x86.CarryOver.add_spec
#print axioms ecc_k256.x86.CarryOver.add_affine_spec
#print axioms ecc_k256.x86.CarryOver.double_spec
#print axioms ecc_k256.x86.CarryOver.to_affine_spec
#print axioms ecc_k256.x86.CarryOver.generator_spec
#print axioms ecc_k256.x86.CarryOver.base_table_spec
#print axioms ecc_k256.x86.CarryOver.mul_base_spec
#print axioms ecc_k256.x86.CarryOver.split_spec
#print axioms ecc_k256.x86.CarryOver.magnitude_spec
#print axioms ecc_k256.x86.CarryOver.mul_variable_spec
#print axioms ecc_k256.x86.CarryOver.double_mul_vartime_spec
#print axioms ecc_k256.x86.CarryOver.decompress_spec
#print axioms ecc_k256.x86.CarryOver.from_coordinates_spec
#print axioms ecc_k256.x86.CarryOver.from_sec1_spec
#print axioms ecc_k256.x86.CarryOver.to_uncompressed_spec
#print axioms ecc_k256.x86.CarryOver.to_compressed_spec
#print axioms ecc_k256.x86.CarryOver.public_key_from_sec1_spec
#print axioms ecc_k256.x86.CarryOver.reduce_once_spec
#print axioms ecc_k256.x86.CarryOver.scalar_reduced_spec
#print axioms ecc_k256.x86.CarryOver.reduce_scalar_spec
#print axioms ecc_k256.x86.CarryOver.with_public_spec
#print axioms ecc_k256.x86.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_k256.x86.CarryOver.from_scalar_spec
#print axioms ecc_k256.x86.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_k256.x86.CarryOver.from_scalars_spec
#print axioms ecc_k256.x86.CarryOver.from_be_bytes_spec
#print axioms ecc_k256.x86.CarryOver.from_bytes_spec
#print axioms ecc_k256.x86.CarryOver.signature_to_bytes_spec
#print axioms ecc_k256.x86.CarryOver.digest_scalar_spec
#print axioms ecc_k256.x86.CarryOver.verify_prehash_spec
#print axioms ecc_k256.x86.CarryOver.verify_fixed_spec
#print axioms ecc_k256.x86.CarryOver.is_low_s_eq
#print axioms ecc_k256.x86.CarryOver.normalize_s_spec
#print axioms ecc_k256.x86.CarryOver.verify_prehash_low_s_spec
#print axioms ecc_k256.x86.CarryOver.nonces_spec
#print axioms ecc_k256.x86.CarryOver.sign_unchecked_spec
#print axioms ecc_k256.x86.CarryOver.verifies_with_recovery_spec
#print axioms ecc_k256.x86.CarryOver.check_spec
#print axioms ecc_k256.x86.CarryOver.low_s_spec
#print axioms ecc_k256.x86.CarryOver.sign_prehash_spec
#print axioms ecc_k256.x86.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_k256.x86.CarryOver.sign_prehash_unnormalized_spec
#print axioms ecc_k256.x86.CarryOver.recover_prehash_spec
#print axioms ecc_k256.x86.CarryOver.recover_prehash_secret_spec
#print axioms ecc_k256.x86.CarryOver.recover_signed
#print axioms ecc_k256.x86.CarryOver.to_byte_spec
#print axioms ecc_k256.x86.CarryOver.from_byte_spec
#print axioms ecc_k256.x86.CarryOver.point_mul_spec
#print axioms ecc_k256.x86.CarryOver.point_mul_base_spec
#print axioms ecc_k256.x86.CarryOver.to_point_spec
#print axioms ecc_k256.x86.CarryOver.point_projective_spec
#print axioms ecc_k256.x86.CarryOver.x_bytes_spec
#print axioms ecc_k256.x86.CarryOver.y_bytes_spec
#print axioms ecc_k256.x86.CarryOver.affine_generator_spec
