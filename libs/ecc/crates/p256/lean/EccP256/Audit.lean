/-
The axiom audit. `#audit_axioms` walks every declaration of every `EccP256` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and
fails the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines
below are the headline theorems; `check.sh` compares their output with `axioms.expected`, so any
new axiom shows as a change there.
-/
import EccP256.Proofs.BaseTable
import EccP256.Proofs.Card
import EccP256.Proofs.Field
import EccP256.Proofs.Keys
import EccP256.Proofs.MulBase
import EccP256.Proofs.MulVar
import EccP256.Proofs.Order
import EccP256.Proofs.Point
import EccP256.Proofs.Primes
import EccP256.Proofs.Scalar
import EccP256.Proofs.Sec1
import EccP256.Proofs.Verify
import EccP256.Proofs.Sign
import EccP256.Proofs.Encode
import EccP256.Proofs.Vartime.Verify
import EccP256.Proofs.Vartime.Verdict
import EccP256.Proofs.Wasm32
import EccP256.Proofs.Armv7
import EccP256.Proofs.I686
import EccP256.Proofs.X86

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`EccP256).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no EccP256 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms EccP256.Primes.p_prime
#print axioms EccP256.Primes.n_prime
#print axioms EccP256.Order.n_smul_g
#print axioms EccP256.Order.g_ne_infinity
#print axioms EccP256.BaseTable.rows_ok
#print axioms EccP256.BaseTable.first_ok
#print axioms EccP256.BaseTable.next_ok
#print axioms ecc_p256.base_modulus
#print axioms ecc_p256.scalar_modulus
#print axioms ecc_p256.invert_spec
#print axioms ecc_p256.sqrt_spec
#print axioms EccP256.Curve.no_root
#print axioms EccP256.Curve.card_E
#print axioms EccP256.Curve.n_smul
#print axioms EccP256.Curve.smul_ne_infinity
#print axioms ecc_p256.add_spec
#print axioms ecc_p256.add_affine_spec
#print axioms ecc_p256.double_spec
#print axioms ecc_p256.to_affine_spec
#print axioms ecc_p256.base_table_spec
#print axioms ecc_p256.mul_base_spec
#print axioms ecc_p256.mul_variable_spec
#print axioms ecc_p256.decodePoint_onCurve
#print axioms ecc_p256.decompress_spec
#print axioms ecc_p256.from_coordinates_spec
#print axioms ecc_p256.from_sec1_spec
#print axioms ecc_p256.to_uncompressed_spec
#print axioms ecc_p256.to_compressed_spec
#print axioms ecc_p256.full_eq_partial
#print axioms ecc_p256.public_key_from_sec1_spec
#print axioms ecc_p256.pkRes_onCurve
#print axioms ecc_p256.reduce_once_spec
#print axioms ecc_p256.scalar_reduced_spec
#print axioms ecc_p256.from_bytes_spec
#print axioms ecc_p256.from_der_spec
#print axioms ecc_p256.digest_scalar_spec
#print axioms ecc_p256.verify_prehash_spec
#print axioms ecc_p256.vartime.verify_prehash_spec
#print axioms ecc_p256.vartime.verify_prehash_eq
#print axioms ecc_p256.vartime.verdict_eq
#print axioms ecc_p256.vartime.verify_der_spec
#print axioms ecc_p256.verify_fixed_spec
#print axioms ecc_p256.verify_der_spec
#print axioms EccP256.Curve.verify_sign
#print axioms ecc_p256.with_public_spec
#print axioms ecc_p256.secret_key_from_bytes_spec
#print axioms ecc_p256.from_scalar_spec
#print axioms ecc_p256.reduce_scalar_spec
#print axioms ecc_p256.decode_encode
#print axioms ecc_p256.diffie_hellman_spec
#print axioms ecc_p256.nonces_spec
#print axioms ecc_p256.sign_unchecked_spec
#print axioms ecc_p256.check_spec
#print axioms ecc_p256.sign_prehash_spec
#print axioms ecc_p256.sign_prehash_unhardened_spec
#print axioms ecc_p256.signature_to_bytes_spec
#print axioms ecc_p256.decodeFixed_encodeFixed
#print axioms ecc_p256.secret_key_to_bytes_spec
#print axioms ecc_p256.point_mul_spec
#print axioms ecc_p256.point_mul_base_spec
#print axioms ecc_p256.to_point_spec
#print axioms ecc_p256.point_projective_spec
#print axioms ecc_p256.random_scalar_spec
#print axioms ecc_p256.exp_spec
#print axioms ecc_p256.group_exp_element
#print axioms ecc_p256.element_to_shared_secret_spec
#print axioms ecc_p256.affine_generator_spec
#print axioms ecc_p256.wasm32.CarryOver.base_modulus
#print axioms ecc_p256.wasm32.CarryOver.scalar_modulus
#print axioms ecc_p256.wasm32.CarryOver.invert_spec
#print axioms ecc_p256.wasm32.CarryOver.sqrt_spec
#print axioms ecc_p256.wasm32.CarryOver.add_spec
#print axioms ecc_p256.wasm32.CarryOver.add_affine_spec
#print axioms ecc_p256.wasm32.CarryOver.double_spec
#print axioms ecc_p256.wasm32.CarryOver.to_affine_spec
#print axioms ecc_p256.wasm32.CarryOver.base_table_spec
#print axioms ecc_p256.wasm32.CarryOver.mul_base_spec
#print axioms ecc_p256.wasm32.CarryOver.mul_variable_spec
#print axioms ecc_p256.wasm32.CarryOver.decompress_spec
#print axioms ecc_p256.wasm32.CarryOver.from_coordinates_spec
#print axioms ecc_p256.wasm32.CarryOver.from_sec1_spec
#print axioms ecc_p256.wasm32.CarryOver.to_uncompressed_spec
#print axioms ecc_p256.wasm32.CarryOver.to_compressed_spec
#print axioms ecc_p256.wasm32.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p256.wasm32.CarryOver.reduce_once_spec
#print axioms ecc_p256.wasm32.CarryOver.scalar_reduced_spec
#print axioms ecc_p256.wasm32.CarryOver.from_bytes_spec
#print axioms ecc_p256.wasm32.CarryOver.from_der_spec
#print axioms ecc_p256.wasm32.CarryOver.digest_scalar_spec
#print axioms ecc_p256.wasm32.CarryOver.verify_prehash_spec
#print axioms ecc_p256.wasm32.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p256.wasm32.CarryOver.verify_fixed_spec
#print axioms ecc_p256.wasm32.CarryOver.verify_der_spec
#print axioms ecc_p256.wasm32.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p256.wasm32.CarryOver.vartime.verdict_eq
#print axioms ecc_p256.wasm32.CarryOver.vartime.verify_der_spec
#print axioms ecc_p256.wasm32.CarryOver.with_public_spec
#print axioms ecc_p256.wasm32.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p256.wasm32.CarryOver.from_scalar_spec
#print axioms ecc_p256.wasm32.CarryOver.reduce_scalar_spec
#print axioms ecc_p256.wasm32.CarryOver.diffie_hellman_spec
#print axioms ecc_p256.wasm32.CarryOver.nonces_spec
#print axioms ecc_p256.wasm32.CarryOver.sign_unchecked_spec
#print axioms ecc_p256.wasm32.CarryOver.check_spec
#print axioms ecc_p256.wasm32.CarryOver.sign_prehash_spec
#print axioms ecc_p256.wasm32.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_p256.wasm32.CarryOver.signature_to_bytes_spec
#print axioms ecc_p256.wasm32.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p256.wasm32.CarryOver.point_mul_spec
#print axioms ecc_p256.wasm32.CarryOver.point_mul_base_spec
#print axioms ecc_p256.wasm32.CarryOver.to_point_spec
#print axioms ecc_p256.wasm32.CarryOver.point_projective_spec
#print axioms ecc_p256.wasm32.CarryOver.random_scalar_spec
#print axioms ecc_p256.wasm32.CarryOver.exp_spec
#print axioms ecc_p256.wasm32.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p256.wasm32.CarryOver.affine_generator_spec
#print axioms ecc_p256.armv7.CarryOver.base_modulus
#print axioms ecc_p256.armv7.CarryOver.scalar_modulus
#print axioms ecc_p256.armv7.CarryOver.invert_spec
#print axioms ecc_p256.armv7.CarryOver.sqrt_spec
#print axioms ecc_p256.armv7.CarryOver.add_spec
#print axioms ecc_p256.armv7.CarryOver.add_affine_spec
#print axioms ecc_p256.armv7.CarryOver.double_spec
#print axioms ecc_p256.armv7.CarryOver.to_affine_spec
#print axioms ecc_p256.armv7.CarryOver.base_table_spec
#print axioms ecc_p256.armv7.CarryOver.mul_base_spec
#print axioms ecc_p256.armv7.CarryOver.mul_variable_spec
#print axioms ecc_p256.armv7.CarryOver.decompress_spec
#print axioms ecc_p256.armv7.CarryOver.from_coordinates_spec
#print axioms ecc_p256.armv7.CarryOver.from_sec1_spec
#print axioms ecc_p256.armv7.CarryOver.to_uncompressed_spec
#print axioms ecc_p256.armv7.CarryOver.to_compressed_spec
#print axioms ecc_p256.armv7.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p256.armv7.CarryOver.reduce_once_spec
#print axioms ecc_p256.armv7.CarryOver.scalar_reduced_spec
#print axioms ecc_p256.armv7.CarryOver.from_bytes_spec
#print axioms ecc_p256.armv7.CarryOver.from_der_spec
#print axioms ecc_p256.armv7.CarryOver.digest_scalar_spec
#print axioms ecc_p256.armv7.CarryOver.verify_prehash_spec
#print axioms ecc_p256.armv7.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p256.armv7.CarryOver.verify_fixed_spec
#print axioms ecc_p256.armv7.CarryOver.verify_der_spec
#print axioms ecc_p256.armv7.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p256.armv7.CarryOver.vartime.verdict_eq
#print axioms ecc_p256.armv7.CarryOver.vartime.verify_der_spec
#print axioms ecc_p256.armv7.CarryOver.with_public_spec
#print axioms ecc_p256.armv7.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p256.armv7.CarryOver.from_scalar_spec
#print axioms ecc_p256.armv7.CarryOver.reduce_scalar_spec
#print axioms ecc_p256.armv7.CarryOver.diffie_hellman_spec
#print axioms ecc_p256.armv7.CarryOver.nonces_spec
#print axioms ecc_p256.armv7.CarryOver.sign_unchecked_spec
#print axioms ecc_p256.armv7.CarryOver.check_spec
#print axioms ecc_p256.armv7.CarryOver.sign_prehash_spec
#print axioms ecc_p256.armv7.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_p256.armv7.CarryOver.signature_to_bytes_spec
#print axioms ecc_p256.armv7.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p256.armv7.CarryOver.point_mul_spec
#print axioms ecc_p256.armv7.CarryOver.point_mul_base_spec
#print axioms ecc_p256.armv7.CarryOver.to_point_spec
#print axioms ecc_p256.armv7.CarryOver.point_projective_spec
#print axioms ecc_p256.armv7.CarryOver.random_scalar_spec
#print axioms ecc_p256.armv7.CarryOver.exp_spec
#print axioms ecc_p256.armv7.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p256.armv7.CarryOver.affine_generator_spec
#print axioms ecc_p256.i686.CarryOver.base_modulus
#print axioms ecc_p256.i686.CarryOver.scalar_modulus
#print axioms ecc_p256.i686.CarryOver.invert_spec
#print axioms ecc_p256.i686.CarryOver.sqrt_spec
#print axioms ecc_p256.i686.CarryOver.add_spec
#print axioms ecc_p256.i686.CarryOver.add_affine_spec
#print axioms ecc_p256.i686.CarryOver.double_spec
#print axioms ecc_p256.i686.CarryOver.to_affine_spec
#print axioms ecc_p256.i686.CarryOver.base_table_spec
#print axioms ecc_p256.i686.CarryOver.mul_base_spec
#print axioms ecc_p256.i686.CarryOver.mul_variable_spec
#print axioms ecc_p256.i686.CarryOver.decompress_spec
#print axioms ecc_p256.i686.CarryOver.from_coordinates_spec
#print axioms ecc_p256.i686.CarryOver.from_sec1_spec
#print axioms ecc_p256.i686.CarryOver.to_uncompressed_spec
#print axioms ecc_p256.i686.CarryOver.to_compressed_spec
#print axioms ecc_p256.i686.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p256.i686.CarryOver.reduce_once_spec
#print axioms ecc_p256.i686.CarryOver.scalar_reduced_spec
#print axioms ecc_p256.i686.CarryOver.from_bytes_spec
#print axioms ecc_p256.i686.CarryOver.from_der_spec
#print axioms ecc_p256.i686.CarryOver.digest_scalar_spec
#print axioms ecc_p256.i686.CarryOver.verify_prehash_spec
#print axioms ecc_p256.i686.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p256.i686.CarryOver.verify_fixed_spec
#print axioms ecc_p256.i686.CarryOver.verify_der_spec
#print axioms ecc_p256.i686.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p256.i686.CarryOver.vartime.verdict_eq
#print axioms ecc_p256.i686.CarryOver.vartime.verify_der_spec
#print axioms ecc_p256.i686.CarryOver.with_public_spec
#print axioms ecc_p256.i686.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p256.i686.CarryOver.from_scalar_spec
#print axioms ecc_p256.i686.CarryOver.reduce_scalar_spec
#print axioms ecc_p256.i686.CarryOver.diffie_hellman_spec
#print axioms ecc_p256.i686.CarryOver.nonces_spec
#print axioms ecc_p256.i686.CarryOver.sign_unchecked_spec
#print axioms ecc_p256.i686.CarryOver.check_spec
#print axioms ecc_p256.i686.CarryOver.sign_prehash_spec
#print axioms ecc_p256.i686.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_p256.i686.CarryOver.signature_to_bytes_spec
#print axioms ecc_p256.i686.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p256.i686.CarryOver.point_mul_spec
#print axioms ecc_p256.i686.CarryOver.point_mul_base_spec
#print axioms ecc_p256.i686.CarryOver.to_point_spec
#print axioms ecc_p256.i686.CarryOver.point_projective_spec
#print axioms ecc_p256.i686.CarryOver.random_scalar_spec
#print axioms ecc_p256.i686.CarryOver.exp_spec
#print axioms ecc_p256.i686.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p256.i686.CarryOver.affine_generator_spec
#print axioms ecc_p256.x86.CarryOver.base_modulus
#print axioms ecc_p256.x86.CarryOver.scalar_modulus
#print axioms ecc_p256.x86.CarryOver.invert_spec
#print axioms ecc_p256.x86.CarryOver.sqrt_spec
#print axioms ecc_p256.x86.CarryOver.add_spec
#print axioms ecc_p256.x86.CarryOver.add_affine_spec
#print axioms ecc_p256.x86.CarryOver.double_spec
#print axioms ecc_p256.x86.CarryOver.to_affine_spec
#print axioms ecc_p256.x86.CarryOver.base_table_spec
#print axioms ecc_p256.x86.CarryOver.mul_base_spec
#print axioms ecc_p256.x86.CarryOver.mul_variable_spec
#print axioms ecc_p256.x86.CarryOver.decompress_spec
#print axioms ecc_p256.x86.CarryOver.from_coordinates_spec
#print axioms ecc_p256.x86.CarryOver.from_sec1_spec
#print axioms ecc_p256.x86.CarryOver.to_uncompressed_spec
#print axioms ecc_p256.x86.CarryOver.to_compressed_spec
#print axioms ecc_p256.x86.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p256.x86.CarryOver.reduce_once_spec
#print axioms ecc_p256.x86.CarryOver.scalar_reduced_spec
#print axioms ecc_p256.x86.CarryOver.from_bytes_spec
#print axioms ecc_p256.x86.CarryOver.from_der_spec
#print axioms ecc_p256.x86.CarryOver.digest_scalar_spec
#print axioms ecc_p256.x86.CarryOver.verify_prehash_spec
#print axioms ecc_p256.x86.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p256.x86.CarryOver.verify_fixed_spec
#print axioms ecc_p256.x86.CarryOver.verify_der_spec
#print axioms ecc_p256.x86.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p256.x86.CarryOver.vartime.verdict_eq
#print axioms ecc_p256.x86.CarryOver.vartime.verify_der_spec
#print axioms ecc_p256.x86.CarryOver.with_public_spec
#print axioms ecc_p256.x86.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p256.x86.CarryOver.from_scalar_spec
#print axioms ecc_p256.x86.CarryOver.reduce_scalar_spec
#print axioms ecc_p256.x86.CarryOver.diffie_hellman_spec
#print axioms ecc_p256.x86.CarryOver.nonces_spec
#print axioms ecc_p256.x86.CarryOver.sign_unchecked_spec
#print axioms ecc_p256.x86.CarryOver.check_spec
#print axioms ecc_p256.x86.CarryOver.sign_prehash_spec
#print axioms ecc_p256.x86.CarryOver.sign_prehash_unhardened_spec
#print axioms ecc_p256.x86.CarryOver.signature_to_bytes_spec
#print axioms ecc_p256.x86.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p256.x86.CarryOver.point_mul_spec
#print axioms ecc_p256.x86.CarryOver.point_mul_base_spec
#print axioms ecc_p256.x86.CarryOver.to_point_spec
#print axioms ecc_p256.x86.CarryOver.point_projective_spec
#print axioms ecc_p256.x86.CarryOver.random_scalar_spec
#print axioms ecc_p256.x86.CarryOver.exp_spec
#print axioms ecc_p256.x86.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p256.x86.CarryOver.affine_generator_spec
