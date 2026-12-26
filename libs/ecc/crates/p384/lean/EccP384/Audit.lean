/-
The axiom audit. `#audit_axioms` walks every declaration of every `EccP384` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and
fails the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines
below are the headline theorems; `check.sh` compares their output with `axioms.expected`, so any
new axiom shows as a change there.
-/
import EccP384.Proofs.Primes
import EccP384.Proofs.Order
import EccP384.Proofs.BaseTable
import EccP384.Proofs.Field
import EccP384.Proofs.Point
import EccP384.Proofs.MulBase
import EccP384.Proofs.Ecdh
import EccP384.Proofs.Sec1
import EccP384.Proofs.HybridBatch
import EccP384.Proofs.Verify
import EccP384.Proofs.Encode
import EccP384.Proofs.Vartime.Verify
import EccP384.Proofs.Vartime.Verdict
import EccP384.Proofs.Wasm32
import EccP384.Proofs.Armv7
import EccP384.Proofs.I686
import EccP384.Proofs.X86

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`EccP384).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no EccP384 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms EccP384.Primes.p_prime
#print axioms EccP384.Primes.n_prime
#print axioms EccP384.Order.n_smul_g
#print axioms EccP384.Order.g_ne_infinity
#print axioms EccP384.Order.order_exceeds_half_hasse
#print axioms EccP384.BaseTable.basePoints_spec
#print axioms ecc_p384.base_modulus
#print axioms ecc_p384.scalar_modulus
#print axioms ecc_p384.invert_spec
#print axioms ecc_p384.sqrt_spec
#print axioms EccP384.Curve.no_root
#print axioms EccP384.Curve.add_ok
#print axioms ecc_p384.add_spec
#print axioms ecc_p384.add_affine_spec
#print axioms ecc_p384.double_spec
#print axioms ecc_p384.to_affine_spec
#print axioms ecc_p384.base_table_spec
#print axioms ecc_p384.mul_base_spec
#print axioms ecc_p384.mul_variable_spec
#print axioms ecc_p384.diffie_hellman_spec
#print axioms ecc_p384.decodePoint_onCurve
#print axioms ecc_p384.decompress_spec
#print axioms ecc_p384.from_coordinates_spec
#print axioms ecc_p384.from_sec1_spec
#print axioms ecc_p384.public_key_from_sec1_spec
#print axioms ecc_p384.public_key_from_coordinates_spec
#print axioms ecc_p384.pkRes_onCurve
#print axioms ecc_p384.to_uncompressed_spec
#print axioms ecc_p384.to_compressed_spec
#print axioms EccP384.Curve.card_E
#print axioms EccP384.Curve.smul_ne_infinity
#print axioms ecc_p384.random_scalar_spec
#print axioms ecc_p384.generator_spec
#print axioms ecc_p384.exp_spec
#print axioms ecc_p384.exp_ok
#print axioms ecc_p384.element_to_shared_secret_spec
#print axioms ecc_p384.batch_to_affine_spec
#print axioms ecc_p384.exp_batch_spec
#print axioms EccP384.Curve.n_smul
#print axioms ecc_p384.full_eq_partial
#print axioms ecc_p384.reduced_spec
#print axioms ecc_p384.digest_scalar_spec
#print axioms ecc_p384.from_bytes_spec
#print axioms ecc_p384.from_der_spec
#print axioms ecc_p384.verify_prehash_spec
#print axioms ecc_p384.verify_fixed_spec
#print axioms ecc_p384.verify_der_spec
#print axioms ecc_p384.vartime.verify_prehash_spec
#print axioms ecc_p384.vartime.verify_prehash_eq
#print axioms ecc_p384.vartime.verdict_eq
#print axioms ecc_p384.vartime.verify_der_spec
#print axioms ecc_p384.secret_key_from_bytes_spec
#print axioms ecc_p384.secret_key_to_bytes_spec
#print axioms ecc_p384.public_key_spec
#print axioms ecc_p384.check_order_spec
#print axioms ecc_p384.signature_to_bytes_spec
#print axioms ecc_p384.y_bytes_spec
#print axioms ecc_p384.wasm32.CarryOver.base_modulus
#print axioms ecc_p384.wasm32.CarryOver.scalar_modulus
#print axioms ecc_p384.wasm32.CarryOver.invert_spec
#print axioms ecc_p384.wasm32.CarryOver.sqrt_spec
#print axioms ecc_p384.wasm32.CarryOver.add_spec
#print axioms ecc_p384.wasm32.CarryOver.add_affine_spec
#print axioms ecc_p384.wasm32.CarryOver.double_spec
#print axioms ecc_p384.wasm32.CarryOver.to_affine_spec
#print axioms ecc_p384.wasm32.CarryOver.base_table_spec
#print axioms ecc_p384.wasm32.CarryOver.mul_base_spec
#print axioms ecc_p384.wasm32.CarryOver.mul_variable_spec
#print axioms ecc_p384.wasm32.CarryOver.diffie_hellman_spec
#print axioms ecc_p384.wasm32.CarryOver.decompress_spec
#print axioms ecc_p384.wasm32.CarryOver.from_coordinates_spec
#print axioms ecc_p384.wasm32.CarryOver.from_sec1_spec
#print axioms ecc_p384.wasm32.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p384.wasm32.CarryOver.public_key_from_coordinates_spec
#print axioms ecc_p384.wasm32.CarryOver.to_uncompressed_spec
#print axioms ecc_p384.wasm32.CarryOver.to_compressed_spec
#print axioms ecc_p384.wasm32.CarryOver.random_scalar_spec
#print axioms ecc_p384.wasm32.CarryOver.generator_spec
#print axioms ecc_p384.wasm32.CarryOver.exp_spec
#print axioms ecc_p384.wasm32.CarryOver.exp_ok
#print axioms ecc_p384.wasm32.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p384.wasm32.CarryOver.batch_to_affine_spec
#print axioms ecc_p384.wasm32.CarryOver.exp_batch_spec
#print axioms ecc_p384.wasm32.CarryOver.reduced_spec
#print axioms ecc_p384.wasm32.CarryOver.digest_scalar_spec
#print axioms ecc_p384.wasm32.CarryOver.from_bytes_spec
#print axioms ecc_p384.wasm32.CarryOver.from_der_spec
#print axioms ecc_p384.wasm32.CarryOver.verify_prehash_spec
#print axioms ecc_p384.wasm32.CarryOver.verify_fixed_spec
#print axioms ecc_p384.wasm32.CarryOver.verify_der_spec
#print axioms ecc_p384.wasm32.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p384.wasm32.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p384.wasm32.CarryOver.vartime.verdict_eq
#print axioms ecc_p384.wasm32.CarryOver.vartime.verify_der_spec
#print axioms ecc_p384.wasm32.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p384.wasm32.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p384.wasm32.CarryOver.public_key_spec
#print axioms ecc_p384.wasm32.CarryOver.check_order_spec
#print axioms ecc_p384.wasm32.CarryOver.signature_to_bytes_spec
#print axioms ecc_p384.wasm32.CarryOver.y_bytes_spec
#print axioms ecc_p384.armv7.CarryOver.base_modulus
#print axioms ecc_p384.armv7.CarryOver.scalar_modulus
#print axioms ecc_p384.armv7.CarryOver.invert_spec
#print axioms ecc_p384.armv7.CarryOver.sqrt_spec
#print axioms ecc_p384.armv7.CarryOver.add_spec
#print axioms ecc_p384.armv7.CarryOver.add_affine_spec
#print axioms ecc_p384.armv7.CarryOver.double_spec
#print axioms ecc_p384.armv7.CarryOver.to_affine_spec
#print axioms ecc_p384.armv7.CarryOver.base_table_spec
#print axioms ecc_p384.armv7.CarryOver.mul_base_spec
#print axioms ecc_p384.armv7.CarryOver.mul_variable_spec
#print axioms ecc_p384.armv7.CarryOver.diffie_hellman_spec
#print axioms ecc_p384.armv7.CarryOver.decompress_spec
#print axioms ecc_p384.armv7.CarryOver.from_coordinates_spec
#print axioms ecc_p384.armv7.CarryOver.from_sec1_spec
#print axioms ecc_p384.armv7.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p384.armv7.CarryOver.public_key_from_coordinates_spec
#print axioms ecc_p384.armv7.CarryOver.to_uncompressed_spec
#print axioms ecc_p384.armv7.CarryOver.to_compressed_spec
#print axioms ecc_p384.armv7.CarryOver.random_scalar_spec
#print axioms ecc_p384.armv7.CarryOver.generator_spec
#print axioms ecc_p384.armv7.CarryOver.exp_spec
#print axioms ecc_p384.armv7.CarryOver.exp_ok
#print axioms ecc_p384.armv7.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p384.armv7.CarryOver.batch_to_affine_spec
#print axioms ecc_p384.armv7.CarryOver.exp_batch_spec
#print axioms ecc_p384.armv7.CarryOver.reduced_spec
#print axioms ecc_p384.armv7.CarryOver.digest_scalar_spec
#print axioms ecc_p384.armv7.CarryOver.from_bytes_spec
#print axioms ecc_p384.armv7.CarryOver.from_der_spec
#print axioms ecc_p384.armv7.CarryOver.verify_prehash_spec
#print axioms ecc_p384.armv7.CarryOver.verify_fixed_spec
#print axioms ecc_p384.armv7.CarryOver.verify_der_spec
#print axioms ecc_p384.armv7.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p384.armv7.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p384.armv7.CarryOver.vartime.verdict_eq
#print axioms ecc_p384.armv7.CarryOver.vartime.verify_der_spec
#print axioms ecc_p384.armv7.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p384.armv7.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p384.armv7.CarryOver.public_key_spec
#print axioms ecc_p384.armv7.CarryOver.check_order_spec
#print axioms ecc_p384.armv7.CarryOver.signature_to_bytes_spec
#print axioms ecc_p384.armv7.CarryOver.y_bytes_spec
#print axioms ecc_p384.i686.CarryOver.base_modulus
#print axioms ecc_p384.i686.CarryOver.scalar_modulus
#print axioms ecc_p384.i686.CarryOver.invert_spec
#print axioms ecc_p384.i686.CarryOver.sqrt_spec
#print axioms ecc_p384.i686.CarryOver.add_spec
#print axioms ecc_p384.i686.CarryOver.add_affine_spec
#print axioms ecc_p384.i686.CarryOver.double_spec
#print axioms ecc_p384.i686.CarryOver.to_affine_spec
#print axioms ecc_p384.i686.CarryOver.base_table_spec
#print axioms ecc_p384.i686.CarryOver.mul_base_spec
#print axioms ecc_p384.i686.CarryOver.mul_variable_spec
#print axioms ecc_p384.i686.CarryOver.diffie_hellman_spec
#print axioms ecc_p384.i686.CarryOver.decompress_spec
#print axioms ecc_p384.i686.CarryOver.from_coordinates_spec
#print axioms ecc_p384.i686.CarryOver.from_sec1_spec
#print axioms ecc_p384.i686.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p384.i686.CarryOver.public_key_from_coordinates_spec
#print axioms ecc_p384.i686.CarryOver.to_uncompressed_spec
#print axioms ecc_p384.i686.CarryOver.to_compressed_spec
#print axioms ecc_p384.i686.CarryOver.random_scalar_spec
#print axioms ecc_p384.i686.CarryOver.generator_spec
#print axioms ecc_p384.i686.CarryOver.exp_spec
#print axioms ecc_p384.i686.CarryOver.exp_ok
#print axioms ecc_p384.i686.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p384.i686.CarryOver.batch_to_affine_spec
#print axioms ecc_p384.i686.CarryOver.exp_batch_spec
#print axioms ecc_p384.i686.CarryOver.reduced_spec
#print axioms ecc_p384.i686.CarryOver.digest_scalar_spec
#print axioms ecc_p384.i686.CarryOver.from_bytes_spec
#print axioms ecc_p384.i686.CarryOver.from_der_spec
#print axioms ecc_p384.i686.CarryOver.verify_prehash_spec
#print axioms ecc_p384.i686.CarryOver.verify_fixed_spec
#print axioms ecc_p384.i686.CarryOver.verify_der_spec
#print axioms ecc_p384.i686.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p384.i686.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p384.i686.CarryOver.vartime.verdict_eq
#print axioms ecc_p384.i686.CarryOver.vartime.verify_der_spec
#print axioms ecc_p384.i686.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p384.i686.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p384.i686.CarryOver.public_key_spec
#print axioms ecc_p384.i686.CarryOver.check_order_spec
#print axioms ecc_p384.i686.CarryOver.signature_to_bytes_spec
#print axioms ecc_p384.i686.CarryOver.y_bytes_spec
#print axioms ecc_p384.x86.CarryOver.base_modulus
#print axioms ecc_p384.x86.CarryOver.scalar_modulus
#print axioms ecc_p384.x86.CarryOver.invert_spec
#print axioms ecc_p384.x86.CarryOver.sqrt_spec
#print axioms ecc_p384.x86.CarryOver.add_spec
#print axioms ecc_p384.x86.CarryOver.add_affine_spec
#print axioms ecc_p384.x86.CarryOver.double_spec
#print axioms ecc_p384.x86.CarryOver.to_affine_spec
#print axioms ecc_p384.x86.CarryOver.base_table_spec
#print axioms ecc_p384.x86.CarryOver.mul_base_spec
#print axioms ecc_p384.x86.CarryOver.mul_variable_spec
#print axioms ecc_p384.x86.CarryOver.diffie_hellman_spec
#print axioms ecc_p384.x86.CarryOver.decompress_spec
#print axioms ecc_p384.x86.CarryOver.from_coordinates_spec
#print axioms ecc_p384.x86.CarryOver.from_sec1_spec
#print axioms ecc_p384.x86.CarryOver.public_key_from_sec1_spec
#print axioms ecc_p384.x86.CarryOver.public_key_from_coordinates_spec
#print axioms ecc_p384.x86.CarryOver.to_uncompressed_spec
#print axioms ecc_p384.x86.CarryOver.to_compressed_spec
#print axioms ecc_p384.x86.CarryOver.random_scalar_spec
#print axioms ecc_p384.x86.CarryOver.generator_spec
#print axioms ecc_p384.x86.CarryOver.exp_spec
#print axioms ecc_p384.x86.CarryOver.exp_ok
#print axioms ecc_p384.x86.CarryOver.element_to_shared_secret_spec
#print axioms ecc_p384.x86.CarryOver.batch_to_affine_spec
#print axioms ecc_p384.x86.CarryOver.exp_batch_spec
#print axioms ecc_p384.x86.CarryOver.reduced_spec
#print axioms ecc_p384.x86.CarryOver.digest_scalar_spec
#print axioms ecc_p384.x86.CarryOver.from_bytes_spec
#print axioms ecc_p384.x86.CarryOver.from_der_spec
#print axioms ecc_p384.x86.CarryOver.verify_prehash_spec
#print axioms ecc_p384.x86.CarryOver.verify_fixed_spec
#print axioms ecc_p384.x86.CarryOver.verify_der_spec
#print axioms ecc_p384.x86.CarryOver.vartime.verify_prehash_spec
#print axioms ecc_p384.x86.CarryOver.vartime.verify_prehash_eq
#print axioms ecc_p384.x86.CarryOver.vartime.verdict_eq
#print axioms ecc_p384.x86.CarryOver.vartime.verify_der_spec
#print axioms ecc_p384.x86.CarryOver.secret_key_from_bytes_spec
#print axioms ecc_p384.x86.CarryOver.secret_key_to_bytes_spec
#print axioms ecc_p384.x86.CarryOver.public_key_spec
#print axioms ecc_p384.x86.CarryOver.check_order_spec
#print axioms ecc_p384.x86.CarryOver.signature_to_bytes_spec
#print axioms ecc_p384.x86.CarryOver.y_bytes_spec
