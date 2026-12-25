/-
The host's theorems, carried over to the 32-bit ARM extraction (`EccField.Transport`) on top of
ecc-field's 32-bit ARM theorems. `Armv7.lean` states what they prove.
-/
import EccP384.Armv7.Transport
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_p384_armv7
  ecc_p384.base_modulus ecc_p384.scalar_modulus ecc_p384.invert_spec ecc_p384.sqrt_spec
  ecc_p384.add_spec ecc_p384.add_affine_spec ecc_p384.double_spec ecc_p384.to_affine_spec
  ecc_p384.base_table_spec ecc_p384.mul_base_spec ecc_p384.mul_variable_spec
  ecc_p384.diffie_hellman_spec ecc_p384.decompress_spec ecc_p384.from_coordinates_spec
  ecc_p384.from_sec1_spec ecc_p384.public_key_from_sec1_spec
  ecc_p384.public_key_from_coordinates_spec ecc_p384.to_uncompressed_spec
  ecc_p384.to_compressed_spec ecc_p384.random_scalar_spec ecc_p384.generator_spec
  ecc_p384.exp_spec ecc_p384.exp_ok ecc_p384.element_to_shared_secret_spec
  ecc_p384.batch_to_affine_spec ecc_p384.exp_batch_spec ecc_p384.reduced_spec
  ecc_p384.digest_scalar_spec ecc_p384.from_bytes_spec ecc_p384.from_der_spec
  ecc_p384.verify_prehash_spec ecc_p384.verify_fixed_spec ecc_p384.verify_der_spec
  ecc_p384.secret_key_from_bytes_spec ecc_p384.secret_key_to_bytes_spec ecc_p384.public_key_spec
  ecc_p384.check_order_spec ecc_p384.signature_to_bytes_spec ecc_p384.y_bytes_spec
  ecc_p384.vartime.verify_prehash_spec ecc_p384.vartime.verify_prehash_eq
  ecc_p384.vartime.verdict_eq ecc_p384.vartime.verify_der_spec
