/-
The host's theorems, carried over to the WebAssembly extraction (`EccField.Transport`) on top of
ecc-field's WebAssembly theorems. `Wasm32.lean` states what they prove.
-/
import EccP256.Wasm32.Transport
import EccP256.Proofs.Wasm32Words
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over
  ecc_p256.base_modulus ecc_p256.scalar_modulus ecc_p256.invert_spec ecc_p256.sqrt_spec
  ecc_p256.add_spec ecc_p256.add_affine_spec ecc_p256.double_spec ecc_p256.to_affine_spec
  ecc_p256.base_table_spec ecc_p256.mul_base_spec ecc_p256.mul_variable_spec
  ecc_p256.decompress_spec ecc_p256.from_coordinates_spec ecc_p256.from_sec1_spec
  ecc_p256.to_uncompressed_spec ecc_p256.to_compressed_spec ecc_p256.public_key_from_sec1_spec
  ecc_p256.reduce_once_spec ecc_p256.scalar_reduced_spec ecc_p256.from_bytes_spec
  ecc_p256.from_der_spec ecc_p256.digest_scalar_spec ecc_p256.verify_prehash_spec
  ecc_p256.verify_fixed_spec ecc_p256.verify_der_spec ecc_p256.with_public_spec
  ecc_p256.secret_key_from_bytes_spec ecc_p256.from_scalar_spec ecc_p256.reduce_scalar_spec
  ecc_p256.diffie_hellman_spec ecc_p256.nonces_spec ecc_p256.sign_unchecked_spec
  ecc_p256.check_spec ecc_p256.sign_prehash_spec ecc_p256.sign_prehash_unhardened_spec
  ecc_p256.signature_to_bytes_spec ecc_p256.secret_key_to_bytes_spec ecc_p256.point_mul_spec
  ecc_p256.point_mul_base_spec ecc_p256.to_point_spec ecc_p256.point_projective_spec
  ecc_p256.random_scalar_spec ecc_p256.exp_spec ecc_p256.element_to_shared_secret_spec
  ecc_p256.affine_generator_spec ecc_p256.vartime.verify_prehash_spec
  ecc_p256.vartime.verify_prehash_eq ecc_p256.vartime.verdict_eq ecc_p256.vartime.verify_der_spec
