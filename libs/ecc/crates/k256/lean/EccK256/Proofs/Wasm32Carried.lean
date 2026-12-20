/-
The host's theorems, carried over to the WebAssembly extraction (`EccField.Transport`) on top of the
theorem about `base_field::wide` in `Wasm32Words.lean` and ecc-field's WebAssembly theorems.
`Wasm32.lean` states what they prove.
-/
import EccK256.Proofs.Wasm32Words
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over
  ecc_k256.base_modulus ecc_k256.scalar_modulus ecc_k256.mul_spec ecc_k256.square_spec
  ecc_k256.addB ecc_k256.subB ecc_k256.negB ecc_k256.invert_spec ecc_k256.sqrt_spec
  ecc_k256.from_be_bytesB ecc_k256.write_be_bytesB ecc_k256.add_spec ecc_k256.add_affine_spec
  ecc_k256.double_spec ecc_k256.to_affine_spec ecc_k256.generator_spec ecc_k256.base_table_spec
  ecc_k256.mul_base_spec ecc_k256.split_spec ecc_k256.magnitude_spec ecc_k256.mul_variable_spec
  ecc_k256.double_mul_vartime_spec ecc_k256.decompress_spec ecc_k256.from_coordinates_spec
  ecc_k256.from_sec1_spec ecc_k256.to_uncompressed_spec ecc_k256.to_compressed_spec
  ecc_k256.public_key_from_sec1_spec ecc_k256.reduce_once_spec ecc_k256.scalar_reduced_spec
  ecc_k256.reduce_scalar_spec ecc_k256.with_public_spec ecc_k256.secret_key_from_bytes_spec
  ecc_k256.from_scalar_spec ecc_k256.secret_key_to_bytes_spec ecc_k256.from_scalars_spec
  ecc_k256.from_be_bytes_spec ecc_k256.from_bytes_spec ecc_k256.signature_to_bytes_spec
  ecc_k256.digest_scalar_spec ecc_k256.verify_prehash_spec ecc_k256.verify_fixed_spec
  ecc_k256.is_low_s_eq ecc_k256.normalize_s_spec ecc_k256.verify_prehash_low_s_spec
  ecc_k256.nonces_spec ecc_k256.sign_unchecked_spec ecc_k256.verifies_with_recovery_spec
  ecc_k256.check_spec ecc_k256.low_s_spec ecc_k256.sign_prehash_spec
  ecc_k256.sign_prehash_unhardened_spec ecc_k256.sign_prehash_unnormalized_spec
  ecc_k256.recovery_terms_spec ecc_k256.recovered_key_spec ecc_k256.recover_prehash_spec
  ecc_k256.recover_prehash_secret_spec ecc_k256.recover_signed ecc_k256.to_byte_spec
  ecc_k256.from_byte_spec ecc_k256.point_mul_spec ecc_k256.point_mul_base_spec
  ecc_k256.to_point_spec ecc_k256.point_projective_spec ecc_k256.x_bytes_spec
  ecc_k256.y_bytes_spec ecc_k256.affine_generator_spec
