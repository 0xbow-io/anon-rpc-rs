/-
The 64-bit proofs, carried over to x86_64 (`Ecc25519.X86.Transport`). x86_64 compiles the host's
code: the 64-bit field (`field::radix51`) and the host's `scalar::mac` and `scalar::to_scalar`, so
every proof carries over, the field's included. `CarryOver` states
what the ones a caller reads prove.
-/
import Ecc25519.X86.Transport
import Ecc25519.Proofs.Field
import Ecc25519.Proofs.Scalar
import Ecc25519.Proofs.ScalarReduce
import Ecc25519.Proofs.Sqrt
import Ecc25519.Proofs.EdwardsMul
import Ecc25519.Proofs.EdwardsDouble
import Ecc25519.Proofs.EdwardsMontgomery
import Ecc25519.Proofs.EdwardsDecodeSpec
import Ecc25519.Proofs.CurveIdentities

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
carry_over_25519_x86
  ecc_25519.fe_add ecc_25519.fe_sub ecc_25519.fe_mul ecc_25519.fe_square ecc_25519.fe_neg
  ecc_25519.fe_ct_eq ecc_25519.fe_is_zero ecc_25519.fe_is_negative ecc_25519.fe_invert
  ecc_25519.scalar.reduce_259_spec ecc_25519.scalar.reduce_512_spec
  ecc_25519.scalar.from_wide_bytes_spec ecc_25519.scalar.reduce_wide_bytes_spec
  ecc_25519.scalar.from_bytes_reduced_spec ecc_25519.scalar.from_canonical_bytes_spec
  ecc_25519.scalar.to_bytes_spec ecc_25519.square_n_spec ecc_25519.pow_p58_spec
  ecc_25519.sqrt_ratio_spec ecc_25519.add_spec ecc_25519.double_spec ecc_25519.neg_spec
  ecc_25519.compress_spec ecc_25519.compress_encode ecc_25519.decompress_spec
  ecc_25519.decompress_strict_spec ecc_25519.decompress_lenient_spec ecc_25519.pt_ct_eq_spec
  ecc_25519.is_identity_spec ecc_25519.mul_by_cofactor_spec ecc_25519.is_small_order_curve_spec
  ecc_25519.sub_curve_spec ecc_25519.mul_curve_spec ecc_25519.mul_base_spec ecc_25519.naf_spec
  ecc_25519.mul_base_double_vartime_spec ecc_25519.to_montgomery_spec
