/-
The host's theorems, carried over to the x86_64 extraction (`EccField.Transport`). `X86.lean` states what they prove.
-/
import EccField.X86.Transport
import EccField.Proofs.Public
import EccField.Proofs.Mont
import EccField.Proofs.Safegcd
import EccField.Proofs.Bytes
import EccField.Proofs.Octets
import EccField.Proofs.SafegcdBound
import EccField.Proofs.WideVartime

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
carry_over_field_x86
  ecc_field.mul_spec ecc_field.square_spec ecc_field.sub_mod_spec
  ecc_field.add_mod_spec ecc_field.pow_spec ecc_field.new_spec ecc_field.fe_add_spec
  ecc_field.fe_double_spec ecc_field.fe_sub_spec ecc_field.fe_neg_spec ecc_field.fe_mul_spec
  ecc_field.fe_square_spec ecc_field.fe_pow_vartime_spec ecc_field.safegcd_invert_correct
  ecc_field.safegcd_invert_six_correct
  ecc_field.modulus4_invert_spec ecc_field.fe_invert_spec ecc_field.fe_select_spec
  ecc_field.fe_is_zero_spec ecc_field.fe_ct_eq_spec ecc_field.fe_eq_vartime_spec
  ecc_field.fe_is_odd_spec ecc_field.fe_from_canonical_spec ecc_field.fe_from_canonical_const_spec
  ecc_field.fe_from_limbs_reduced_spec
  ecc_field.limbs_from_be_bytes_spec ecc_field.limbs_to_be_bytes_spec
  ecc_field.limbs_from_le_bytes_spec ecc_field.limbs_to_le_bytes_spec
  ecc_field.fe_from_montgomery_form_spec ecc_field.fe_to_canonical_spec
  ecc_field.fe_from_be_bytes_spec ecc_field.fe_from_be_bytes_ofOctets
  ecc_field.fe_write_be_bytes_spec ecc_field.public_mul_spec ecc_field.new_public_spec
  ecc_field.pow_public_spec ecc_field.wide_mont_mul_spec ecc_field.wide_mont_square_spec
  ecc_field.wide_pow_vartime_spec
