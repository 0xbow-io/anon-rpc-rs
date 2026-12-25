/-
The host's theorems, carried over to the wasm32 `simd128` build's extraction (`RsaVerify.Transport`)
on top of ecc-field's theorems for the target and the hashers' facts in `Wasm32Sha2.lean`.
`Wasm32.lean` states what the headline ones prove.
-/
import RsaVerify.Proofs.Wasm32Sha2
import EccField.Proofs.Wasm32Carried
import RsaVerify.Proofs.Tls

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
carry_over_rsa_wasm32
  RsaVerify.strip_leading_zeros_spec RsaVerify.less_than_spec RsaVerify.os2ip_spec
  RsaVerify.octet_spec RsaVerify.i2osp_spec RsaVerify.new_spec RsaVerify.modulus_bits_spec
  RsaVerify.modulus_len_spec RsaVerify.rsavp1_limbs_spec RsaVerify.rsavp1_spec
  RsaVerify.output_len_spec RsaVerify.digest_info_prefix_spec RsaVerify.too_long_spec
  RsaVerify.sha2_lawful RsaVerify.mgf1_xor_spec RsaVerify.emsa_pkcs1v15_matches_spec
  RsaVerify.emsa_pkcs1v15_unprefixed_matches_spec RsaVerify.check_encoding_spec
  RsaVerify.unmask_spec RsaVerify.emsa_pss_verify_spec RsaVerify.representative_spec
  RsaVerify.output_spec RsaVerify.verify_pkcs1v15_spec RsaVerify.verify_pkcs1v15_unprefixed_spec
  RsaVerify.verify_pss_spec RsaVerify.verify_pkcs1v15_correct
  RsaVerify.verify_pkcs1v15_unprefixed_correct RsaVerify.verify_pss_correct
  RsaVerify.is_negative_spec RsaVerify.integer_less_than_spec RsaVerify.minimal_spec
  RsaVerify.equals_spec RsaVerify.to_usize_saturating_spec RsaVerify.hash_id_of_spec
  RsaVerify.pkcs1v15_hash_of_spec RsaVerify.pss_resolve_spec RsaVerify.key_algorithm_spec
  RsaVerify.signature_algorithm_spec RsaVerify.signature_allowed_spec
  RsaVerify.signature_verify_spec RsaVerify.certificate_verify_correct RsaVerify.pss_schemes_spec
  RsaVerify.pkcs1_schemes_spec RsaVerify.pss_params_id_spec RsaVerify.pss_scheme_verify_spec
  RsaVerify.pkcs1_scheme_verify_spec RsaVerify.key_allowed_spec
