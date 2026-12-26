/-
The axiom audit. `#audit_axioms` walks every declaration of every `RsaVerify` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below
are the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom
is a visible change.
-/
import RsaVerify.Proofs.Tls
import RsaVerify.Proofs.Wasm32Carried
import RsaVerify.Proofs.Armv7Carried
import RsaVerify.Proofs.I686Carried
import RsaVerify.Proofs.X86
import RsaVerify.Proofs.Wasm32Carry
import RsaVerify.Proofs.Armv7Carry
import RsaVerify.Proofs.I686Carry
import RsaVerify.Proofs.Wasm32Statements
import RsaVerify.Proofs.Armv7Statements
import RsaVerify.Proofs.I686Statements

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`RsaVerify).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no RsaVerify declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms
#print axioms RsaVerify.strip_leading_zeros_spec
#print axioms RsaVerify.less_than_spec
#print axioms RsaVerify.os2ip_spec
#print axioms RsaVerify.octet_spec
#print axioms RsaVerify.i2osp_spec
#print axioms RsaVerify.new_spec
#print axioms RsaVerify.modulus_bits_spec
#print axioms RsaVerify.modulus_len_spec
#print axioms RsaVerify.rsavp1_limbs_spec
#print axioms RsaVerify.rsavp1_spec
#print axioms RsaVerify.output_len_spec
#print axioms RsaVerify.digest_info_prefix_spec
#print axioms RsaVerify.too_long_spec
#print axioms RsaVerify.sha2_lawful
#print axioms RsaVerify.mgf1_xor_spec
#print axioms RsaVerify.emsa_pkcs1v15_matches_spec
#print axioms RsaVerify.emsa_pkcs1v15_unprefixed_matches_spec
#print axioms RsaVerify.check_encoding_spec
#print axioms RsaVerify.unmask_spec
#print axioms RsaVerify.emsa_pss_verify_spec
#print axioms RsaVerify.representative_spec
#print axioms RsaVerify.output_spec
#print axioms RsaVerify.verify_pkcs1v15_spec
#print axioms RsaVerify.verify_pkcs1v15_unprefixed_spec
#print axioms RsaVerify.verify_pss_spec
#print axioms RsaVerify.verify_pkcs1v15_correct
#print axioms RsaVerify.verify_pkcs1v15_unprefixed_correct
#print axioms RsaVerify.verify_pss_correct
#print axioms RsaVerify.oidOf_eq
#print axioms RsaVerify.is_negative_spec
#print axioms RsaVerify.integer_less_than_spec
#print axioms RsaVerify.minimal_spec
#print axioms RsaVerify.equals_spec
#print axioms RsaVerify.to_usize_saturating_spec
#print axioms RsaVerify.hash_id_of_spec
#print axioms RsaVerify.pkcs1v15_hash_of_spec
#print axioms RsaVerify.pss_resolve_spec
#print axioms RsaVerify.key_algorithm_spec
#print axioms RsaVerify.signature_algorithm_spec
#print axioms RsaVerify.signature_allowed_spec
#print axioms RsaVerify.signature_verify_spec
#print axioms RsaVerify.certificate_verify_correct
#print axioms RsaVerify.pss_schemes_spec
#print axioms RsaVerify.pkcs1_schemes_spec
#print axioms RsaVerify.pss_params_id_spec
#print axioms RsaVerify.pss_scheme_verify_spec
#print axioms RsaVerify.pkcs1_scheme_verify_spec
#print axioms RsaVerify.key_allowed_spec

#print axioms RsaVerify.Wasm32.strip_leading_zeros_spec
#print axioms RsaVerify.Wasm32.less_than_spec
#print axioms RsaVerify.Wasm32.os2ip_spec
#print axioms RsaVerify.Wasm32.octet_spec
#print axioms RsaVerify.Wasm32.i2osp_spec
#print axioms RsaVerify.Wasm32.new_spec
#print axioms RsaVerify.Wasm32.modulus_bits_spec
#print axioms RsaVerify.Wasm32.modulus_len_spec
#print axioms RsaVerify.Wasm32.rsavp1_limbs_spec
#print axioms RsaVerify.Wasm32.rsavp1_spec
#print axioms RsaVerify.Wasm32.output_len_spec
#print axioms RsaVerify.Wasm32.digest_info_prefix_spec
#print axioms RsaVerify.Wasm32.too_long_spec
#print axioms RsaVerify.Wasm32.sha2_lawful
#print axioms RsaVerify.Wasm32.mgf1_xor_spec
#print axioms RsaVerify.Wasm32.emsa_pkcs1v15_matches_spec
#print axioms RsaVerify.Wasm32.emsa_pkcs1v15_unprefixed_matches_spec
#print axioms RsaVerify.Wasm32.check_encoding_spec
#print axioms RsaVerify.Wasm32.unmask_spec
#print axioms RsaVerify.Wasm32.emsa_pss_verify_spec
#print axioms RsaVerify.Wasm32.representative_spec
#print axioms RsaVerify.Wasm32.output_spec
#print axioms RsaVerify.Wasm32.verify_pkcs1v15_spec
#print axioms RsaVerify.Wasm32.verify_pkcs1v15_unprefixed_spec
#print axioms RsaVerify.Wasm32.verify_pss_spec
#print axioms RsaVerify.Wasm32.verify_pkcs1v15_correct
#print axioms RsaVerify.Wasm32.verify_pkcs1v15_unprefixed_correct
#print axioms RsaVerify.Wasm32.verify_pss_correct
#print axioms RsaVerify.Wasm32.is_negative_spec
#print axioms RsaVerify.Wasm32.integer_less_than_spec
#print axioms RsaVerify.Wasm32.minimal_spec
#print axioms RsaVerify.Wasm32.equals_spec
#print axioms RsaVerify.Wasm32.to_usize_saturating_spec
#print axioms RsaVerify.Wasm32.hash_id_of_spec
#print axioms RsaVerify.Wasm32.pkcs1v15_hash_of_spec
#print axioms RsaVerify.Wasm32.pss_resolve_spec
#print axioms RsaVerify.Wasm32.key_algorithm_spec
#print axioms RsaVerify.Wasm32.signature_algorithm_spec
#print axioms RsaVerify.Wasm32.signature_allowed_spec
#print axioms RsaVerify.Wasm32.signature_verify_spec
#print axioms RsaVerify.Wasm32.certificate_verify_correct
#print axioms RsaVerify.Wasm32.pss_schemes_spec
#print axioms RsaVerify.Wasm32.pkcs1_schemes_spec
#print axioms RsaVerify.Wasm32.pss_params_id_spec
#print axioms RsaVerify.Wasm32.pss_scheme_verify_spec
#print axioms RsaVerify.Wasm32.pkcs1_scheme_verify_spec
#print axioms RsaVerify.Wasm32.key_allowed_spec
#print axioms rsa_verify.wasm32.new_spec
#print axioms rsa_verify.wasm32.verify_pkcs1v15_unprefixed_correct
#print axioms rsa_verify.wasm32.pss_scheme_verify_spec
#print axioms rsa_verify.wasm32.pkcs1_scheme_verify_spec
#print axioms rsa_verify.wasm32.certificate_verify_correct
#print axioms RsaVerify.Armv7.strip_leading_zeros_spec
#print axioms RsaVerify.Armv7.less_than_spec
#print axioms RsaVerify.Armv7.os2ip_spec
#print axioms RsaVerify.Armv7.octet_spec
#print axioms RsaVerify.Armv7.i2osp_spec
#print axioms RsaVerify.Armv7.new_spec
#print axioms RsaVerify.Armv7.modulus_bits_spec
#print axioms RsaVerify.Armv7.modulus_len_spec
#print axioms RsaVerify.Armv7.rsavp1_limbs_spec
#print axioms RsaVerify.Armv7.rsavp1_spec
#print axioms RsaVerify.Armv7.output_len_spec
#print axioms RsaVerify.Armv7.digest_info_prefix_spec
#print axioms RsaVerify.Armv7.too_long_spec
#print axioms RsaVerify.Armv7.sha2_lawful
#print axioms RsaVerify.Armv7.mgf1_xor_spec
#print axioms RsaVerify.Armv7.emsa_pkcs1v15_matches_spec
#print axioms RsaVerify.Armv7.emsa_pkcs1v15_unprefixed_matches_spec
#print axioms RsaVerify.Armv7.check_encoding_spec
#print axioms RsaVerify.Armv7.unmask_spec
#print axioms RsaVerify.Armv7.emsa_pss_verify_spec
#print axioms RsaVerify.Armv7.representative_spec
#print axioms RsaVerify.Armv7.output_spec
#print axioms RsaVerify.Armv7.verify_pkcs1v15_spec
#print axioms RsaVerify.Armv7.verify_pkcs1v15_unprefixed_spec
#print axioms RsaVerify.Armv7.verify_pss_spec
#print axioms RsaVerify.Armv7.verify_pkcs1v15_correct
#print axioms RsaVerify.Armv7.verify_pkcs1v15_unprefixed_correct
#print axioms RsaVerify.Armv7.verify_pss_correct
#print axioms RsaVerify.Armv7.is_negative_spec
#print axioms RsaVerify.Armv7.integer_less_than_spec
#print axioms RsaVerify.Armv7.minimal_spec
#print axioms RsaVerify.Armv7.equals_spec
#print axioms RsaVerify.Armv7.to_usize_saturating_spec
#print axioms RsaVerify.Armv7.hash_id_of_spec
#print axioms RsaVerify.Armv7.pkcs1v15_hash_of_spec
#print axioms RsaVerify.Armv7.pss_resolve_spec
#print axioms RsaVerify.Armv7.key_algorithm_spec
#print axioms RsaVerify.Armv7.signature_algorithm_spec
#print axioms RsaVerify.Armv7.signature_allowed_spec
#print axioms RsaVerify.Armv7.signature_verify_spec
#print axioms RsaVerify.Armv7.certificate_verify_correct
#print axioms RsaVerify.Armv7.pss_schemes_spec
#print axioms RsaVerify.Armv7.pkcs1_schemes_spec
#print axioms RsaVerify.Armv7.pss_params_id_spec
#print axioms RsaVerify.Armv7.pss_scheme_verify_spec
#print axioms RsaVerify.Armv7.pkcs1_scheme_verify_spec
#print axioms RsaVerify.Armv7.key_allowed_spec
#print axioms rsa_verify.armv7.new_spec
#print axioms rsa_verify.armv7.verify_pkcs1v15_unprefixed_correct
#print axioms rsa_verify.armv7.pss_scheme_verify_spec
#print axioms rsa_verify.armv7.pkcs1_scheme_verify_spec
#print axioms rsa_verify.armv7.certificate_verify_correct
#print axioms RsaVerify.I686.strip_leading_zeros_spec
#print axioms RsaVerify.I686.less_than_spec
#print axioms RsaVerify.I686.os2ip_spec
#print axioms RsaVerify.I686.octet_spec
#print axioms RsaVerify.I686.i2osp_spec
#print axioms RsaVerify.I686.new_spec
#print axioms RsaVerify.I686.modulus_bits_spec
#print axioms RsaVerify.I686.modulus_len_spec
#print axioms RsaVerify.I686.rsavp1_limbs_spec
#print axioms RsaVerify.I686.rsavp1_spec
#print axioms RsaVerify.I686.output_len_spec
#print axioms RsaVerify.I686.digest_info_prefix_spec
#print axioms RsaVerify.I686.too_long_spec
#print axioms RsaVerify.I686.sha2_lawful
#print axioms RsaVerify.I686.mgf1_xor_spec
#print axioms RsaVerify.I686.emsa_pkcs1v15_matches_spec
#print axioms RsaVerify.I686.emsa_pkcs1v15_unprefixed_matches_spec
#print axioms RsaVerify.I686.check_encoding_spec
#print axioms RsaVerify.I686.unmask_spec
#print axioms RsaVerify.I686.emsa_pss_verify_spec
#print axioms RsaVerify.I686.representative_spec
#print axioms RsaVerify.I686.output_spec
#print axioms RsaVerify.I686.verify_pkcs1v15_spec
#print axioms RsaVerify.I686.verify_pkcs1v15_unprefixed_spec
#print axioms RsaVerify.I686.verify_pss_spec
#print axioms RsaVerify.I686.verify_pkcs1v15_correct
#print axioms RsaVerify.I686.verify_pkcs1v15_unprefixed_correct
#print axioms RsaVerify.I686.verify_pss_correct
#print axioms RsaVerify.I686.is_negative_spec
#print axioms RsaVerify.I686.integer_less_than_spec
#print axioms RsaVerify.I686.minimal_spec
#print axioms RsaVerify.I686.equals_spec
#print axioms RsaVerify.I686.to_usize_saturating_spec
#print axioms RsaVerify.I686.hash_id_of_spec
#print axioms RsaVerify.I686.pkcs1v15_hash_of_spec
#print axioms RsaVerify.I686.pss_resolve_spec
#print axioms RsaVerify.I686.key_algorithm_spec
#print axioms RsaVerify.I686.signature_algorithm_spec
#print axioms RsaVerify.I686.signature_allowed_spec
#print axioms RsaVerify.I686.signature_verify_spec
#print axioms RsaVerify.I686.certificate_verify_correct
#print axioms RsaVerify.I686.pss_schemes_spec
#print axioms RsaVerify.I686.pkcs1_schemes_spec
#print axioms RsaVerify.I686.pss_params_id_spec
#print axioms RsaVerify.I686.pss_scheme_verify_spec
#print axioms RsaVerify.I686.pkcs1_scheme_verify_spec
#print axioms RsaVerify.I686.key_allowed_spec
#print axioms rsa_verify.i686.new_spec
#print axioms rsa_verify.i686.verify_pkcs1v15_unprefixed_correct
#print axioms rsa_verify.i686.pss_scheme_verify_spec
#print axioms rsa_verify.i686.pkcs1_scheme_verify_spec
#print axioms rsa_verify.i686.certificate_verify_correct
#print axioms rsa_verify.x86.public_key.PublicKey.new.host_eq
#print axioms rsa_verify.x86.verify.verify_pkcs1v15_unprefixed.host_eq
#print axioms rsa_verify.x86.tls.PssScheme.verify.host_eq
#print axioms rsa_verify.x86.tls.Pkcs1Scheme.verify.host_eq
#print axioms rsa_verify.x86.x509.signature_algorithm.host_eq
#print axioms rsa_verify.x86.x509.key_algorithm.host_eq
#print axioms rsa_verify.x86.x509.signature_allowed.host_eq
#print axioms rsa_verify.x86.x509.SignatureAlgorithm.verify.host_eq
#print axioms rsa_verify.x86.new_spec
#print axioms rsa_verify.x86.verify_pkcs1v15_unprefixed_correct
#print axioms rsa_verify.x86.pss_scheme_verify_spec
#print axioms rsa_verify.x86.pkcs1_scheme_verify_spec
#print axioms rsa_verify.x86.certificate_verify_correct
#print axioms rsa_verify.wasm32.x509.key_algorithm.host_eq
#print axioms rsa_verify.wasm32.x509.signature_algorithm.host_eq
#print axioms rsa_verify.wasm32.x509.signature_allowed.host_eq
#print axioms rsa_verify.wasm32.x509.pkcs1v15_hash_of.host_eq
#print axioms rsa_verify.wasm32.asn1.Integer.equals.host_eq
#print axioms rsa_verify.armv7.x509.key_algorithm.host_eq
#print axioms rsa_verify.armv7.x509.signature_algorithm.host_eq
#print axioms rsa_verify.armv7.x509.signature_allowed.host_eq
#print axioms rsa_verify.armv7.x509.pkcs1v15_hash_of.host_eq
#print axioms rsa_verify.armv7.asn1.Integer.equals.host_eq
#print axioms rsa_verify.i686.x509.key_algorithm.host_eq
#print axioms rsa_verify.i686.x509.signature_algorithm.host_eq
#print axioms rsa_verify.i686.x509.signature_allowed.host_eq
#print axioms rsa_verify.i686.x509.pkcs1v15_hash_of.host_eq
#print axioms rsa_verify.i686.asn1.Integer.equals.host_eq
