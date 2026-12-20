/-
The axiom audit. `#audit_axioms` walks every declaration of every `RsaVerify` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below
are the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom
is a visible change.
-/
import RsaVerify.Proofs.Tls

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
