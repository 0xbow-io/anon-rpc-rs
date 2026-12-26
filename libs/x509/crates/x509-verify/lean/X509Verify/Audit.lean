/-
The axiom audit. `#audit_axioms` walks every declaration of every `X509Verify` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import X509Verify.Funs
import X509Verify.Proofs.Header
import X509Verify.Proofs.Reader
import X509Verify.Proofs.Wasm32
import X509Verify.Proofs.Armv7
import X509Verify.Proofs.I686
import X509Verify.Proofs.X86
import X509Verify.Proofs.Prims
import X509Verify.Proofs.Oid
import X509Verify.Proofs.Values
import X509Verify.Proofs.Times
import X509Verify.Proofs.Strings
import X509Verify.Proofs.Universal
import X509Verify.Proofs.Walk
import X509Verify.Proofs.Certificate
import X509Verify.Proofs.Decoded
import X509Verify.Proofs.Names
import X509Verify.Proofs.RsaValues
import X509Verify.Proofs.RsaParams
import X509Verify.Proofs.RsaAlgorithm
import X509Verify.Proofs.Keys
import X509Verify.Proofs.PublicKey
import X509Verify.Proofs.Algorithm
import X509Verify.Proofs.Signature
import X509Verify.Proofs.MerkleArith
import X509Verify.Proofs.Merkle
import X509Verify.Proofs.Consistency
import X509Verify.Proofs.MtcVerify
import X509Verify.Proofs.PathVerify

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`X509Verify).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no X509Verify declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms X509Verify.decode_tag_spec
#print axioms X509Verify.decode_length_spec
#print axioms X509Verify.read_tlv_spec
#print axioms X509Verify.new_spec
#print axioms X509Verify.is_empty_spec
#print axioms X509Verify.finish_spec
#print axioms X509Verify.any_spec
#print axioms X509Verify.element_spec
#print axioms X509Verify.peek_tag_spec
#print axioms X509Verify.optional_spec
#print axioms X509Verify.only_spec
#print axioms X509Verify.integer_spec
#print axioms X509Verify.oid_spec
#print axioms X509Verify.bit_string_spec
#print axioms X509Verify.universal_spec
#print axioms X509Verify.context_spec
#print axioms X509Verify.context_constructed_spec
#print axioms X509Verify.decode_boolean_spec
#print axioms X509Verify.check_integer_spec
#print axioms X509Verify.decode_null_spec
#print axioms X509Verify.decode_bit_string_spec
#print axioms X509Verify.octets_spec
#print axioms X509Verify.bit_spec
#print axioms X509Verify.named_bits_minimal_spec
#print axioms X509Verify.subidentifier_at_spec
#print axioms X509Verify.check_oid_spec
#print axioms X509Verify.check_relative_oid_spec
#print axioms X509Verify.padded_le_spec
#print axioms X509Verify.integer_to_u128_spec
#print axioms X509Verify.decode_time_tail_spec
#print axioms X509Verify.decode_utc_time_spec
#print axioms X509Verify.decode_generalized_time_spec
#print axioms X509Verify.seconds_spec
#print axioms X509Verify.check_string_spec
#print axioms X509Verify.decode_universal_spec
#print axioms X509Verify.primitive_only_spec
#print axioms X509Verify.decodeValue_split
#print axioms X509Verify.primitive_spec
#print axioms X509Verify.check_open_spec
#print axioms X509Verify.walk_frame
#print axioms X509Verify.lone_primitive_spec
#print axioms X509Verify.decode_with_spec
#print axioms X509Verify.decode_spec
#print axioms X509Verify.decode_element_spec
#print axioms X509Verify.components_spec
#print axioms X509Verify.decodeOid_injective
#print axioms X509Verify.name_spec
#print axioms X509Verify.extensions_spec
#print axioms X509Verify.find_spec
#print axioms X509Verify.tbs_certificate_spec
#print axioms X509Verify.certificate_decode_spec
#print axioms X509Verify.general_name_spec
#print axioms X509Verify.prefix_mask_spec
#print axioms X509Verify.general_subtree_spec
#print axioms X509Verify.extensions_decode_spec
#print axioms X509Verify.prepared_spec
#print axioms X509Verify.attributes_match_spec
#print axioms X509Verify.encoding_unique
#print axioms X509Verify.name_within_spec
#print axioms X509Verify.name_matches_spec
#print axioms X509Verify.dns_matches_spec
#print axioms X509Verify.dns_within_spec
#print axioms X509Verify.reference_spec
#print axioms X509Verify.valid_constraint_spec
#print axioms X509Verify.ip_within_spec
#print axioms X509Verify.rsa_parameters_spec
#print axioms X509Verify.public_key_decode_spec
#print axioms X509Verify.signature_algorithm_decode_spec
#print axioms X509Verify.scheme_spec
#print axioms X509Verify.verify_signature_spec
#print axioms X509Verify.valid_subtree_spec
#print axioms X509Verify.covering_subtrees_spec
#print axioms X509Verify.evaluate_inclusion_proof_spec
#print axioms X509Verify.verify_consistency_proof_spec
#print axioms X509Verify.mtc_proof_decode_spec
#print axioms X509Verify.ca_id_of_name_spec
#print axioms X509Verify.mtc_ca_from_certificate_spec
#print axioms X509Verify.cosigned_subtree_spec
#print axioms X509Verify.entry_hash_spec
#print axioms X509Verify.verify_mtc_signature_spec
#print axioms X509Verify.from_mtc_ca_spec
#print axioms X509Verify.from_certificate_spec
#print axioms X509Verify.with_applied_constraints_spec
#print axioms X509Verify.name_constraints_decode_spec
#print axioms X509Verify.validate_path_spec
#print axioms X509Verify.check_end_entity_spec
#print axioms X509Verify.search_spec
#print axioms X509Verify.verify_server_spec
#print axioms x509_verify.wasm32.cert.Certificate.decode.host_eq
#print axioms x509_verify.wasm32.path.verify_server.host_eq
#print axioms x509_verify.wasm32.path.TrustAnchor.from_certificate.host_eq
#print axioms x509_verify.wasm32.names.reference_dns_name.host_eq
#print axioms x509_verify.wasm32.extensions.Decoded.decode.host_eq
#print axioms x509_verify.wasm32.signature.PublicKey.decode.host_eq
#print axioms x509_verify.wasm32.der.read_tlv.host_eq
#print axioms x509_verify.wasm32.certificate_decode_spec
#print axioms x509_verify.wasm32.verify_server_spec
#print axioms x509_verify.wasm32.from_certificate_spec
#print axioms x509_verify.wasm32.reference_spec
#print axioms x509_verify.wasm32.extensions_decode_spec
#print axioms x509_verify.wasm32.public_key_decode_spec
#print axioms x509_verify.wasm32.read_tlv_spec
#print axioms x509_verify.armv7.cert.Certificate.decode.host_eq
#print axioms x509_verify.armv7.path.verify_server.host_eq
#print axioms x509_verify.armv7.path.TrustAnchor.from_certificate.host_eq
#print axioms x509_verify.armv7.names.reference_dns_name.host_eq
#print axioms x509_verify.armv7.extensions.Decoded.decode.host_eq
#print axioms x509_verify.armv7.signature.PublicKey.decode.host_eq
#print axioms x509_verify.armv7.der.read_tlv.host_eq
#print axioms x509_verify.armv7.certificate_decode_spec
#print axioms x509_verify.armv7.verify_server_spec
#print axioms x509_verify.armv7.from_certificate_spec
#print axioms x509_verify.armv7.reference_spec
#print axioms x509_verify.armv7.extensions_decode_spec
#print axioms x509_verify.armv7.public_key_decode_spec
#print axioms x509_verify.armv7.read_tlv_spec
#print axioms x509_verify.i686.cert.Certificate.decode.host_eq
#print axioms x509_verify.i686.path.verify_server.host_eq
#print axioms x509_verify.i686.path.TrustAnchor.from_certificate.host_eq
#print axioms x509_verify.i686.names.reference_dns_name.host_eq
#print axioms x509_verify.i686.extensions.Decoded.decode.host_eq
#print axioms x509_verify.i686.signature.PublicKey.decode.host_eq
#print axioms x509_verify.i686.der.read_tlv.host_eq
#print axioms x509_verify.i686.certificate_decode_spec
#print axioms x509_verify.i686.verify_server_spec
#print axioms x509_verify.i686.from_certificate_spec
#print axioms x509_verify.i686.reference_spec
#print axioms x509_verify.i686.extensions_decode_spec
#print axioms x509_verify.i686.public_key_decode_spec
#print axioms x509_verify.i686.read_tlv_spec
#print axioms x509_verify.x86.cert.Certificate.decode.host_eq
#print axioms x509_verify.x86.path.verify_server.host_eq
#print axioms x509_verify.x86.path.TrustAnchor.from_certificate.host_eq
#print axioms x509_verify.x86.names.reference_dns_name.host_eq
#print axioms x509_verify.x86.extensions.Decoded.decode.host_eq
#print axioms x509_verify.x86.signature.PublicKey.decode.host_eq
#print axioms x509_verify.x86.der.read_tlv.host_eq
#print axioms x509_verify.x86.certificate_decode_spec
#print axioms x509_verify.x86.verify_server_spec
#print axioms x509_verify.x86.from_certificate_spec
#print axioms x509_verify.x86.reference_spec
#print axioms x509_verify.x86.extensions_decode_spec
#print axioms x509_verify.x86.public_key_decode_spec
#print axioms x509_verify.x86.read_tlv_spec
