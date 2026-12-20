/-
The axiom audit. `#audit_axioms` walks every declaration of every `CtBase64` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import CtBase64.Proofs.Entry

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`CtBase64).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no CtBase64 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms ct_base64.at_least_spec
#print axioms ct_base64.symbol_of_spec
#print axioms ct_base64.in_range_spec
#print axioms ct_base64.value_of_spec
#print axioms ct_base64.encode_chunk_spec
#print axioms ct_base64.encode_whole_spec
#print axioms ct_base64.encode_last_spec
#print axioms ct_base64.low_byte_spec
#print axioms ct_base64.decode_chunk_spec
#print axioms ct_base64.decode_whole_spec
#print axioms ct_base64.decode_last_spec
#print axioms ct_base64.text_len_spec
#print axioms ct_base64.encode_to_slice_spec
#print axioms ct_base64.encode_spec
#print axioms ct_base64.unpadded_spec
#print axioms ct_base64.decode_spec
#print axioms ct_base64.decode_padding_optional_spec
#print axioms ct_base64.table_entry
#print axioms ct_base64.decode_blocks_spec
#print axioms ct_base64.decode_rest_spec
#print axioms ct_base64.vartime_decode_in_place_spec
#print axioms ct_base64.canon_encodes
#print axioms ct_base64.encodes_canon
#print axioms ct_base64.Encoding.encode_string.default_spec
#print axioms ct_base64.Encoding.encoded_len.default_spec
#print axioms ct_base64.Encoding.encode_into.default_spec
#print axioms ct_base64.Encoding.decode_vec.default_spec
