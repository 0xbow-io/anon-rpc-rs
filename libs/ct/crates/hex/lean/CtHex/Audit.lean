/-
The axiom audit. `#audit_axioms` walks every declaration of every `CtHex` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import CtHex.Proofs.Entry

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`CtHex).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no CtHex declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms ct_hex.digit_value_spec
#print axioms ct_hex.ct_digit_value_spec
#print axioms ct_hex.digit_of_spec
#print axioms ct_hex.outside_spec
#print axioms ct_hex.accepted_value_spec
#print axioms ct_hex.ct_digit_of_spec
#print axioms ct_hex.decode_pairs_spec
#print axioms ct_hex.ct_decode_pairs_spec
#print axioms ct_hex.encode_pairs_spec
#print axioms ct_hex.ct_encode_pairs_spec
#print axioms ct_hex.scan_spec
#print axioms ct_hex.mask_bytes_spec
#print axioms ct_hex.check_pairs_spec
#print axioms ct_hex.check_digits_spec
#print axioms ct_hex.refusal
#print axioms ct_hex.pub_refusal
#print axioms ct_hex.decode_pairs_correct
#print axioms ct_hex.ct_decode_pairs_correct
#print axioms ct_hex.scan_correct
#print axioms ct_hex.encodes_digits
#print axioms ct_hex.roundtrip
#print axioms ct_hex.first_outside_spec
#print axioms ct_hex.nibble_in_spec
#print axioms ct_hex.nibble_spec
#print axioms ct_hex.digit_spec
#print axioms ct_hex.is_hex_spec
#print axioms ct_hex.decode_to_slice_spec
#print axioms ct_hex.decode_padded_to_slice_spec
#print axioms ct_hex.decode_array_spec
#print axioms ct_hex.decode_spec
#print axioms ct_hex.encode_to_str_spec
#print axioms ct_hex.encode_spec
#print axioms ct_hex.ct_decode_to_slice_spec
#print axioms ct_hex.ct_encode_to_slice_spec
#print axioms ct_hex.ct_encode_to_str_spec
