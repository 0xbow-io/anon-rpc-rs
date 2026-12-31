/-
The axiom audit. `#audit_axioms` walks every declaration of every `AnonRpcNym` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below
are the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom
is a visible change.
-/
import AnonRpcNym.Proofs.LtHash
import AnonRpcNym.Proofs.Ics23
import AnonRpcNym.Proofs.Fragment
import AnonRpcNym.Proofs.Lateness
import AnonRpcNym.Proofs.Address
import AnonRpcNym.Proofs.Sphinx
import AnonRpcNym.Proofs.SphinxHeader
import AnonRpcNym.Proofs.FragmentSplit
import AnonRpcNym.Proofs.FragmentJoin

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`AnonRpcNym).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no AnonRpcNym declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms AnonRpcNym.LtHash.add_expanded_spec
#print axioms AnonRpcNym.LtHash.add_expanded_comm
#print axioms AnonRpcNym.LtHash.to_bytes_from_bytes
#print axioms AnonRpcNym.LtHash.from_bytes_to_bytes
#print axioms AnonRpcNym.Ics23.existence_root_spec
#print axioms AnonRpcNym.Ics23.verify_existence_sound
#print axioms AnonRpcNym.Fragment.from_bytes_bytes
#print axioms AnonRpcNym.Fragment.bytes_from_bytes
#print axioms AnonRpcNym.Fragment.pieces_spec
#print axioms AnonRpcNym.Fragment.padding_left_spec
#print axioms AnonRpcNym.FragmentSplit.split_spec
#print axioms AnonRpcNym.FragmentSplit.padding_left_framed
#print axioms AnonRpcNym.FragmentJoin.parse_spec
#print axioms AnonRpcNym.FragmentJoin.insert_spec
#print axioms AnonRpcNym.FragmentJoin.join_any_order
#print axioms AnonRpcNym.Sphinx.unpad_spec
#print axioms AnonRpcNym.Sphinx.frame_payload_spec
#print axioms AnonRpcNym.Sphinx.unpad_frame_payload
#print axioms AnonRpcNym.SphinxHeader.header_total
#print axioms AnonRpcNym.Lateness.stamp_spec
#print axioms AnonRpcNym.Lateness.since_spec
#print axioms AnonRpcNym.Lateness.since_none
#print axioms AnonRpcNym.Lateness.since_stamp
#print axioms AnonRpcNym.Lateness.since_stamp_rounding
#print axioms AnonRpcNym.Address.from_bytes_concat
#print axioms AnonRpcNym.Address.matches_spec
#print axioms AnonRpcNym.Address.node_address_spec
#print axioms AnonRpcNym.Address.trimmed_node_address
