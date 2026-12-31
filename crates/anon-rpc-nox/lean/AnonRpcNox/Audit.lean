/-
The axiom audit. `#audit_axioms` walks every declaration of every `AnonRpcNox` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and fails
the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below
are the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom
is a visible change.
-/
import AnonRpcNox.Funs
import AnonRpcNox.Proofs.Receive
import AnonRpcNox.Proofs.Route

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`AnonRpcNox).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no AnonRpcNox declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms AnonRpcNox.Receive.received_prefix
#print axioms AnonRpcNox.Receive.delivered_monotone
#print axioms AnonRpcNox.Bincode.length_spec
#print axioms AnonRpcNox.Bincode.bytes_spec
#print axioms AnonRpcNox.Bincode.read_u8
#print axioms AnonRpcNox.Bincode.read_bool
#print axioms AnonRpcNox.Bincode.read_u16
#print axioms AnonRpcNox.Bincode.read_u32
#print axioms AnonRpcNox.Bincode.read_u64
#print axioms AnonRpcNox.Bincode.read_bytes
#print axioms AnonRpcNox.Bincode.read_string
#print axioms AnonRpcNox.Bincode.read_option
#print axioms AnonRpcNox.Bincode.read_variant
#print axioms AnonRpcNox.Payload.request_roundtrip
#print axioms AnonRpcNox.Payload.reply_roundtrip
#print axioms AnonRpcNox.Payload.forward_roundtrip
#print axioms AnonRpcNox.Payload.service_roundtrip
#print axioms AnonRpcNox.Payload.decode_request_total
#print axioms AnonRpcNox.Payload.decode_reply_total
#print axioms AnonRpcNox.Payload.decode_service_total
#print axioms AnonRpcNox.Payload.decode_relayer_total
#print axioms AnonRpcNox.Payload.surbs_len_spec
#print axioms AnonRpcNox.Claim.read_batch_spec
#print axioms AnonRpcNox.Claim.next_item_spec
#print axioms AnonRpcNox.Claim.batch_items_bounded
#print axioms AnonRpcNox.Claim.batch_roundtrip
#print axioms AnonRpcNox.Claim.parse_reply_id_spec
#print axioms AnonRpcNox.Sphinx.unpad_padded
#print axioms AnonRpcNox.Sphinx.unpad_inverse
#print axioms AnonRpcNox.Sphinx.filler_spec
#print axioms AnonRpcNox.Sphinx.relay_routing_total
#print axioms AnonRpcNox.Sphinx.final_routing_total
#print axioms AnonRpcNox.Sphinx.xor_into_total
#print axioms AnonRpcNox.Sphinx.copy_into_total
#print axioms AnonRpcNox.Abi.word_spec
#print axioms AnonRpcNox.Abi.word_u64_spec
#print axioms AnonRpcNox.Abi.dynamic_string_spec
#print axioms AnonRpcNox.Abi.decode_profile_spec
#print axioms AnonRpcNox.Abi.decode_u64_spec
#print axioms AnonRpcNox.Abi.decode_bytes32_spec
#print axioms AnonRpcNox.Abi.decode_u8_spec
#print axioms AnonRpcNox.Route.usable_spec
#print axioms AnonRpcNox.Route.contains_eq
#print axioms AnonRpcNox.Route.pick_spec
#print axioms AnonRpcNox.Route.pick_or_any_spec
#print axioms AnonRpcNox.Route.choose_exit_spec
#print axioms AnonRpcNox.Route.choose_gateway_spec
