/-
The axiom audit. `#audit_axioms` walks every declaration of every `Json` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import Json.Proofs.Digits
import Json.Proofs.Stack
import Json.Proofs.Value
import Json.Proofs.Whole
import Json.Proofs.Unique
import Json.Proofs.Slots
import Json.Proofs.Members
import Json.Proofs.Derived
import Json.Proofs.ValueAccept
import Json.Proofs.NumberComplete
import Json.Proofs.ValueExample
import Json.Proofs.Total
import Json.Proofs.Words
import Json.Proofs.Wasm32
import Json.Proofs.Encode

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Json).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Json declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms json.stack.default_spec
#print axioms json.stack.is_full_spec
#print axioms json.stack.push_spec
#print axioms json.stack.push_full
#print axioms json.stack.pop_spec
#print axioms json.stack.last_mut_spec
#print axioms json.stack.depth_spec
#print axioms json.stack.run_spec
#print axioms json.stack.fills_at_exactly_its_bound
#print axioms json.stack.refuses_the_push_past_its_bound
#print axioms json.scan.number_complete
#print axioms json.scan.number_sound
#print axioms json.scan.string_complete
#print axioms json.scan.string_sound
#print axioms json.scan.escape_complete
#print axioms json.scan.escape_sound
#print axioms json.scan.value_complete
#print axioms json.scan.value_sound
#print axioms json.scan.text_iff
#print axioms json.scan.digits_spec
#print axioms json.scan.decimal_spec
#print axioms json.read.text_string_ok
#print axioms json.read.skip_value_ok
#print axioms json.read.text_next_element_ok
#print axioms json.read.text_string_sound
#print axioms json.read.string_sound
#print axioms json.read.option_sound
#print axioms json.read.seq_read_sound
#print axioms json.read.read_tuple_sound
#print axioms json.read.vec_sound
#print axioms json.read.array_sound
#print axioms json.read.struct_sound
#print axioms json.read.tuple_into_sound
#print axioms json.read.text_number_sound
#print axioms json.read.u64_sound
#print axioms json.read.from_slice_sound
#print axioms json.rfc8259.Den.unique
#print axioms json.read.Document.unique
#print axioms json.read.from_slice_sound_unique
#print axioms json.rfc8259.Unescapes.unique
#print axioms json.read.slots_sound
#print axioms json.read.take_ok
#print axioms json.read.absent_default_refuses
#print axioms json.read.word_spells
#print axioms json.read.quoted_is_ok
#print axioms json.read.text_predicted_ok
#print axioms json.read.text_key_is_ok
#print axioms json.read.members_sound
#print axioms json.read.members_slots_sound
#print axioms json.read.index_spec
#print axioms json.read.TableSpec.of_scan
#print axioms json.read.unit_variant_text_sound
#print axioms json.read.decode_slots_sound
#print axioms json.read.tableSpec_of_ok
#print axioms json.read.names_of_ok
#print axioms json.read.slotOut_named
#print axioms json.key_order_eq
#print axioms json.sorted_insert
#print axioms json.sorted_nodup
#print axioms json.search_spec
#print axioms json.from_sorted_sound
#print axioms json.insert_at_val
#print axioms json.map_insert_sound
#print axioms json.read.start_sound
#print axioms json.read.next_member_sound
#print axioms json.read.pools_insert_small
#print axioms json.read.pools_insert_large
#print axioms json.read.slot_small
#print axioms json.read.attach_to_sound
#print axioms json.read.close_array_sound
#print axioms json.read.close_object_small
#print axioms json.read.close_object_large
#print axioms json.read.body_step
#print axioms json.read.loop_sound
#print axioms json.read.decode_floats_sound
#print axioms json.read.value_decode_sound
#print axioms json.read.value_decode_pools
#print axioms json.read.value_from_slice_sound
#print axioms json.Denotes.decodable
#print axioms json.value_from_slice_accepts
#print axioms json.read.text_number_complete
#print axioms json.read.text_string_complete
#print axioms json.read.start_scalar_complete
#print axioms json.read.start_open_complete
#print axioms json.read.attach_complete
#print axioms json.read.pass
#print axioms json.read.steps
#print axioms json.read.decode_floats_complete
#print axioms json.read.value_decode_complete
#print axioms json.read.value_from_slice_complete
#print axioms json.value_from_slice_iff
#print axioms json.value_from_slice_denotes
#print axioms json.example_from_slice
#print axioms json.read.loop_total
#print axioms json.read.start_total
#print axioms json.read.text_string_total
#print axioms json.read.number_value_total
#print axioms json.read.find_total
#print axioms json.read.contains_total
#print axioms json.read.slot_total
#print axioms json.read.attach_step_total
#print axioms json.read.close_arr_total
#print axioms json.read.close_obj_total
#print axioms json.read.next_key_total
#print axioms json.read.next_member_total
#print axioms json.read.startE_total
#print axioms json.read.tailE_total
#print axioms json.read.closeE_total
#print axioms json.read.body_total
#print axioms json.read.build_total
#print axioms json.read.unwind_total
#print axioms json.read.decode_floats_total
#print axioms json.read.finish_total
#print axioms json.read.value_from_slice_total
#print axioms json.value_from_slice_refuses
#print axioms json.value_from_slice_answers
#print axioms json.scan.first_escape_eq
#print axioms json.read.eight_digits_eq
#print axioms json.read.word_hit_sound
#print axioms json.wasm32.ser.Writer.escape_eq
#print axioms json.wasm32.ser.Writer.escape_eq_of_escape
#print axioms json.enc.Esc.unescapes
#print axioms json.enc.escape_spec
#print axioms json.enc.escaped_loop_spec
#print axioms json.enc.str_spec
#print axioms json.enc.write_u64_spec
#print axioms json.enc.number_spec
#print axioms json.enc.arr_loop
#print axioms json.enc.small_loop
#print axioms json.enc.large_loop
#print axioms json.enc.good_writes
#print axioms json.enc.encode_round_trip
