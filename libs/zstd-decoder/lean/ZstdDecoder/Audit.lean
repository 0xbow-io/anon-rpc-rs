/-
The axiom audit. `#audit_axioms` walks every declaration of every `ZstdDecoder` module, the
generated `Types` and `Funs` and private lemmas included, collects the axioms each depends on
transitively, and fails the compile when any is not one of Lean's three standard axioms. The
`#print axioms` lines below are the headline theorems; `check.sh` compares their output with
`axioms.expected`, so a new axiom is a visible change.
-/

import ZstdDecoder.Proofs.Header
import ZstdDecoder.Proofs.Spread
import ZstdDecoder.Proofs.Read
import ZstdDecoder.Proofs.Bits
import ZstdDecoder.Proofs.Stream
import ZstdDecoder.Proofs.Four
import ZstdDecoder.Proofs.FourStreams
import ZstdDecoder.Proofs.DecodePaired
import ZstdDecoder.Proofs.FseWeights
import ZstdDecoder.Proofs.FseTables
import ZstdDecoder.Proofs.SeqTables
import ZstdDecoder.Proofs.SeqStep
import ZstdDecoder.Proofs.SeqRun
import ZstdDecoder.Proofs.Execute
import ZstdDecoder.Proofs.Section
import ZstdDecoder.Proofs.Literals
import ZstdDecoder.Proofs.Blocks
import ZstdDecoder.Proofs.Frame

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`ZstdDecoder).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no ZstdDecoder declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms zstd_decoder.read_spec
#print axioms zstd_decoder.read_total
#print axioms zstd_decoder.spec.table_count
#print axioms zstd_decoder.spec.table_low
#print axioms zstd_decoder.spec.table_visit
#print axioms zstd_decoder.lay_out_spec
#print axioms zstd_decoder.scatter_spec
#print axioms zstd_decoder.spread_spec
#print axioms zstd_decoder.spread_rfc
#print axioms zstd_decoder.spec.example_weights
#print axioms zstd_decoder.spec.example_decode
#print axioms zstd_decoder.by_weight_spec
#print axioms zstd_decoder.weight_list
#print axioms zstd_decoder.spread_codes_spec
#print axioms zstd_decoder.of_spec
#print axioms zstd_decoder.spec.example_direct
#print axioms zstd_decoder.treeTable_decode
#print axioms zstd_decoder.of_rfc
#print axioms zstd_decoder.read_nil
#print axioms zstd_decoder.read_direct
#print axioms zstd_decoder.read_example
#print axioms zstd_decoder.spec.example_stream
#print axioms zstd_decoder.bits_new_spec
#print axioms zstd_decoder.bits_new_example
#print axioms zstd_decoder.bits_take_spec
#print axioms zstd_decoder.stream_spec
#print axioms zstd_decoder.spec.example_stream_decode
#print axioms zstd_decoder.decode_prefix
#print axioms zstd_decoder.frame_eq
#print axioms zstd_decoder.symbol_spec
#print axioms zstd_decoder.finish_spec
#print axioms zstd_decoder.reader_new_spec
#print axioms zstd_decoder.reader_load_spec
#print axioms zstd_decoder.reader_advance_spec
#print axioms zstd_decoder.reader_at_spec
#print axioms zstd_decoder.decode_by_spec
#print axioms zstd_decoder.huffman_decode_frame
#print axioms zstd_decoder.table_of_agrees
#print axioms zstd_decoder.stream_decode_spec
#print axioms zstd_decoder.stream_example
#print axioms zstd_decoder.spec.example_four
#print axioms zstd_decoder.load_window_spec
#print axioms zstd_decoder.move_spec
#print axioms zstd_decoder.batch_spec
#print axioms zstd_decoder.next_spec
#print axioms zstd_decoder.advance_spec
#print axioms zstd_decoder.quad_loop_spec
#print axioms zstd_decoder.fill_loop_spec
#print axioms zstd_decoder.fill_spec
#print axioms zstd_decoder.quads_spec
#print axioms zstd_decoder.quarter_spec
#print axioms zstd_decoder.quarters_spec
#print axioms zstd_decoder.finish_quarter_spec
#print axioms zstd_decoder.fv_stream
#print axioms zstd_decoder.decode_four_by_spec
#print axioms zstd_decoder.decode_four_frame
#print axioms zstd_decoder.decode_four_spec
#print axioms zstd_decoder.build_pairs_spec
#print axioms zstd_decoder.pair_spec
#print axioms zstd_decoder.pair_lookup
#print axioms zstd_decoder.decode_pos_spec
#print axioms zstd_decoder.rounds_spec
#print axioms zstd_decoder.moved_spec
#print axioms zstd_decoder.pair_windows_spec
#print axioms zstd_decoder.table_sym
#print axioms zstd_decoder.decode_paired_spec
#print axioms zstd_decoder.decode_paired_one
#print axioms zstd_decoder.decode_paired_four
#print axioms zstd_decoder.paired_example
#print axioms zstd_decoder.four_example
#print axioms zstd_decoder.spec.example_counts
#print axioms zstd_decoder.spec.example_fse_weights
#print axioms zstd_decoder.peek_bits_spec
#print axioms zstd_decoder.read_counts_spec
#print axioms zstd_decoder.states_spec
#print axioms zstd_decoder.fse_weights_spec
#print axioms zstd_decoder.read_fse
#print axioms zstd_decoder.read_fse_example
#print axioms zstd_decoder.build_loop_spec
#print axioms zstd_decoder.build_spec
#print axioms zstd_decoder.repeated_spec
#print axioms zstd_decoder.codes_read_spec
#print axioms zstd_decoder.default_spec
#print axioms zstd_decoder.table_spec
#print axioms zstd_decoder.example_fse_codes
#print axioms zstd_decoder.table_example
#print axioms zstd_decoder.offsets_spec
#print axioms zstd_decoder.literal_lengths_spec
#print axioms zstd_decoder.match_lengths_spec
#print axioms zstd_decoder.spec.example_repeat
#print axioms zstd_decoder.unpack_spec
#print axioms zstd_decoder.entry_spec
#print axioms zstd_decoder.field_val
#print axioms zstd_decoder.stream_peek_spec
#print axioms zstd_decoder.stream_skip_spec
#print axioms zstd_decoder.distance_spec
#print axioms zstd_decoder.decode_sequence_spec
#print axioms zstd_decoder.spec.example_run
#print axioms zstd_decoder.exec_holds
#print axioms zstd_decoder.wild_sequence_spec
#print axioms zstd_decoder.cursor_advance_spec
#print axioms zstd_decoder.run_loop_spec
#print axioms zstd_decoder.run_spec
#print axioms zstd_decoder.run_verdict
#print axioms zstd_decoder.spec.example_block
#print axioms zstd_decoder.wild_new_spec
#print axioms zstd_decoder.wild_room_spec
#print axioms zstd_decoder.wild_rest_spec
#print axioms zstd_decoder.run_loop_any
#print axioms zstd_decoder.run_verdict_g
#print axioms zstd_decoder.fill_check_spec
#print axioms zstd_decoder.execute_spec
#print axioms zstd_decoder.spec.example_count
#print axioms zstd_decoder.spec.example_section
#print axioms zstd_decoder.sequence_count_spec
#print axioms zstd_decoder.part_spec
#print axioms zstd_decoder.execBlock_drop
#print axioms zstd_decoder.execBlock_shift
#print axioms zstd_decoder.table_held_spec
#print axioms zstd_decoder.zero_spec
#print axioms zstd_decoder.seq_finish
#print axioms zstd_decoder.sequences_spec
#print axioms zstd_decoder.spec.example_raw
#print axioms zstd_decoder.spec.example_rle
#print axioms zstd_decoder.blocks_room_spec
#print axioms zstd_decoder.blocks_place_spec
#print axioms zstd_decoder.to_spec
#print axioms zstd_decoder.plain_literals_spec
#print axioms zstd_decoder.read_tree_spec
#print axioms zstd_decoder.huffmanStreams_length
#print axioms zstd_decoder.stream_at_spec
#print axioms zstd_decoder.decode_stream_at
#print axioms zstd_decoder.huffman_literals_spec
#print axioms zstd_decoder.literals_spec
#print axioms zstd_decoder.block_spec
#print axioms zstd_decoder.blocks_next_spec
#print axioms zstd_decoder.blocks_run_loop_spec
#print axioms zstd_decoder.blocks_run_spec
#print axioms zstd_decoder.blocks_finish_spec
#print axioms zstd_decoder.blocks_new_spec
#print axioms zstd_decoder.header_room_spec
#print axioms zstd_decoder.decoder_new_spec
#print axioms zstd_decoder.decode_frame_spec
#print axioms zstd_decoder.decoder_decode_spec
#print axioms zstd_decoder.decoder_decode_up_to_spec
#print axioms zstd_decoder.decode_spec
#print axioms zstd_decoder.decode_up_to_spec
