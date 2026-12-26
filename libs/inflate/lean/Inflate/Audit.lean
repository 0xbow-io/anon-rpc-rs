/-
The axiom audit. `#audit_axioms` walks every declaration of every `Inflate` module, the generated
`Types` and `Funs` and private lemmas included, collects the axioms each depends on transitively,
and fails the compile when any is not one of Lean's three standard axioms. The `#print axioms`
lines below are the headline theorems; `check.sh` compares their output with `axioms.expected`, so
a new axiom is a visible change.
-/

import Inflate.Funs
import Inflate.Spec
import Inflate.Proofs.Adler32
import Inflate.Proofs.Crc32
import Inflate.Proofs.Crc32Kernel
import Inflate.Proofs.Adler32Kernel
import Inflate.Proofs.Huffman
import Inflate.Proofs.Blocks
import Inflate.Proofs.Fast
import Inflate.Proofs.Stream
import Inflate.Proofs.Adler32Wasm
import Inflate.Proofs.Targets
import Inflate.Proofs.Adler32Any
import Inflate.Proofs.TargetsPortable

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Inflate).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Inflate declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms inflate_decoder.decompress
#print axioms inflate_decoder.portable_rfc1950
#print axioms inflate_decoder.adler32_rfc1950_of
#print axioms inflate_decoder.adler32_kernel
#print axioms inflate_decoder.adler32_rfc1950
#print axioms inflate_decoder.adler32_kernel_spec
#print axioms inflate_decoder.run_spec
#print axioms inflate_decoder.run_identity
#print axioms inflate_decoder.portable_rfc1952
#print axioms inflate_decoder.portable_rfc1952_from
#print axioms inflate_decoder.crc32_rfc1952_of
#print axioms inflate_decoder.crc32_kernel
#print axioms inflate_decoder.crc32_rfc1952
#print axioms inflate_decoder.tables_ok
#print axioms inflate_decoder.skip_tables_ok
#print axioms inflate_decoder.skip_wide_tables_ok
#print axioms inflate_decoder.build_spec
#print axioms inflate_decoder.build_accepts
#print axioms inflate_decoder.find_canonical
#print axioms inflate_decoder.complete_spec
#print axioms inflate_decoder.fixed_literal_code_ok
#print axioms inflate_decoder.fixed_distance_code_ok
#print axioms inflate_decoder.pairs_build_spec
#print axioms inflate_decoder.pairOf_mod
#print axioms inflate_decoder.entry_used_entryOf
#print axioms inflate_decoder.entry_is_literal_literals
#print axioms inflate_decoder.entry_is_literal_distances
#print axioms inflate_decoder.entry_byte_literals
#print axioms inflate_decoder.entry_is_special_literals
#print axioms inflate_decoder.entry_is_special_distances
#print axioms inflate_decoder.entry_ends_block_literals
#print axioms inflate_decoder.entry_ends_block_distances
#print axioms inflate_decoder.entry_extra_literals
#print axioms inflate_decoder.entry_base_literals
#print axioms inflate_decoder.entry_extra_distances
#print axioms inflate_decoder.entry_base_distances
#print axioms inflate_decoder.entry_used_walk
#print axioms inflate_decoder.entry_is_literal_walk
#print axioms inflate_decoder.wrapping_shr_entryOf
#print axioms inflate_decoder.wrapping_shr_walk
#print axioms inflate_decoder.pairOf_cases
#print axioms inflate_decoder.pairMiss_facts
#print axioms inflate_decoder.pairSingle_facts
#print axioms inflate_decoder.pairTwo_facts
#print axioms inflate_decoder.step_sim
#print axioms inflate_decoder.block_sim
#print axioms inflate_decoder.stored_sim
#print axioms inflate_decoder.copy_sim
#print axioms inflate_decoder.table_hdr_sim
#print axioms inflate_decoder.clc_sim
#print axioms inflate_decoder.cl_sim
#print axioms inflate_decoder.symbol_sim
#print axioms inflate_decoder.literal_sim
#print axioms inflate_decoder.lengthExtra_sim
#print axioms inflate_decoder.distance_sim
#print axioms inflate_decoder.distanceExtra_sim
#print axioms inflate_decoder.match_sim
#print axioms inflate_decoder.decode_run
#print axioms inflate_decoder.decode_loop_spec
#print axioms inflate_decoder.copy_back_spec
#print axioms inflate_decoder.stretch_spec
#print axioms inflate_decoder.tail_mode_spec
#print axioms inflate_decoder.fast_loop_spec
#print axioms inflate_decoder.fast_sim
#print axioms inflate_decoder.step_spec
#print axioms inflate_decoder.header_bits_spec
#print axioms inflate_decoder.tf_spec
#print axioms inflate_decoder.hdr_step
#print axioms inflate_decoder.trailer_sim
#print axioms inflate_decoder.stream_run_spec
#print axioms inflate_decoder.inflate_live
#print axioms inflate_decoder.new_live
#print axioms inflate_decoder.inflate_agrees
#print axioms inflate_decoder.inflate_fed
#print axioms inflate_decoder.inflate_fed_ok
#print axioms inflate_decoder.inflate_panic
#print axioms inflate_decoder.inflate_fed_panic
#print axioms inflate_decoder.decompress_spec
#print axioms inflate_decoder.produced_bytes_fed
#print axioms inflate_decoder.wasm32.wrun_spec
#print axioms inflate_decoder.wasm32.run_sums_eq
#print axioms inflate_decoder.wasm32.arch.adler32.host_eq
#print axioms inflate_decoder.wasm32.crc32.crc32.host_eq
#print axioms inflate_decoder.wasm32.adler32_rfc1950
#print axioms inflate_decoder.wasm32.crc32_rfc1952
#print axioms inflate_decoder.wasm32.new_live
#print axioms inflate_decoder.wasm32.inflate_live
#print axioms inflate_decoder.wasm32.inflate_agrees
#print axioms inflate_decoder.wasm32.inflate_fed
#print axioms inflate_decoder.wasm32.inflate_fed_ok
#print axioms inflate_decoder.wasm32.inflate_panic
#print axioms inflate_decoder.wasm32.inflate_fed_panic
#print axioms inflate_decoder.wasm32.decompress_spec
#print axioms inflate_decoder.wasm32.produced_bytes_fed
#print axioms inflate_decoder.adler32_eq_portable
#print axioms inflate_decoder.x86.adler32.adler32.host_eq
#print axioms inflate_decoder.x86.crc32.crc32.host_eq
#print axioms inflate_decoder.x86.adler32_rfc1950
#print axioms inflate_decoder.x86.crc32_rfc1952
#print axioms inflate_decoder.x86.new_live
#print axioms inflate_decoder.x86.inflate_live
#print axioms inflate_decoder.x86.inflate_agrees
#print axioms inflate_decoder.x86.inflate_fed
#print axioms inflate_decoder.x86.inflate_fed_ok
#print axioms inflate_decoder.x86.inflate_panic
#print axioms inflate_decoder.x86.inflate_fed_panic
#print axioms inflate_decoder.x86.decompress_spec
#print axioms inflate_decoder.x86.produced_bytes_fed
#print axioms inflate_decoder.i686.adler32.adler32.host_eq
#print axioms inflate_decoder.i686.crc32.crc32.host_eq
#print axioms inflate_decoder.i686.adler32_rfc1950
#print axioms inflate_decoder.i686.crc32_rfc1952
#print axioms inflate_decoder.i686.new_live
#print axioms inflate_decoder.i686.inflate_live
#print axioms inflate_decoder.i686.inflate_agrees
#print axioms inflate_decoder.i686.inflate_fed
#print axioms inflate_decoder.i686.inflate_fed_ok
#print axioms inflate_decoder.i686.inflate_panic
#print axioms inflate_decoder.i686.inflate_fed_panic
#print axioms inflate_decoder.i686.decompress_spec
#print axioms inflate_decoder.i686.produced_bytes_fed
#print axioms inflate_decoder.armv7.adler32.adler32.host_eq
#print axioms inflate_decoder.armv7.crc32.crc32.host_eq
#print axioms inflate_decoder.armv7.adler32_rfc1950
#print axioms inflate_decoder.armv7.crc32_rfc1952
#print axioms inflate_decoder.armv7.new_live
#print axioms inflate_decoder.armv7.inflate_live
#print axioms inflate_decoder.armv7.inflate_agrees
#print axioms inflate_decoder.armv7.inflate_fed
#print axioms inflate_decoder.armv7.inflate_fed_ok
#print axioms inflate_decoder.armv7.inflate_panic
#print axioms inflate_decoder.armv7.inflate_fed_panic
#print axioms inflate_decoder.armv7.decompress_spec
#print axioms inflate_decoder.armv7.produced_bytes_fed
