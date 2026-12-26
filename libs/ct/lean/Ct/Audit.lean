/-
The axiom audit. `#audit_axioms` walks every declaration of every `Ct` module, the generated
`Types` and `Funs` included, collects the axioms each depends on transitively, and fails the
compile when any is not one of Lean's three standard axioms. The `#print axioms` lines below are
the headline theorems; `check.sh` compares their output with `axioms.expected`, so a new axiom is
a visible change.
-/
import Ct.Proofs.Collections

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`Ct).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Ct declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms ct_choice.from_bit_spec
#print axioms ct_choice.from_bit_refuses
#print axioms ct_choice.from_bool_spec
#print axioms ct_choice.from_mask_spec
#print axioms ct_choice.from_mask_refuses
#print axioms ct_choice.from_nonzero_spec
#print axioms ct_choice.from_zero_spec
#print axioms ct_choice.from_eq_spec
#print axioms ct_choice.from_lt_spec
#print axioms ct_choice.and_spec
#print axioms ct_choice.or_spec
#print axioms ct_choice.xor_spec
#print axioms ct_choice.complement_spec
#print axioms ct_choice.select_spec
#print axioms ct_choice.to_bool_spec
#print axioms ct_choice.bool_from_spec
#print axioms ct_choice.not_spec
#print axioms ct_choice.bitand_spec
#print axioms ct_choice.bitand_assign_spec
#print axioms ct_choice.bitor_spec
#print axioms ct_choice.bitor_assign_spec
#print axioms ct_choice.bitxor_spec
#print axioms ct_choice.bitxor_assign_spec
#print axioms ct_choice.u8_ct_difference_spec
#print axioms ct_choice.u16_ct_difference_spec
#print axioms ct_choice.u32_ct_difference_spec
#print axioms ct_choice.u64_ct_difference_spec
#print axioms ct_choice.u128_ct_difference_spec
#print axioms ct_choice.usize_ct_difference_spec
#print axioms ct_choice.i8_ct_difference_spec
#print axioms ct_choice.i16_ct_difference_spec
#print axioms ct_choice.i32_ct_difference_spec
#print axioms ct_choice.i64_ct_difference_spec
#print axioms ct_choice.choice_ct_difference_spec
#print axioms ct_choice.u8_ct_select_spec
#print axioms ct_choice.u16_ct_select_spec
#print axioms ct_choice.u32_ct_select_spec
#print axioms ct_choice.u64_ct_select_spec
#print axioms ct_choice.u128_ct_select_spec
#print axioms ct_choice.usize_ct_select_spec
#print axioms ct_choice.i8_ct_select_spec
#print axioms ct_choice.i16_ct_select_spec
#print axioms ct_choice.i32_ct_select_spec
#print axioms ct_choice.i64_ct_select_spec
#print axioms ct_choice.choice_ct_select_spec
#print axioms ct_choice.u8_ct_lt_spec
#print axioms ct_choice.u16_ct_lt_spec
#print axioms ct_choice.u32_ct_lt_spec
#print axioms ct_choice.u64_ct_lt_spec
#print axioms ct_choice.usize_ct_lt_spec
#print axioms ct_choice.ct_eq_default_spec
#print axioms ct_choice.ct_ne_default_spec
#print axioms ct_choice.ct_assign_default_spec
#print axioms ct_choice.ct_swap_default_spec
#print axioms ct_choice.ct_gt_default_spec
#print axioms ct_choice.ct_le_default_spec
#print axioms ct_choice.ct_ge_default_spec
#print axioms ct_choice.slice_ct_difference_spec
#print axioms ct_choice.array_ct_difference_spec
#print axioms ct_choice.array_ct_select_spec
