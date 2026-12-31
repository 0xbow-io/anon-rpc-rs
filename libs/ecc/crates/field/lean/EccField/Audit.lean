/-
The axiom audit. `#audit_axioms` walks every declaration of every `EccField` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and
fails the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines
below are the headline theorems; `check.sh` compares their output with `axioms.expected`, so any
new axiom shows as a change there.
-/
import EccField.Proofs.Bytes
import EccField.Proofs.Choice
import EccField.Proofs.Octets
import EccField.Proofs.Public
import EccField.Proofs.WideVartime
import EccField.Proofs.Wasm32
import EccField.Proofs.Armv7
import EccField.Proofs.I686
import EccField.Proofs.X86
import EccField.Pratt

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`EccField).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no EccField declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms ecc_field.mont4_mul_spec
#print axioms ecc_field.mont4_square_spec
#print axioms ecc_field.mont4_sub_spec
#print axioms ecc_field.mont6_mul_spec
#print axioms ecc_field.mont6_square_spec
#print axioms ecc_field.mont6_sub_spec
#print axioms ecc_field.mul_spec
#print axioms ecc_field.square_spec
#print axioms ecc_field.add_mod_spec
#print axioms ecc_field.sub_mod_spec
#print axioms ecc_field.pow_spec
#print axioms ecc_field.new_spec
#print axioms ecc_field.fp_pow_val
#print axioms ecc_field.fp_inv_val
#print axioms ecc_field.zero_repr
#print axioms ecc_field.one_repr
#print axioms ecc_field.fe_add_spec
#print axioms ecc_field.fe_double_spec
#print axioms ecc_field.fe_sub_spec
#print axioms ecc_field.fe_neg_spec
#print axioms ecc_field.fe_mul_spec
#print axioms ecc_field.fe_square_spec
#print axioms ecc_field.fe_pow_vartime_spec
#print axioms ecc_field.safegcd_inverts
#print axioms ecc_field.safegcd_inverts_six
#print axioms ecc_field.safegcd_bound
#print axioms ecc_field.safegcd_bound_six
#print axioms ecc_field.safegcd_invert_correct
#print axioms ecc_field.safegcd_invert_six_correct
#print axioms ecc_field.modulus4_invert_spec
#print axioms ecc_field.fe_invert_spec
#print axioms ecc_field.fe_select_spec
#print axioms ecc_field.fe_is_zero_spec
#print axioms ecc_field.fe_ct_eq_spec
#print axioms ecc_field.fe_eq_vartime_spec
#print axioms ecc_field.fe_is_odd_spec
#print axioms ecc_field.fe_from_canonical_spec
#print axioms ecc_field.fe_from_canonical_const_spec
#print axioms ecc_field.fe_from_limbs_reduced_spec
#print axioms ecc_field.fe_from_montgomery_form_spec
#print axioms ecc_field.fe_to_canonical_spec
#print axioms ecc_field.fe_from_be_bytes_spec
#print axioms ecc_field.fe_from_be_bytes_ofOctets
#print axioms ecc_field.fe_write_be_bytes_spec
#print axioms ecc_field.limbs_from_le_bytes_spec
#print axioms ecc_field.limbs_to_le_bytes_spec
#print axioms ecc_field.public_mul_spec
#print axioms ecc_field.new_public_spec
#print axioms ecc_field.pow_public_spec
#print axioms ecc_field.wide_mont_mul_spec
#print axioms ecc_field.wide_mont_square_spec
#print axioms ecc_field.wide_pow_vartime_spec
#print axioms ecc_field.wasm32.mac_spec
#print axioms ecc_field.wasm32.product_spec
#print axioms ecc_field.wasm32.mul_spec
#print axioms ecc_field.wasm32.square_spec
#print axioms ecc_field.wasm32.sub_mod_spec
#print axioms ecc_field.wasm32.CarryOver.new_spec
#print axioms ecc_field.wasm32.CarryOver.fe_add_spec
#print axioms ecc_field.wasm32.CarryOver.fe_double_spec
#print axioms ecc_field.wasm32.CarryOver.fe_sub_spec
#print axioms ecc_field.wasm32.CarryOver.fe_neg_spec
#print axioms ecc_field.wasm32.CarryOver.fe_mul_spec
#print axioms ecc_field.wasm32.CarryOver.fe_square_spec
#print axioms ecc_field.wasm32.CarryOver.fe_pow_vartime_spec
#print axioms ecc_field.wasm32.CarryOver.modulus4_invert_spec
#print axioms ecc_field.wasm32.CarryOver.fe_invert_spec
#print axioms ecc_field.wasm32.CarryOver.fe_select_spec
#print axioms ecc_field.wasm32.CarryOver.fe_is_zero_spec
#print axioms ecc_field.wasm32.CarryOver.fe_ct_eq_spec
#print axioms ecc_field.wasm32.CarryOver.fe_eq_vartime_spec
#print axioms ecc_field.wasm32.CarryOver.fe_is_odd_spec
#print axioms ecc_field.wasm32.CarryOver.fe_from_canonical_spec
#print axioms ecc_field.wasm32.CarryOver.fe_from_canonical_const_spec
#print axioms ecc_field.wasm32.CarryOver.fe_from_limbs_reduced_spec
#print axioms ecc_field.wasm32.CarryOver.fe_from_montgomery_form_spec
#print axioms ecc_field.wasm32.CarryOver.fe_to_canonical_spec
#print axioms ecc_field.wasm32.CarryOver.fe_from_be_bytes_spec
#print axioms ecc_field.wasm32.CarryOver.fe_write_be_bytes_spec
#print axioms ecc_field.wasm32.CarryOver.limbs_from_le_bytes_spec
#print axioms ecc_field.wasm32.CarryOver.limbs_to_le_bytes_spec
#print axioms ecc_field.wasm32.CarryOver.new_public_spec
#print axioms ecc_field.wasm32.CarryOver.pow_public_spec
#print axioms ecc_field.wasm32.CarryOver.wide_pow_vartime_spec
#print axioms ecc_field.wasm32.CarryOver.wide_mont_mul_spec
#print axioms ecc_field.wasm32.CarryOver.wide_mont_square_spec
#print axioms ecc_field.armv7.mul_spec
#print axioms ecc_field.armv7.square_spec
#print axioms ecc_field.armv7.sub_mod_spec
#print axioms ecc_field.armv7.CarryOver.new_spec
#print axioms ecc_field.armv7.CarryOver.fe_add_spec
#print axioms ecc_field.armv7.CarryOver.fe_double_spec
#print axioms ecc_field.armv7.CarryOver.fe_sub_spec
#print axioms ecc_field.armv7.CarryOver.fe_neg_spec
#print axioms ecc_field.armv7.CarryOver.fe_mul_spec
#print axioms ecc_field.armv7.CarryOver.fe_square_spec
#print axioms ecc_field.armv7.CarryOver.fe_pow_vartime_spec
#print axioms ecc_field.armv7.CarryOver.modulus4_invert_spec
#print axioms ecc_field.armv7.CarryOver.fe_invert_spec
#print axioms ecc_field.armv7.CarryOver.fe_select_spec
#print axioms ecc_field.armv7.CarryOver.fe_is_zero_spec
#print axioms ecc_field.armv7.CarryOver.fe_ct_eq_spec
#print axioms ecc_field.armv7.CarryOver.fe_eq_vartime_spec
#print axioms ecc_field.armv7.CarryOver.fe_is_odd_spec
#print axioms ecc_field.armv7.CarryOver.fe_from_canonical_spec
#print axioms ecc_field.armv7.CarryOver.fe_from_canonical_const_spec
#print axioms ecc_field.armv7.CarryOver.fe_from_limbs_reduced_spec
#print axioms ecc_field.armv7.CarryOver.fe_from_montgomery_form_spec
#print axioms ecc_field.armv7.CarryOver.fe_to_canonical_spec
#print axioms ecc_field.armv7.CarryOver.fe_from_be_bytes_spec
#print axioms ecc_field.armv7.CarryOver.fe_write_be_bytes_spec
#print axioms ecc_field.armv7.CarryOver.limbs_from_le_bytes_spec
#print axioms ecc_field.armv7.CarryOver.limbs_to_le_bytes_spec
#print axioms ecc_field.armv7.CarryOver.new_public_spec
#print axioms ecc_field.armv7.CarryOver.pow_public_spec
#print axioms ecc_field.armv7.CarryOver.wide_pow_vartime_spec
#print axioms ecc_field.armv7.CarryOver.wide_mont_mul_spec
#print axioms ecc_field.armv7.CarryOver.wide_mont_square_spec
#print axioms ecc_field.i686.mul_spec
#print axioms ecc_field.i686.square_spec
#print axioms ecc_field.i686.sub_mod_spec
#print axioms ecc_field.i686.CarryOver.new_spec
#print axioms ecc_field.i686.CarryOver.fe_add_spec
#print axioms ecc_field.i686.CarryOver.fe_double_spec
#print axioms ecc_field.i686.CarryOver.fe_sub_spec
#print axioms ecc_field.i686.CarryOver.fe_neg_spec
#print axioms ecc_field.i686.CarryOver.fe_mul_spec
#print axioms ecc_field.i686.CarryOver.fe_square_spec
#print axioms ecc_field.i686.CarryOver.fe_pow_vartime_spec
#print axioms ecc_field.i686.CarryOver.modulus4_invert_spec
#print axioms ecc_field.i686.CarryOver.fe_invert_spec
#print axioms ecc_field.i686.CarryOver.fe_select_spec
#print axioms ecc_field.i686.CarryOver.fe_is_zero_spec
#print axioms ecc_field.i686.CarryOver.fe_ct_eq_spec
#print axioms ecc_field.i686.CarryOver.fe_eq_vartime_spec
#print axioms ecc_field.i686.CarryOver.fe_is_odd_spec
#print axioms ecc_field.i686.CarryOver.fe_from_canonical_spec
#print axioms ecc_field.i686.CarryOver.fe_from_canonical_const_spec
#print axioms ecc_field.i686.CarryOver.fe_from_limbs_reduced_spec
#print axioms ecc_field.i686.CarryOver.fe_from_montgomery_form_spec
#print axioms ecc_field.i686.CarryOver.fe_to_canonical_spec
#print axioms ecc_field.i686.CarryOver.fe_from_be_bytes_spec
#print axioms ecc_field.i686.CarryOver.fe_write_be_bytes_spec
#print axioms ecc_field.i686.CarryOver.limbs_from_le_bytes_spec
#print axioms ecc_field.i686.CarryOver.limbs_to_le_bytes_spec
#print axioms ecc_field.i686.CarryOver.new_public_spec
#print axioms ecc_field.i686.CarryOver.pow_public_spec
#print axioms ecc_field.i686.CarryOver.wide_pow_vartime_spec
#print axioms ecc_field.i686.CarryOver.wide_mont_mul_spec
#print axioms ecc_field.i686.CarryOver.wide_mont_square_spec
#print axioms ecc_field.x86.CarryOver.new_spec
#print axioms ecc_field.x86.CarryOver.fe_add_spec
#print axioms ecc_field.x86.CarryOver.fe_double_spec
#print axioms ecc_field.x86.CarryOver.fe_sub_spec
#print axioms ecc_field.x86.CarryOver.fe_neg_spec
#print axioms ecc_field.x86.CarryOver.fe_mul_spec
#print axioms ecc_field.x86.CarryOver.fe_square_spec
#print axioms ecc_field.x86.CarryOver.fe_pow_vartime_spec
#print axioms ecc_field.x86.CarryOver.modulus4_invert_spec
#print axioms ecc_field.x86.CarryOver.fe_invert_spec
#print axioms ecc_field.x86.CarryOver.fe_select_spec
#print axioms ecc_field.x86.CarryOver.fe_is_zero_spec
#print axioms ecc_field.x86.CarryOver.fe_ct_eq_spec
#print axioms ecc_field.x86.CarryOver.fe_eq_vartime_spec
#print axioms ecc_field.x86.CarryOver.fe_is_odd_spec
#print axioms ecc_field.x86.CarryOver.fe_from_canonical_spec
#print axioms ecc_field.x86.CarryOver.fe_from_canonical_const_spec
#print axioms ecc_field.x86.CarryOver.fe_from_limbs_reduced_spec
#print axioms ecc_field.x86.CarryOver.fe_from_montgomery_form_spec
#print axioms ecc_field.x86.CarryOver.fe_to_canonical_spec
#print axioms ecc_field.x86.CarryOver.fe_from_be_bytes_spec
#print axioms ecc_field.x86.CarryOver.fe_write_be_bytes_spec
#print axioms ecc_field.x86.CarryOver.limbs_from_le_bytes_spec
#print axioms ecc_field.x86.CarryOver.limbs_to_le_bytes_spec
#print axioms ecc_field.x86.CarryOver.new_public_spec
#print axioms ecc_field.x86.CarryOver.pow_public_spec
#print axioms ecc_field.x86.CarryOver.wide_pow_vartime_spec
#print axioms ecc_field.x86.CarryOver.wide_mont_mul_spec
#print axioms ecc_field.x86.CarryOver.wide_mont_square_spec
