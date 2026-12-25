/-
The axiom audit. `#audit_axioms` walks every declaration of every `Ecc25519` module, the
generated `Types` and `Funs` included, collects the axioms each depends on transitively, and
fails the compile when any is not one of Lean's three standard axioms. The `#print axioms` lines
below are the headline theorems; `check.sh` compares their output with `axioms.expected`, so any
new axiom shows as a change there.
-/
import Ecc25519.Funs
import Ecc25519.Proofs.Octets
import Ecc25519.Proofs.Scalar
import Ecc25519.Proofs.Sqrt
import Ecc25519.Proofs.EdwardsPoint
import Ecc25519.Proofs.EdwardsEncode
import Ecc25519.Proofs.EdwardsSpec
import Ecc25519.Proofs.EdwardsDecodeSpec
import Ecc25519.Proofs.EdwardsMul
import Ecc25519.Proofs.EdwardsBase
import Ecc25519.Proofs.EdwardsDouble
import Ecc25519.Proofs.EdwardsMontgomery
import Ecc25519.Proofs.EdwardsOrder
import Ecc25519.Proofs.CurveEdwards
import Ecc25519.Proofs.CurveIdentities
import Ecc25519.Wasm32.Proofs.CarryOver
import Ecc25519.Armv7.Proofs.CarryOver
import Ecc25519.X86.Proofs.CarryOver
import Ecc25519.I686.Proofs.CarryOver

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
    unless (`Ecc25519).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no Ecc25519 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms
#print axioms Ecc25519.Primes.p_prime
#print axioms Ecc25519.Primes.L_prime
#print axioms ecc_25519.fe_from_bytes_spec
#print axioms ecc_25519.fe_to_bytes_spec
#print axioms ecc_25519.fe_add
#print axioms ecc_25519.fe_sub
#print axioms ecc_25519.fe_mul
#print axioms ecc_25519.fe_square
#print axioms ecc_25519.fe_neg
#print axioms ecc_25519.fe_ct_eq
#print axioms ecc_25519.fe_is_zero
#print axioms ecc_25519.fe_is_negative
#print axioms ecc_25519.fe_invert
#print axioms ecc_25519.scalar.reduce_259_spec
#print axioms ecc_25519.scalar.reduce_512_spec
#print axioms ecc_25519.scalar.from_wide_bytes_spec
#print axioms ecc_25519.scalar.reduce_wide_bytes_spec
#print axioms ecc_25519.scalar.from_bytes_reduced_spec
#print axioms ecc_25519.scalar.from_canonical_bytes_spec
#print axioms ecc_25519.scalar.to_bytes_spec
#print axioms ecc_25519.square_n_spec
#print axioms ecc_25519.pow_p58_spec
#print axioms ecc_25519.sqrtM1_sq
#print axioms ecc_25519.sqrt_ratio_spec
#print axioms Ecc25519.dE_not_sq
#print axioms ecc_25519.add_spec
#print axioms ecc_25519.double_spec
#print axioms ecc_25519.neg_spec
#print axioms ecc_25519.compress_spec
#print axioms ecc_25519.compress_encode
#print axioms ecc_25519.toPt_add
#print axioms ecc_25519.toPt_neg
#print axioms ecc_25519.decompress_spec
#print axioms ecc_25519.decompress_strict_spec
#print axioms ecc_25519.decompress_lenient_spec
#print axioms Ecc25519.Edwards.addE_assoc
#print axioms ecc_25519.smul_spec
#print axioms ecc_25519.pt_ct_eq_spec
#print axioms ecc_25519.is_identity_spec
#print axioms ecc_25519.mul_by_cofactor_spec
#print axioms ecc_25519.is_small_order_curve_spec
#print axioms ecc_25519.sub_curve_spec
#print axioms ecc_25519.mul_curve_spec
#print axioms ecc_25519.mul_base_spec
#print axioms ecc_25519.naf_spec
#print axioms ecc_25519.mul_base_double_vartime_spec
#print axioms ecc_25519.to_montgomery_spec
#print axioms ecc_25519.L_smul_B
#print axioms ecc_25519.card_CPt
#print axioms ecc_25519.smul_8L
#print axioms ecc_25519.wasm32.fe_from_bytes_spec
#print axioms ecc_25519.wasm32.fe_to_bytes_spec
#print axioms ecc_25519.wasm32.carry_spec25
#print axioms ecc_25519.wasm32.fe_add_uncarried_spec
#print axioms ecc_25519.wasm32.fe_sub_uncarried_spec
#print axioms ecc_25519.wasm32.fe_add_spec
#print axioms ecc_25519.wasm32.fe_sub_spec
#print axioms ecc_25519.wasm32.fe_mul_spec
#print axioms ecc_25519.wasm32.fe_square_spec
#print axioms ecc_25519.wasm32.fe_mul_a24_spec
#print axioms ecc_25519.wasm32.fe_select_spec
#print axioms ecc_25519.wasm32.fe_swap_spec
#print axioms ecc_25519.wasm32.scalar.mac_spec
#print axioms ecc_25519.wasm32.scalar.to_scalar_spec
#print axioms ecc_25519.wasm32.CarryOver.point_repr
#print axioms ecc_25519.wasm32.CarryOver.scalar.reduce_512_spec
#print axioms ecc_25519.wasm32.CarryOver.scalar.from_wide_bytes_spec
#print axioms ecc_25519.wasm32.CarryOver.scalar.reduce_wide_bytes_spec
#print axioms ecc_25519.wasm32.CarryOver.scalar.from_bytes_reduced_spec
#print axioms ecc_25519.wasm32.CarryOver.scalar.from_canonical_bytes_spec
#print axioms ecc_25519.wasm32.CarryOver.scalar.to_bytes_spec
#print axioms ecc_25519.wasm32.CarryOver.fe_add
#print axioms ecc_25519.wasm32.CarryOver.fe_sub
#print axioms ecc_25519.wasm32.CarryOver.fe_mul
#print axioms ecc_25519.wasm32.CarryOver.fe_square
#print axioms ecc_25519.wasm32.CarryOver.fe_neg
#print axioms ecc_25519.wasm32.CarryOver.fe_ct_eq
#print axioms ecc_25519.wasm32.CarryOver.fe_is_zero
#print axioms ecc_25519.wasm32.CarryOver.fe_is_negative
#print axioms ecc_25519.wasm32.CarryOver.fe_invert
#print axioms ecc_25519.wasm32.CarryOver.sqrt_ratio_spec
#print axioms ecc_25519.wasm32.CarryOver.add_spec
#print axioms ecc_25519.wasm32.CarryOver.double_spec
#print axioms ecc_25519.wasm32.CarryOver.neg_spec
#print axioms ecc_25519.wasm32.CarryOver.sub_curve_spec
#print axioms ecc_25519.wasm32.CarryOver.mul_by_cofactor_spec
#print axioms ecc_25519.wasm32.CarryOver.pt_ct_eq_spec
#print axioms ecc_25519.wasm32.CarryOver.is_identity_spec
#print axioms ecc_25519.wasm32.CarryOver.is_small_order_curve_spec
#print axioms ecc_25519.wasm32.CarryOver.compress_encode
#print axioms ecc_25519.wasm32.CarryOver.decompress_strict_spec
#print axioms ecc_25519.wasm32.CarryOver.decompress_lenient_spec
#print axioms ecc_25519.wasm32.CarryOver.to_montgomery_spec
#print axioms ecc_25519.wasm32.CarryOver.mul_curve_spec
#print axioms ecc_25519.wasm32.CarryOver.mul_base_spec
#print axioms ecc_25519.wasm32.CarryOver.mul_base_double_vartime_spec
#print axioms ecc_25519.armv7.CarryOver.point_repr
#print axioms ecc_25519.armv7.CarryOver.scalar.reduce_512_spec
#print axioms ecc_25519.armv7.CarryOver.scalar.from_wide_bytes_spec
#print axioms ecc_25519.armv7.CarryOver.scalar.reduce_wide_bytes_spec
#print axioms ecc_25519.armv7.CarryOver.scalar.from_bytes_reduced_spec
#print axioms ecc_25519.armv7.CarryOver.scalar.from_canonical_bytes_spec
#print axioms ecc_25519.armv7.CarryOver.scalar.to_bytes_spec
#print axioms ecc_25519.armv7.CarryOver.fe_add
#print axioms ecc_25519.armv7.CarryOver.fe_sub
#print axioms ecc_25519.armv7.CarryOver.fe_mul
#print axioms ecc_25519.armv7.CarryOver.fe_square
#print axioms ecc_25519.armv7.CarryOver.fe_neg
#print axioms ecc_25519.armv7.CarryOver.fe_ct_eq
#print axioms ecc_25519.armv7.CarryOver.fe_is_zero
#print axioms ecc_25519.armv7.CarryOver.fe_is_negative
#print axioms ecc_25519.armv7.CarryOver.fe_invert
#print axioms ecc_25519.armv7.CarryOver.sqrt_ratio_spec
#print axioms ecc_25519.armv7.CarryOver.add_spec
#print axioms ecc_25519.armv7.CarryOver.double_spec
#print axioms ecc_25519.armv7.CarryOver.neg_spec
#print axioms ecc_25519.armv7.CarryOver.sub_curve_spec
#print axioms ecc_25519.armv7.CarryOver.mul_by_cofactor_spec
#print axioms ecc_25519.armv7.CarryOver.pt_ct_eq_spec
#print axioms ecc_25519.armv7.CarryOver.is_identity_spec
#print axioms ecc_25519.armv7.CarryOver.is_small_order_curve_spec
#print axioms ecc_25519.armv7.CarryOver.compress_encode
#print axioms ecc_25519.armv7.CarryOver.decompress_strict_spec
#print axioms ecc_25519.armv7.CarryOver.decompress_lenient_spec
#print axioms ecc_25519.armv7.CarryOver.to_montgomery_spec
#print axioms ecc_25519.armv7.CarryOver.mul_curve_spec
#print axioms ecc_25519.armv7.CarryOver.mul_base_spec
#print axioms ecc_25519.armv7.CarryOver.mul_base_double_vartime_spec
#print axioms ecc_25519.i686.CarryOver.point_repr
#print axioms ecc_25519.i686.CarryOver.scalar.reduce_512_spec
#print axioms ecc_25519.i686.CarryOver.scalar.from_wide_bytes_spec
#print axioms ecc_25519.i686.CarryOver.scalar.reduce_wide_bytes_spec
#print axioms ecc_25519.i686.CarryOver.scalar.from_bytes_reduced_spec
#print axioms ecc_25519.i686.CarryOver.scalar.from_canonical_bytes_spec
#print axioms ecc_25519.i686.CarryOver.scalar.to_bytes_spec
#print axioms ecc_25519.i686.CarryOver.fe_add
#print axioms ecc_25519.i686.CarryOver.fe_sub
#print axioms ecc_25519.i686.CarryOver.fe_mul
#print axioms ecc_25519.i686.CarryOver.fe_square
#print axioms ecc_25519.i686.CarryOver.fe_neg
#print axioms ecc_25519.i686.CarryOver.fe_ct_eq
#print axioms ecc_25519.i686.CarryOver.fe_is_zero
#print axioms ecc_25519.i686.CarryOver.fe_is_negative
#print axioms ecc_25519.i686.CarryOver.fe_invert
#print axioms ecc_25519.i686.CarryOver.sqrt_ratio_spec
#print axioms ecc_25519.i686.CarryOver.add_spec
#print axioms ecc_25519.i686.CarryOver.double_spec
#print axioms ecc_25519.i686.CarryOver.neg_spec
#print axioms ecc_25519.i686.CarryOver.sub_curve_spec
#print axioms ecc_25519.i686.CarryOver.mul_by_cofactor_spec
#print axioms ecc_25519.i686.CarryOver.pt_ct_eq_spec
#print axioms ecc_25519.i686.CarryOver.is_identity_spec
#print axioms ecc_25519.i686.CarryOver.is_small_order_curve_spec
#print axioms ecc_25519.i686.CarryOver.compress_encode
#print axioms ecc_25519.i686.CarryOver.decompress_strict_spec
#print axioms ecc_25519.i686.CarryOver.decompress_lenient_spec
#print axioms ecc_25519.i686.CarryOver.to_montgomery_spec
#print axioms ecc_25519.i686.CarryOver.mul_curve_spec
#print axioms ecc_25519.i686.CarryOver.mul_base_spec
#print axioms ecc_25519.i686.CarryOver.mul_base_double_vartime_spec
#print axioms ecc_25519.x86.CarryOver.point_repr
#print axioms ecc_25519.x86.CarryOver.scalar.reduce_512_spec
#print axioms ecc_25519.x86.CarryOver.scalar.from_wide_bytes_spec
#print axioms ecc_25519.x86.CarryOver.scalar.reduce_wide_bytes_spec
#print axioms ecc_25519.x86.CarryOver.scalar.from_bytes_reduced_spec
#print axioms ecc_25519.x86.CarryOver.scalar.from_canonical_bytes_spec
#print axioms ecc_25519.x86.CarryOver.scalar.to_bytes_spec
#print axioms ecc_25519.x86.CarryOver.fe_add
#print axioms ecc_25519.x86.CarryOver.fe_sub
#print axioms ecc_25519.x86.CarryOver.fe_mul
#print axioms ecc_25519.x86.CarryOver.fe_square
#print axioms ecc_25519.x86.CarryOver.fe_neg
#print axioms ecc_25519.x86.CarryOver.fe_ct_eq
#print axioms ecc_25519.x86.CarryOver.fe_is_zero
#print axioms ecc_25519.x86.CarryOver.fe_is_negative
#print axioms ecc_25519.x86.CarryOver.fe_invert
#print axioms ecc_25519.x86.CarryOver.sqrt_ratio_spec
#print axioms ecc_25519.x86.CarryOver.add_spec
#print axioms ecc_25519.x86.CarryOver.double_spec
#print axioms ecc_25519.x86.CarryOver.neg_spec
#print axioms ecc_25519.x86.CarryOver.sub_curve_spec
#print axioms ecc_25519.x86.CarryOver.mul_by_cofactor_spec
#print axioms ecc_25519.x86.CarryOver.pt_ct_eq_spec
#print axioms ecc_25519.x86.CarryOver.is_identity_spec
#print axioms ecc_25519.x86.CarryOver.is_small_order_curve_spec
#print axioms ecc_25519.x86.CarryOver.compress_encode
#print axioms ecc_25519.x86.CarryOver.decompress_strict_spec
#print axioms ecc_25519.x86.CarryOver.decompress_lenient_spec
#print axioms ecc_25519.x86.CarryOver.to_montgomery_spec
#print axioms ecc_25519.x86.CarryOver.mul_curve_spec
#print axioms ecc_25519.x86.CarryOver.mul_base_spec
#print axioms ecc_25519.x86.CarryOver.mul_base_double_vartime_spec
