/-
The axiom audit. `#audit_axioms` walks every declaration of every `ArmA64` module, collects the
axioms each depends on transitively, and fails the compile when any is not one of Lean's three
standard axioms. The `#print axioms` lines at the end are the lane theorems the kernel proofs in
sha2-hmac, keccak-kmac, sha1 and inflate build on; `check.sh` compares their output with
`axioms.expected`.
-/
import Lean
import ArmA64.Intrinsics
import ArmA64.Lanes
import ArmA64.Sha1Lanes
import ArmA64.ChecksumIntrinsics
import ArmA64.CrcLanes
import ArmA64.AdlerLanes

open Lean Elab Command

/-- The axioms a proof here may rest on: Lean's standard three. -/
private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_axioms" : command => do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut offending : Array (Name × Name) := #[]
  for h : index in [0:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[index]
    unless (`ArmA64).isPrefixOf moduleName do
      continue
    for constant in env.header.moduleData[index]!.constNames do
      audited := audited + 1
      for axiomName in ← liftCoreM (collectAxioms constant) do
        unless allowedAxioms.contains axiomName do
          offending := offending.push (constant, axiomName)
  if audited == 0 then
    throwError "axiom-audit: no ArmA64 declaration found"
  unless offending.isEmpty do
    throwError "axiom-audit: declarations depend on axioms beyond the standard three: {offending}"
  logInfo m!"axiom-audit: {audited} declarations, none beyond propext, Classical.choice, Quot.sound"

#audit_axioms

#print axioms ArmA64.SHA256H_lanes
#print axioms ArmA64.SHA256H2_lanes
#print axioms ArmA64.SHA256SU0_lanes
#print axioms ArmA64.SHA256SU1_lanes
#print axioms ArmA64.SHA512H_lanes
#print axioms ArmA64.SHA512H2_lanes
#print axioms ArmA64.SHA512SU0_lanes
#print axioms ArmA64.SHA512SU1_lanes
#print axioms ArmA64.EOR3_lanes64
#print axioms ArmA64.RAX1_lanes64
#print axioms ArmA64.XAR_lanes64
#print axioms ArmA64.BCAX_lanes64
#print axioms ArmA64.REV32_lanes8
#print axioms ArmA64.REV64_lanes8
#print axioms ArmA64.LD1_8
#print axioms ArmA64.BIC_lanes64
#print axioms ArmA64.ZIP1_lanes64
#print axioms ArmA64.ZIP2_lanes64
#print axioms ArmA64.SHL_SRI_lanes64
#print axioms ArmA64.vcreate_u64_eq
#print axioms ArmA64.vcombine_u64_lanes
#print axioms ArmA64.SHA1C_lanes
#print axioms ArmA64.SHA1P_lanes
#print axioms ArmA64.SHA1M_lanes
#print axioms ArmA64.SHA1H_round4
#print axioms ArmA64.SHA1SU0_lanes
#print axioms ArmA64.SHA1SU1_lanes
#print axioms ArmA64.crc32b_eq
#print axioms ArmA64.crc32d_eq
#print axioms ArmA64.elem_forLoop
#print axioms ArmA64.lane_vaddq_u32
#print axioms ArmA64.lane_vpaddlq_u8
#print axioms ArmA64.lane_vpadalq_u8
#print axioms ArmA64.lane_vpadalq_u16
#print axioms ArmA64.lane_vaddw_u8
#print axioms ArmA64.lane_vaddw_high_u8
#print axioms ArmA64.lane_vmovl_u8
#print axioms ArmA64.lane_vmovl_high_u8
#print axioms ArmA64.lane_vmlal_u16
#print axioms ArmA64.lane_vmlal_high_u16
#print axioms ArmA64.lane_vshlq_n_u32
#print axioms ArmA64.lane_vdupq_n_u32
#print axioms ArmA64.lane_vdupq_n_u16
#print axioms ArmA64.lane_vld1q_u8
#print axioms ArmA64.vaddvq_u32_toNat
