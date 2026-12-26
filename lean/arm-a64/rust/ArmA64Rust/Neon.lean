/-
The Neon type and intrinsic that both sha2-hmac's and keccak-kmac's extractions reach, in the form
their `TypesExternal.lean` and `FunsExternal.lean` take the others: `uint64x2_t` is one 128-bit
register, lane 0 bits 0 to 63 and lane 1 bits 64 to 127, as the Arm instruction models in
`ArmA64` take it.
-/
module
public import Aeneas
public import ArmA64.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_type "core::core_arch::arm_shared::neon::uint64x2_t"]
abbrev core.core_arch.arm_shared.neon.uint64x2_t : Type := BitVec 128

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vgetq_lane_u64"]
def core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 (IMM5 : Std.I32) (v : uint64x2_t) :
    Result Std.U64 :=
  if 0 ≤ IMM5.val ∧ IMM5.val ≤ 1 then ok ⟨ArmA64.vgetq_lane_u64 IMM5.val.toNat v⟩
  else fail .panic
