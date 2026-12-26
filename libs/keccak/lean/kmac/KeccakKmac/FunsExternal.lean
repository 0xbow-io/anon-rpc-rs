/-
The standard-library functions the extraction reaches and Aeneas's library does not define,
written by hand. `check.sh` fails when the extraction needs any other.

- The Neon intrinsics of the NEON permutations (`src/simd/neon.rs`) are the instructions Arm's Neon intrinsics reference names, through the models of Arm's
  pseudocode in `lean/arm-a64` (`ArmA64.Intrinsics`). A scalar argument or result is the
  general register's 64 bits. A lane index or rotation immediate outside the range Rust accepts
  at compile time fails.
- `uint64x2_t`'s `Clone`, which `[vdupq_n_u64(0); LANES]` reaches, returns its argument: the
  type is `Copy`, and stdarch derives `Clone` for it.
- `wipe::wipe` (`src/wipe.rs`) writes zero to each of the 25 lanes through ct-wipe's
  `write_volatile` stores, which Aeneas can't take. It is defined as the all-zero state it leaves, and the crate's Kani harness
  (`src/proofs.rs`) proves the Rust function does that. `wipe::wipe_digest` is the same for a
  digest's four lanes.
- `wipe::wipe_frames`, `wipe::wipe_node_frames` and `wipe::wipe_x4_frames` (`src/wipe.rs`) zero
  the stack below their caller through ct-wipe's `wipe_stack`, memory that holds no value of the
  model, so they do nothing here.
- `simd::neon::sha3_available` (`src/simd/neon.rs`) detects `FEAT_SHA3` at run time where the
  build doesn't enable it, as on iOS, Android and Linux. Whether the CPU has it is fixed for a
  run but unknown here, so it reads the opaque `cpuHasSha3`, and the dispatch theorems cover
  both answers.
- `simd::neon::xar::xar` (`src/simd/neon.rs`) is one `XAR` instruction in inline assembly, which
  Aeneas can't take. It is defined as that instruction's model, the one `vxarq_u64` uses: the
  assembly's operands are the intrinsic's, and an immediate above 63 doesn't assemble.
-/
module
public import Aeneas
public import KeccakKmac.Types
public import ArmA64.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result
open keccak_kmac

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_u64"]
def core.core_arch.arm_shared.neon.generated.vdupq_n_u64 (value : Std.U64) : Result uint64x2_t :=
  ok (ArmA64.vdupq_n_u64 value.bv)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vsetq_lane_u64"]
def core.core_arch.arm_shared.neon.generated.vsetq_lane_u64 (LANE : Std.I32) (a : Std.U64)
    (v : uint64x2_t) : Result uint64x2_t :=
  if 0 ≤ LANE.val ∧ LANE.val ≤ 1 then ok (ArmA64.vsetq_lane_u64 LANE.val.toNat a.bv v)
  else fail .panic

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u64"]
def core.core_arch.arm_shared.neon.generated.veorq_u64 (a b : uint64x2_t) : Result uint64x2_t :=
  ok (ArmA64.veorq_u64 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::veor3q_u64"]
def core.core_arch.aarch64.neon.generated.veor3q_u64 (a b c : uint64x2_t) :
    Result uint64x2_t :=
  ok (ArmA64.veor3q_u64 a b c)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vrax1q_u64"]
def core.core_arch.aarch64.neon.generated.vrax1q_u64 (a b : uint64x2_t) : Result uint64x2_t :=
  ok (ArmA64.vrax1q_u64 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vxarq_u64"]
def core.core_arch.aarch64.neon.generated.vxarq_u64 (IMM6 : Std.I32) (a b : uint64x2_t) :
    Result uint64x2_t :=
  if 0 ≤ IMM6.val ∧ IMM6.val ≤ 63 then ok (ArmA64.vxarq_u64 IMM6.val.toNat a b)
  else fail .panic

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vbcaxq_u64"]
def core.core_arch.aarch64.neon.generated.vbcaxq_u64 (a b c : uint64x2_t) :
    Result uint64x2_t :=
  ok (ArmA64.vbcaxq_u64 a b c)

open core.core_arch.arm_shared.neon in
@[rust_fun
  "core::core_arch::arm_shared::neon::{core::clone::Clone<core::core_arch::arm_shared::neon::uint64x2_t>}::clone"]
def core.core_arch.arm_shared.neon.uint64x2_t.Insts.CoreCloneClone.clone (v : uint64x2_t) :
    Result uint64x2_t :=
  ok v

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vcreate_u64"]
def core.core_arch.arm_shared.neon.generated.vcreate_u64 (a : Std.U64) : Result uint64x1_t :=
  ok (ArmA64.vcreate_u64 a.bv)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vcombine_u64"]
def core.core_arch.arm_shared.neon.generated.vcombine_u64 (low high : uint64x1_t) :
    Result uint64x2_t :=
  ok (ArmA64.vcombine_u64 low high)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vzip1q_u64"]
def core.core_arch.aarch64.neon.generated.vzip1q_u64 (a b : uint64x2_t) : Result uint64x2_t :=
  ok (ArmA64.vzip1q_u64 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vzip2q_u64"]
def core.core_arch.aarch64.neon.generated.vzip2q_u64 (a b : uint64x2_t) : Result uint64x2_t :=
  ok (ArmA64.vzip2q_u64 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vbicq_u64"]
def core.core_arch.arm_shared.neon.generated.vbicq_u64 (a b : uint64x2_t) : Result uint64x2_t :=
  ok (ArmA64.vbicq_u64 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vshlq_n_u64"]
def core.core_arch.arm_shared.neon.generated.vshlq_n_u64 (N : Std.I32) (a : uint64x2_t) :
    Result uint64x2_t :=
  if 0 ≤ N.val ∧ N.val ≤ 63 then ok (ArmA64.vshlq_n_u64 N.val.toNat a) else fail .panic

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vsriq_n_u64"]
def core.core_arch.aarch64.neon.generated.vsriq_n_u64 (N : Std.I32) (a b : uint64x2_t) :
    Result uint64x2_t :=
  if 1 ≤ N.val ∧ N.val ≤ 64 then ok (ArmA64.vsriq_n_u64 N.val.toNat a b) else fail .panic

/-- Whether the CPU running the code has `FEAT_SHA3`: fixed for a run, unknown to the proofs. -/
opaque cpuHasSha3 : Bool

def simd.neon.sha3_available : Result Bool := ok cpuHasSha3

/-- The state `wipe` leaves: every lane zero. -/
def wipe.wipe (_lanes : Array Std.U64 25#usize) : Result (Array Std.U64 25#usize) :=
  ok (Array.repeat 25#usize 0#u64)

/-- The digest lanes `wipe_digest` leaves: every lane zero. -/
def wipe.wipe_digest (_lanes : Array Std.U64 4#usize) : Result (Array Std.U64 4#usize) :=
  ok (Array.repeat 4#usize 0#u64)

/-- `wipe_frames` writes only stack the model has no value in. -/
def keccak_kmac.wipe.wipe_frames : Result Unit := ok ()

/-- `wipe_node_frames` writes only stack the model has no value in. -/
def keccak_kmac.wipe.wipe_node_frames : Result Unit := ok ()

/-- `wipe_x4_frames` writes only stack the model has no value in. -/
def keccak_kmac.wipe.wipe_x4_frames : Result Unit := ok ()

open core.core_arch.arm_shared.neon in
/-- `rot(a ^ b, R)` to the right in each lane: the `XAR` instruction the assembly emits. -/
def simd.neon.xar.xar (R : Std.U32) (a b : uint64x2_t) : Result uint64x2_t :=
  if R.val ≤ 63 then ok (ArmA64.vxarq_u64 R.val a b) else fail .panic
