/-
The standard-library types the extraction reaches and Aeneas's library does not define, written
by hand. `check.sh` fails when the extraction needs any other.

- The NEON vector types `uint8x16_t` and `uint32x4_t` are one 128-bit register each, as the Arm
  instruction models in `lean/arm-a64` (`ArmA64`) take them: lane `i` of `n`-bit elements is bits
  `n i` to `n i + n - 1`. `uint64x2_t`, which keccak-kmac's extraction reaches too, is in
  `ArmA64Rust.Neon`.
-/
module
public import Aeneas
public import ArmA64Rust.Neon
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_type "core::core_arch::arm_shared::neon::uint8x16_t"]
abbrev core.core_arch.arm_shared.neon.uint8x16_t : Type := BitVec 128

@[rust_type "core::core_arch::arm_shared::neon::uint32x4_t"]
abbrev core.core_arch.arm_shared.neon.uint32x4_t : Type := BitVec 128
