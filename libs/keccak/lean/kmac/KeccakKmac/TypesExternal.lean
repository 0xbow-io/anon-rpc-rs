/-
The standard-library types the extraction reaches and Aeneas's library does not define, written
by hand. `check.sh` fails when the extraction needs any other.

- The NEON vector type `uint64x2_t`, which sha2-hmac's extraction reaches too, is in
  `ArmA64Rust.Neon`. `uint64x1_t` is a register's low 64 bits, its `.1D` arrangement.
-/
module
public import Aeneas
public import ArmA64Rust.Neon
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_type "core::core_arch::arm_shared::neon::uint64x1_t"]
abbrev core.core_arch.arm_shared.neon.uint64x1_t : Type := BitVec 64
