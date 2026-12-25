/-
The standard-library types the extraction reaches and Aeneas's library does not define, written
by hand. `check.sh` fails when the extraction needs any other.

- The NEON vector types `uint8x16_t` and `uint32x4_t` are one 128-bit register each, as the Arm
  instruction models in `lean/arm-a64` (`ArmA64`) take them: lane `i` of `n`-bit elements is bits
  `n i` to `n i + n - 1`. They are declared in the namespace `sha1`, where the extraction's names
  resolve, so a package that imports this one and another extraction that declares the same
  names at the root sees no clash; both are `BitVec 128`.
-/
module
public import Aeneas
@[expose] public section

namespace sha1

abbrev core.core_arch.arm_shared.neon.uint8x16_t : Type := BitVec 128

abbrev core.core_arch.arm_shared.neon.uint32x4_t : Type := BitVec 128

end sha1
