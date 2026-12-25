/-
The standard-library types the extraction reaches and Aeneas's library does not define, written
by hand. `check.sh` fails when the extraction needs any other.
- The NEON vector types are registers as the Arm instruction models in `lean/arm-a64` (`ArmA64`)
  take them: a 128-bit vector (`uint8x16_t`, `uint16x8_t`, `uint32x4_t`) is one register's 128
  bits and a 64-bit one (`uint8x8_t`, `uint16x4_t`) its low 64 bits, lane `i` of `n`-bit elements
  bits `n i` to `n i + n - 1`. They are declared in the namespace `inflate_decoder`, where the
  extraction's names resolve, so a package that imports this one and another extraction that
  declares the same names sees no clash.
-/
module
public import Aeneas
@[expose] public section
namespace inflate_decoder
abbrev core.core_arch.arm_shared.neon.uint8x16_t : Type := BitVec 128
abbrev core.core_arch.arm_shared.neon.uint16x8_t : Type := BitVec 128
abbrev core.core_arch.arm_shared.neon.uint32x4_t : Type := BitVec 128
abbrev core.core_arch.arm_shared.neon.uint8x8_t : Type := BitVec 64
abbrev core.core_arch.arm_shared.neon.uint16x4_t : Type := BitVec 64
end inflate_decoder
