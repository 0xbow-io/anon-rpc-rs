/-
The standard-library types the extraction reaches and Aeneas's library does not
define, written by hand. `check.sh` fails when the extraction needs any other.

- The NEON vector types are one 128-bit register each, as the Arm instruction models in
  `lean/arm-a64` (`ArmA64`) take them: lane `i` of `n`-bit elements is bits `n i` to
  `n i + n - 1`.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

-- In this crate's namespace, because the extractions of sha2-hmac, keccak-kmac and chacha20-poly1305 define
-- some of the same names and tls-client-floor's package imports them all.
namespace aes_gcm

@[rust_type "core::core_arch::arm_shared::neon::uint8x16_t"]
abbrev core.core_arch.arm_shared.neon.uint8x16_t : Type := BitVec 128

@[rust_type "core::core_arch::arm_shared::neon::uint32x4_t"]
abbrev core.core_arch.arm_shared.neon.uint32x4_t : Type := BitVec 128

@[rust_type "core::core_arch::arm_shared::neon::uint64x2_t"]
abbrev core.core_arch.arm_shared.neon.uint64x2_t : Type := BitVec 128

@[rust_type "core::core_arch::arm_shared::neon::poly64x2_t"]
abbrev core.core_arch.arm_shared.neon.poly64x2_t : Type := BitVec 128

end aes_gcm
