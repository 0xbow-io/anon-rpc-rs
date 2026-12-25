/-
The types the 32-bit ARM extraction leaves external: the host extraction's (`EccK256.Types`, which
also declares the types both extractions share, `Armv7_HOST_TYPES` in `check.sh`), and ecc-field's
DIT guard as armv7 compiles it. armv7 has no DIT, so the guard sets nothing and holds nothing a
proof reads: the unit type.
-/
module
public import Aeneas
public import EccK256.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_k256.armv7

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit

end ecc_k256.armv7
