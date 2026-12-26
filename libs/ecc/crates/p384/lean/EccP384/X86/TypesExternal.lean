/-
The types the x86_64 extraction leaves external: the host extraction's (`EccP384.Types`, which
also declares the types both extractions share, `X86_HOST_TYPES` in `check.sh`), and ecc-field's
DIT guard as x86 compiles it. x86 has no DIT, so the guard sets nothing and holds nothing a
proof reads: the unit type.
-/
module
public import Aeneas
public import EccP384.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_p384.x86

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit

end ecc_p384.x86
