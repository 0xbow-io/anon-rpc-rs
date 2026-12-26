/-
The types the WebAssembly extraction leaves external: the host extraction's (`EccP256.Types`, which
also declares the types both extractions share, `Wasm32_HOST_TYPES` in `check.sh`), and ecc-field's
DIT guard as wasm32 compiles it. wasm32 has no DIT, so the guard sets nothing and holds nothing a
proof reads: the unit type.
-/
module
public import Aeneas
public import EccP256.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_p256.wasm32

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit

end ecc_p256.wasm32
