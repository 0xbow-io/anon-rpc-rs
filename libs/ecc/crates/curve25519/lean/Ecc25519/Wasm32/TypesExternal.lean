/-
The types the WebAssembly extraction leaves external: the host extraction's (`Ecc25519.Types`,
which also declares the types both extractions share, `Wasm32_HOST_TYPES` in `check.sh`), and
ecc-field's DIT guard as wasm32 compiles it. wasm32 has no DIT, so `ecc_field::dit::no_dit::Guard`
sets nothing and holds nothing a proof reads: the unit type.
-/
module
public import Aeneas
public import Ecc25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit
