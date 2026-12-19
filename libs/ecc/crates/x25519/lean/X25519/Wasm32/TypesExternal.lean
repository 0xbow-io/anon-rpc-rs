/-
The types the WebAssembly extraction leaves external. ecc-25519's are that crate's WebAssembly
extraction's (`Ecc25519.Wasm32.Types`), bound here under the names the code uses; `carry_over`
fails when the extraction reaches a host type that has a WebAssembly counterpart. ecc-field's DIT
guard on a target without DIT is the unit type, as the host's is.
-/
module
public import Aeneas
public import X25519.Types
public import Ecc25519.Wasm32.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace x25519.wasm32

@[reducible] def ecc_25519.edwards.EdwardsPoint := _root_.ecc_25519.wasm32.edwards.EdwardsPoint
@[reducible] def ecc_25519.field.FieldElement := _root_.ecc_25519.wasm32.field.FieldElement
@[reducible] def ecc_25519.field.Sum := _root_.ecc_25519.wasm32.field.Sum

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit

end x25519.wasm32
