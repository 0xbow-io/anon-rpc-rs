/-
The type the WebAssembly extraction leaves external: `ct_choice.choice.Choice`, the one
ct-choice's own extraction declares (`Ct.Types`), through the host extraction's types
(`EccField.Types`), which also declares the types both extractions share (`Wasm32_HOST_TYPES` in
`check.sh`).
-/
module
public import Aeneas
public import EccField.Types
@[expose] public section
open Aeneas Aeneas.Std Result
