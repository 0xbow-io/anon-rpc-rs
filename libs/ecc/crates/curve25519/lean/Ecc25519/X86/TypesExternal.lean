/-
The types the x86_64 extraction leaves external: the host extraction's (`Ecc25519.Types`, which
also declares the types both extractions share, `X86_HOST_TYPES` in `check.sh`), and ecc-field's
DIT guard as a target without DIT compiles it, which the WebAssembly extraction's externals define
(`Ecc25519.Wasm32.TypesExternal`): x86_64 has no DIT either.
-/
module
public import Aeneas
public import Ecc25519.Types
public import Ecc25519.Wasm32.TypesExternal
