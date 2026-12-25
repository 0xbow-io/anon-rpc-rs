/-
The types the i686 extraction leaves external: the host extraction's (`Ecc25519.Types`, which
also declares the types both extractions share, `I686_HOST_TYPES` in `check.sh`), and ecc-field's
DIT guard as a target without DIT compiles it, which the WebAssembly extraction's externals define
(`Ecc25519.Wasm32.TypesExternal`): i686 has no DIT either.
-/
module
public import Aeneas
public import Ecc25519.Types
public import Ecc25519.Wasm32.TypesExternal
