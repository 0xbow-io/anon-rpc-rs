/-
The types the WebAssembly extraction leaves external. `check.sh` fails when the extraction needs
any other.

- The soft GHASH key has no `#[cfg]` that the two extractions tell apart, so inside the namespace
  `aes_gcm.wasm32` its name resolves to the host extraction's definition (`AesGcm.Types`).
- The x86_64 extraction's types are imported only to keep names apart: Aeneas numbers the
  discriminant instances it generates in the root namespace by what is already imported, so two
  extractions that don't see each other would both define `instDiscriminantFormIsize_1`, and no
  module could import both.
-/
module
public import Aeneas
public import AesGcm.Types
public import AesGcm.X86.Types
