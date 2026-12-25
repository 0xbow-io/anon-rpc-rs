/-
The types the Android aarch64 extraction leaves external. `check.sh` fails when the extraction
needs any other.

- The soft GHASH key has no `#[cfg]` that the extractions tell apart, so inside the namespace
  `aes_gcm.android` its name resolves to the host extraction's definition (`AesGcm.Types`). Only
  counter mode is extracted here; the key is a root so that this module is imported at all.
- The other extractions' types are imported only to keep names apart, as in
  `AesGcm.Wasm32.TypesExternal`.
-/
module
public import Aeneas
public import AesGcm.Types
public import AesGcm.X86.Types
public import AesGcm.Wasm32.Types
public import AesGcm.Armv7.Types
public import AesGcm.I686.Types
