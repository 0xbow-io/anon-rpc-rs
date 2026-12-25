/-
The types the Android aarch64 extraction leaves external. `check.sh` fails when the extraction
needs any other.

- `Aes` is kept opaque with the `new` and `encrypt1` that `Aes128Enc` calls, so inside the
  namespace `aes_gcm.android` its name resolves to the host extraction's definition
  (`AesGcm.Types`), and `Aes128Enc` runs the host's proved code.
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
