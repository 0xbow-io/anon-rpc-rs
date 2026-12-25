/-
The types the Android i686 extraction leaves external. `check.sh` fails when the extraction
needs any other.

- `Limbs26` and ct-wipe's `Secret` have no `#[cfg]` that the extractions tell apart, so inside
  the namespace `chacha20_poly1305.i686` the names resolve to the host extraction's definitions
  (`Chacha20Poly1305.Types`).
- The other extractions' types are imported only to keep names apart: Aeneas numbers the
  instances it generates in the root namespace by what is already imported.
-/
module
public import Aeneas
public import Chacha20Poly1305.Types
public import Chacha20Poly1305.X86.Types
public import Chacha20Poly1305.Wasm32.Types
public import Chacha20Poly1305.Armv7.Types
