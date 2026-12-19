/-
The types the x86_64 extraction leaves external. `check.sh` fails when the extraction needs any
other.

- ct-wipe's `Secret` has no `#[cfg]` that x86_64 and the host extraction tell apart, so inside the
  namespace `chacha20_poly1305.x86` its name resolves to the host extraction's definition
  (`Chacha20Poly1305.Types`).
-/
module
public import Aeneas
public import Chacha20Poly1305.Types
