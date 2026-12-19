/-
The types the extraction leaves external. Five come from the crates whose own extractions define
them under the same names, so their proofs apply here unchanged, and the sixth is ecc-field's DIT
guard, which `check.sh` leaves opaque.

- `ct_choice.choice.Choice`, `ecc_field.element.Fe` and `ecc_field.modulus.Modulus` are
  EccField's.
- `ecc_ecdsa.der.DerError` and `ecc_ecdsa.rfc6979.Nonces` are EccEcdsa's.
- `ecc_field::dit::Guard` holds whether to clear PSTATE.DIT when dropped. It sets a CPU timing
  mode with inline assembly and has no value a proof reads, so it is the unit type.
-/
module
public import Aeneas
public import EccEcdsa.Types
public import EccField.Types
-- Only for its instance names, as `Ed25519.TypesExternal` imports ecc-p384's: Lean picks a fresh
-- name for `instDiscriminantErrorIsize`, so a package can import the three extractions together.
public import Ed25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_p256

/-- In this crate's namespace, as ecc-p384's extraction defines the same name. -/
@[rust_type "ecc_field::dit::dit_state::Guard"]
def ecc_field.dit.dit_state.Guard : Type := Unit

end ecc_p256
