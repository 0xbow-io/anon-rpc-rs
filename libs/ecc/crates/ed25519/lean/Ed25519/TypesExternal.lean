/-
The types the extraction leaves external. ecc-25519's (`EdwardsPoint` and `scalar::Order`),
ecc-field's (`Fe`, `Modulus` and ct-choice's `Choice`) and sha2-hmac's `Sha512` are the ones their
own extractions define under the same names (`Ecc25519.Types`, `EccField.Types`,
`Sha2Hmac.Types`), so their proofs apply here unchanged. The last is ecc-field's DIT guard, which
`check.sh` leaves opaque: it sets a CPU timing mode with inline assembly and has no value a proof
reads, so it is the unit type.
-/
module
public import Aeneas
public import Ecc25519.Types
public import Sha2Hmac.Types
-- Only for its instance names. Aeneas's `discriminant` attribute names `Error`'s instance
-- `instDiscriminantErrorIsize` in the root namespace in every crate, and Lean picks a fresh name
-- when one exists, so this import keeps ed25519's distinct from ecc-p384's and lets a package
-- import both extractions.
public import EccP384.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ed25519

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::dit_state::Guard"]
def ecc_field.dit.dit_state.Guard : Type := Unit

end ed25519
