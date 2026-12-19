/-
The types the extraction leaves external. ecc-25519's (`EdwardsPoint`, `FieldElement` and the
field's `Sum`) and ct-choice's `Choice` are the ones their own extractions define under the same
names (`Ecc25519.Types`, `EccField.Types`), so their proofs apply here unchanged. The last is
ecc-field's DIT guard, which `check.sh` leaves opaque: it sets a CPU timing mode with inline
assembly and has no value a proof reads, so it is the unit type.
-/
module
public import Aeneas
public import Ecc25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace x25519

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::dit_state::Guard"]
def ecc_field.dit.dit_state.Guard : Type := Unit

end x25519
