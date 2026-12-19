/-
The types the extraction leaves external. Three come from ecc-field, whose own extraction defines
them under the same names, so its proofs apply here unchanged, and the fourth is ecc-field's DIT
guard, which `check.sh` leaves opaque.

- `ct_choice.choice.Choice`, `ecc_field.element.Fe` and `ecc_field.modulus.Modulus` are
  EccField's.
- `ecc_field::dit::Guard` holds whether to clear PSTATE.DIT when dropped. It sets a CPU timing
  mode with inline assembly and has no value a proof reads, so it is the unit type.
-/
module
public import Aeneas
public import EccField.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_25519

/-- In this crate's namespace, as ecc-p384's extraction defines the same name. -/
@[rust_type "ecc_field::dit::dit_state::Guard"]
def ecc_field.dit.dit_state.Guard : Type := Unit

end ecc_25519
