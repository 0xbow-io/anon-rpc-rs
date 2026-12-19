/-
The types the extraction leaves external: three come from ecc-field and one from ecc-ecdsa, whose
own extractions (`EccField.Types`, `EccEcdsa.Types`) define them under the same names, and the
fifth is ecc-field's DIT guard, which `check.sh` leaves opaque.

- `ct_choice.choice.Choice`, `ecc_field.element.Fe` and `ecc_field.modulus.Modulus` are
  EccField's, so the field proofs of `EccField.Proofs` apply to this crate's elements unchanged.
- `ecc_ecdsa.der.DerError` is EccEcdsa's, so the proofs of its DER decoder apply to this crate.
- `ecc_field::dit::Guard` holds whether to clear PSTATE.DIT when dropped. It sets a CPU timing
  mode with inline assembly and has no value a proof reads, so it is the unit type.
-/
module
public import Aeneas
public import EccEcdsa.Types
public import EccField.Types
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_type "ecc_field::dit::dit_state::Guard"]
def ecc_field.dit.dit_state.Guard : Type := Unit
