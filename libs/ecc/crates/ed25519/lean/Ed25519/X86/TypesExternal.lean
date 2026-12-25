/-
The types the x86_64 extraction leaves external. ecc-25519 and ecc-field compile the host's code
on x86_64, so their names resolve to the host's types. ecc-field's DIT guard on a target without
DIT is the unit type, as the host's is.
-/
module
public import Aeneas
public import Ed25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace ed25519.x86

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit

end ed25519.x86
