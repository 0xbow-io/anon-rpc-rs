/-
The types the i686 extraction leaves external. ecc-25519's `EdwardsPoint` is that crate's
i686 extraction's (`Ecc25519.I686.Types`), bound here under the name the code uses.
`scalar::Order` has no `#[cfg]`, so both extractions share it. ecc-field's DIT guard on a target
without DIT is the unit type, as the host's is.
-/
module
public import Aeneas
public import Ed25519.Types
public import Ecc25519.I686.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace ed25519.i686

@[reducible] def ecc_25519.edwards.EdwardsPoint := _root_.ecc_25519.i686.edwards.EdwardsPoint

/-- In this crate's namespace, as each curve crate's extraction defines the same name. -/
@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit

end ed25519.i686
