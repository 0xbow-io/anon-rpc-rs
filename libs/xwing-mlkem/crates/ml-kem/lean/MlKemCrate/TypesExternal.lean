/-
The types the extraction leaves external are the types of the libraries that define them:
ct-choice's `Choice` and keccak-kmac's hash and sponge states come from those crates' own
extractions (`Ct.Types`, `KeccakKmac.Types`), so their proofs apply to this crate's values
unchanged.
-/
module
public import Aeneas
public import Ct.Types
public import KeccakKmac.Types
@[expose] public section
open Aeneas Aeneas.Std Result
