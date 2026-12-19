/-
The types the extraction leaves external are the types of the libraries that define them:
ml-kem's keys, shared secret and error, ecc-p384's field element, scalar field and error, and
keccak-kmac's SHA3-256 state come from those crates' own extractions (`MlKemCrate.Types`,
`EccField.Types`, `EccP384.Types`, `KeccakKmac.Types`), so their proofs apply to this crate's
values unchanged.
-/
module
public import Aeneas
public import MlKemCrate.Types
public import EccField.Types
public import EccP384.Types
public import KeccakKmac.Types
@[expose] public section
open Aeneas Aeneas.Std Result
