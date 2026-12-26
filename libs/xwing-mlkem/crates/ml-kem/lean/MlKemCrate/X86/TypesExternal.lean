/-
The types the x86 extraction leaves external: keccak-kmac's hashers and sponges, which have no
`#[cfg]`, so both of keccak-kmac's extractions share them (`KeccakKmac.Types`), and ct-choice's
`Choice`. The names resolve to them inside the namespace `ml_kem.x86`.
-/
module
public import Aeneas
public import MlKemCrate.Types
