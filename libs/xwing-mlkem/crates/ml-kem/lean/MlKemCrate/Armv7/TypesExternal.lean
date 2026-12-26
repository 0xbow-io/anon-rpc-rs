/-
The types the armv7 extraction leaves external: keccak-kmac's hashers and sponges, which have no
`#[cfg]`, so both of keccak-kmac's extractions share them (`KeccakKmac.Types`), and ct-choice's
`Choice`. The names resolve to them inside the namespace `ml_kem.armv7`.
-/
module
public import Aeneas
public import MlKemCrate.Types
