/-
The functions the 32-bit ARM extraction leaves external: the portable permutation, the scalar node
rounds and the wipes. None has a `#[cfg]` on the target, so inside the namespace
`keccak_kmac.armv7` their names resolve to the host extraction's definitions (`KeccakKmac.Funs` and
`KeccakKmac.FunsExternal`), which the host's proofs cover. `check.sh` fails when the extraction
needs any other.
-/
module
public import Aeneas
public import KeccakKmac.Armv7.Types
public import KeccakKmac.Funs
