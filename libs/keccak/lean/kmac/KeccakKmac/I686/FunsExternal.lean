/-
The functions the i686 extraction leaves external: the portable permutation, the scalar node
rounds and the wipes. None has a `#[cfg]` on the target, so inside the namespace
`keccak_kmac.i686` their names resolve to the host extraction's definitions (`KeccakKmac.Funs` and
`KeccakKmac.FunsExternal`), which the host's proofs cover. `check.sh` fails when the extraction
needs any other.
-/
module
public import Aeneas
public import KeccakKmac.I686.Types
public import KeccakKmac.Funs
