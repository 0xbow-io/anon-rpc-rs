/-
The functions the i686 extraction leaves external: the wipes, the tag compare and
`as_flattened`. None has a `#[cfg]` on the target, so inside the namespace `sha2_hmac.i686` their
names resolve to the host extraction's external items (`Sha2Hmac.FunsExternal`). `check.sh` fails
when the extraction needs any other.
-/
module
public import Aeneas
public import Sha2Hmac.I686.Types
public import Sha2Hmac.FunsExternal
