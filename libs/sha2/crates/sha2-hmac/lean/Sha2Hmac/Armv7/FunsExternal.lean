/-
The functions the 32-bit ARM extraction leaves external: the wipes, the tag compare,
`as_flattened` and `black_box`. None has a `#[cfg]` on the target, so inside the namespace
`sha2_hmac.armv7` their names resolve to the host extraction's external items
(`Sha2Hmac.FunsExternal`). `check.sh` fails when the extraction needs any other.
-/
module
public import Aeneas
public import Sha2Hmac.Armv7.Types
public import Sha2Hmac.FunsExternal
