/-
The functions the 32-bit ARM extraction leaves external: `as_chunks` and `from_ref`. Neither has a
`#[cfg]` on the target, so inside the namespace `sha1.armv7` their names resolve to the host
extraction's (`Sha1.FunsExternal`). `check.sh` fails when the extraction needs any other.
-/
module
public import Aeneas
public import Sha1.Armv7.Types
public import Sha1.FunsExternal
