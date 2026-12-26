/-
The functions the x86_64 extraction leaves external: `as_chunks` and `from_ref`. Neither has a
`#[cfg]` on the target, so inside the namespace `sha1.x86` their names resolve to the host
extraction's (`Sha1.FunsExternal`). `check.sh` fails when the extraction needs any other.
-/
module
public import Aeneas
public import Sha1.X86.Types
public import Sha1.FunsExternal
