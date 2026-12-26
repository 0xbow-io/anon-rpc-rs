/-
The functions the x86_64 extraction leaves external. None has a `#[cfg]` on the target, so inside
the namespace `inflate_decoder.x86` their names resolve to the host extraction's
(`Inflate.FunsExternal`). `check.sh` fails when the extraction needs any other.
-/
module
public import Aeneas
public import Inflate.X86.Types
public import Inflate.FunsExternal
