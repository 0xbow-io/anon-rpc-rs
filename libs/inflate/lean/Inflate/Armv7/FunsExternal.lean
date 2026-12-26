/-
The functions the Android's 32-bit ARM extraction leaves external. None has a `#[cfg]` on the target, so inside
the namespace `inflate_decoder.armv7` their names resolve to the host extraction's
(`Inflate.FunsExternal`). `check.sh` fails when the extraction needs any other.
-/
module
public import Aeneas
public import Inflate.Armv7.Types
public import Inflate.FunsExternal
