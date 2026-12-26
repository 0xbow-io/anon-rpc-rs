/-
The functions the Android's i686 extraction leaves external. None has a `#[cfg]` on the target, so inside
the namespace `inflate_decoder.i686` their names resolve to the host extraction's
(`Inflate.FunsExternal`). `check.sh` fails when the extraction needs any other.
-/
module
public import Aeneas
public import Inflate.I686.Types
public import Inflate.FunsExternal
