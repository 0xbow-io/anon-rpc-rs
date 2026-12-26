/-
The types the 32-bit ARM extraction leaves external: sha2-hmac's hashers, which have no `#[cfg]`, so
they are the host extraction's (`Sha2Hmac.Types`), and the host's declarations of the types both
extractions share (`Armv7_HOST_TYPES` in `check.sh`).
-/
module
public import Aeneas
public import RsaVerify.Types
