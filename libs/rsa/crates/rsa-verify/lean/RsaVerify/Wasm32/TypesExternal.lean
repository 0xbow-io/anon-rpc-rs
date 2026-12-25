/-
The types the wasm32 `simd128` extraction leaves external: sha2-hmac's hashers, which have no
`#[cfg]`, so they are the host extraction's (`Sha2Hmac.Types`), and the host's declarations of the
types both extractions share (`Wasm32_HOST_TYPES` in `check.sh`).
-/
module
public import Aeneas
public import RsaVerify.Types
