/-
The external types the onion group's functions reach:
- `ct_base64::Error` is ct-base64's error, `InvalidEncoding` or `InvalidLength`. Its proved
  extraction (`CtBase64.Types`) can't be imported beside `EccP384.Types`: both declare the root
  instance `instDiscriminantErrorIsize`.
- `ecc_25519::edwards::EdwardsPoint` is curve25519's own (`Ecc25519.Types`): the extended
  coordinates `x`, `y`, `z`, `t` as field elements.
-/
module
public import Aeneas
public import Ct.Types
public import Ecc25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

end anon_rpc_tor
