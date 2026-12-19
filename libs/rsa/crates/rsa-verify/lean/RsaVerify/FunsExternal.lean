/-
The functions the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- ecc-field's `Modulus::new_public` and `Modulus::pow_public` come from that crate's own
  extraction (`EccField.Funs`), where `ecc_field.new_public_spec` and `ecc_field.pow_public_spec`
  prove them a Montgomery form of any odd modulus and `base ^ exponent mod p`. Its constant is
  wrapped below as the computation the extraction expects.
- sha2-hmac's six hashers come from that crate's own extraction (`Sha2Hmac.Funs`), where
  `Sha2Hmac.C256` and `Sha2Hmac.C512` prove them equal to FIPS 180-4.
-/
module
public import Aeneas
public import RsaVerify.Types
public import EccField.Funs
public import Sha2Hmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rsa_verify

/-- ecc-field's constant, which the extraction reads as a computation because it sees only the
declaration. Inside `rsa_verify` the name shadows ecc-field's for the generated code. -/
def ecc_field.public.MAX_PUBLIC_LIMBS : Result Std.Usize :=
  ok _root_.ecc_field.public.MAX_PUBLIC_LIMBS

end rsa_verify
