/-
The types the extraction leaves opaque. `check.sh` fails when the extraction needs any other.

- `sha2_hmac::sha256::Sha256` is the type of sha2-hmac's own extraction, so its proofs apply.

rsa-verify's types come from its own extraction. `check.sh` drops their second declarations from
Types.lean.
-/
module
public import Aeneas
public import Sha2Hmac.Types
public import RsaVerify.Types
-- Only for its instance names. Aeneas's `discriminant` attribute names `Error`'s instance
-- `instDiscriminantErrorIsize` in the root namespace in every crate, and Lean picks a fresh name
-- when one exists, so this import keeps x509-verify's distinct from ecc-p256's, ecc-25519's and
-- ecc-p384's.
public import EccP256.Types
