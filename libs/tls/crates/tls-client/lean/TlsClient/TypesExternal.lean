/-
The types the extraction leaves opaque. `check.sh` fails when the extraction needs any other.

- `Arc<T>` is its referent. The client only reads through one, and Aeneas's `Box` is the same.
- `x509_verify::mtc::MtcCa` is the type of x509-verify's own extraction.
- `versions::dual::step::Step` holds a function pointer, which Aeneas doesn't translate, and is
  opaque, as its functions are in FunsExternal.lean.
- The DIT guard is opaque, as `Guard::set` is.

x509-verify's and rsa-verify's types come from their own extractions, so their proofs apply.
`check.sh` drops their second declarations from Types.lean.
-/
module
public import Aeneas
public import RsaVerify.Types
public import X509Verify.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace tls_client

@[rust_type "alloc::sync::Arc"]
abbrev alloc.sync.Arc (T : Type _) : Type _ := T

opaque ecc_field.dit.dit_state.Guard : Type

opaque versions.dual.step.Step (P : Type _) (V : Type _) (Clause0_Hash : Type _)
  (Clause0_RecordKey : Type _) (Clause0_Ecdh : Type _) (Clause0_Kem : Type _) : Type

end tls_client
