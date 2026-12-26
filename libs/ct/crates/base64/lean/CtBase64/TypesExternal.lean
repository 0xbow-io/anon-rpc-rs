/-
The types the extraction leaves external. `FromUtf8Error` is the error `String::from_utf8`
returns, which `encode` reaches only in an assertion's failing branch: its contents don't matter,
so it holds none.
-/
module
public import Aeneas
-- Only for its instance names. Aeneas's `discriminant` attribute names `Error`'s instance
-- `instDiscriminantErrorIsize` in the root namespace in every crate, and Lean picks a fresh name
-- when one exists. x509-verify's types come after ecc-p384's, ed25519's and ecc-p256's in that
-- chain, so this import lets a package import ct-base64's extraction beside any of them.
public import X509Verify.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `alloc::string::FromUtf8Error`. -/
@[rust_type "alloc::string::FromUtf8Error"]
structure alloc.string.FromUtf8Error where
