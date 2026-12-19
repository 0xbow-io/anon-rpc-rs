/-
The types the extraction leaves external. `FromUtf8Error` is the error `String::from_utf8`
returns, which `encode` reaches only in an assertion's failing branch: its contents don't matter,
so it holds none.
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `alloc::string::FromUtf8Error`. -/
@[rust_type "alloc::string::FromUtf8Error"]
structure alloc.string.FromUtf8Error where
