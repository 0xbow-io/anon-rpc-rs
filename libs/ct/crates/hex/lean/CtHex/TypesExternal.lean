/-
The types the extraction leaves external. `ct_choice.choice.Choice` is the one ct-choice's own
extraction declares (`Ct.Types`), so ct-choice's theorems apply to it. `FromUtf8Error` is the
error `String::from_utf8` returns, which `encode` reaches only in an assertion's failing branch:
its contents don't matter, so it holds none.
-/
module
public import Aeneas
public import Ct.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `alloc::string::FromUtf8Error`. -/
@[rust_type "alloc::string::FromUtf8Error"]
structure alloc.string.FromUtf8Error where
