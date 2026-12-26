/-
The functions the extraction reaches and does not define. `check.sh` fails when it needs any
other. The `ct_choice` ones are ct-choice's own extraction (`Ct.Funs`), which keeps
`barrier::hide`, the empty inline-assembly block every mask passes through, opaque and defines
it as the identity. `u64::wrapping_neg` is `0 - x` modulo `2^64`, as Rust documents it, written
by hand.
-/
module
public import Aeneas
public import EccField.Types
public import Ct.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
open ecc_field

@[rust_fun "core::num::{u64}::wrapping_neg"]
def core.num.U64.wrapping_neg (x : Std.U64) : Result Std.U64 :=
  ok (core.num.U64.wrapping_sub 0#u64 x)
