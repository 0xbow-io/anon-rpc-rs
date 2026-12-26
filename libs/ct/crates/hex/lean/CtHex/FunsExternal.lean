/-
The functions the extraction reaches and does not define. `check.sh` fails when it needs any
other. `ct_choice.barrier.hide` and `ct_choice.choice.Choice.from_zero` are ct-choice's own
extraction (`Ct.Funs`). The others are the standard library's, written by hand as Rust documents
them:

- `u32::wrapping_neg` is `0 - x` modulo 2^32.
- `str::from_utf8_unchecked` is undefined behavior unless its argument is valid UTF-8, so here it
  fails on any other argument: a theorem that a caller returns proves that it keeps the function's
  safety contract.
- `String::from_utf8` returns the string of valid UTF-8 and an error for anything else.
- `Result::unwrap_or_default` returns the value of an `Ok` and the type's default for an `Err`,
  and a `String`'s default is empty.
-/
module
public import Aeneas
public import CtHex.Types
public import Ct.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_fun "core::num::{u32}::wrapping_neg"]
def core.num.U32.wrapping_neg (x : Std.U32) : Result Std.U32 := ok ⟨ -x.bv ⟩

/-- A Rust slice's octets as Lean's byte array. -/
def ct_hex.octets (s : List Std.U8) : ByteArray :=
  ⟨(s.map fun b => UInt8.ofBitVec b.bv).toArray⟩

@[rust_fun "core::str::converts::from_utf8_unchecked"]
def core.str.converts.from_utf8_unchecked (s : Slice Std.U8) : Result Str :=
  if (ct_hex.octets s.val).validateUTF8 then ok s else fail .undef

@[rust_fun "alloc::string::{alloc::string::String}::from_utf8"]
def alloc.string.String.from_utf8 (v : alloc.vec.Vec Std.U8) :
    Result (core.result.Result String alloc.string.FromUtf8Error) :=
  if h : (ct_hex.octets v.val).validateUTF8 then
    ok (.Ok (.ofByteArray (ct_hex.octets v.val) (ByteArray.validateUTF8_eq_true_iff.mp h)))
  else ok (.Err {})

@[rust_fun "alloc::string::{core::default::Default<alloc::string::String>}::default"]
def alloc.string.String.Insts.CoreDefaultDefault.default : Result String := ok ""

@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_default"]
def core.result.Result.unwrap_or_default {T : Type _} {E : Type _}
    (inst : core.default.Default T) (r : core.result.Result T E) : Result T :=
  match r with
  | .Ok value => ok value
  | .Err _ => inst.default
