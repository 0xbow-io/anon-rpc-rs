/-
The functions the extraction reaches and does not define. `check.sh` fails when it needs any
other. The kernel's `in_register` (`src/kernel.rs`) returns its argument: on aarch64 it passes the
word through ct-choice's `barrier::hide`, an empty inline-assembly block that only hides the value
from the optimizer and that ct-choice's development (`libs/ct/lean`) models as the identity, and
elsewhere it returns the word itself. The others are the standard library's, written by hand as
Rust documents them:

- `str::as_bytes` returns the string's UTF-8 octets, which are what Aeneas's `Str` holds.
- `String::from_utf8` returns the string of valid UTF-8 and an error for anything else.
- `Result::unwrap_or_default` returns the value of an `Ok` and the type's default for an `Err`,
  and a `String`'s default is empty.
- `Vec::truncate` keeps the first `len` elements, all of them when `len` is at least the length.
-/
module
public import Aeneas
public import CtBase64.Types
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_fun "ct_base64::kernel::in_register"]
def ct_base64.kernel.in_register (x : Std.U16) : Result Std.U16 := ok x

@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) := ok s

/-- A Rust slice's octets as Lean's byte array. -/
def ct_base64.octets (s : List Std.U8) : ByteArray :=
  ⟨(s.map fun b => UInt8.ofBitVec b.bv).toArray⟩

@[rust_fun "alloc::string::{alloc::string::String}::from_utf8"]
def alloc.string.String.from_utf8 (v : alloc.vec.Vec Std.U8) :
    Result (core.result.Result String alloc.string.FromUtf8Error) :=
  if h : (ct_base64.octets v.val).validateUTF8 then
    ok (.Ok (.ofByteArray (ct_base64.octets v.val) (ByteArray.validateUTF8_eq_true_iff.mp h)))
  else ok (.Err {})

@[rust_fun "alloc::string::{core::default::Default<alloc::string::String>}::default"]
def alloc.string.String.Insts.CoreDefaultDefault.default : Result String := ok ""

@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_default"]
def core.result.Result.unwrap_or_default {T : Type _} {E : Type _}
    (inst : core.default.Default T) (r : core.result.Result T E) : Result T :=
  match r with
  | .Ok value => ok value
  | .Err _ => inst.default

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::truncate"]
def alloc.vec.Vec.truncate {T : Type _} (A : Type _) (v : alloc.vec.Vec T) (len : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  ok (.from (v.val.take len.val) (by have := v.property; simp only [List.length_take]; omega))
