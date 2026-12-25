/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other. Each is what the Rust standard library documents.

- `ct_hex::nibble` is ct-hex's own extraction (`CtHex.Funs`), proved there to be the value of a
  hex digit of either case (`ct_hex.nibble_spec`); this file defines none of it.
- The integer conversions `TryFrom` are the library's: `Ok` exactly when the value fits.
- `<[T]>::first` is the first element, `None` for an empty slice.
- `u8::is_ascii_alphanumeric` holds of `0-9`, `A-Z` and `a-z`; `u8::is_ascii_graphic` of 0x21 to
  0x7E; `u8::to_ascii_lowercase` maps `A-Z` to `a-z` and keeps every other byte, and
  `<[u8]>::make_ascii_lowercase` does it to each byte in place.
- `Option::unwrap_or_default` is the value or the type's default, `Option<&T>::copied` the same
  option, and the `?` operator on an `Option` (`Try::branch`, `FromResidual`) goes on with the
  value or returns `None`.
- `<&[T]>::default` is the empty slice, `str::as_bytes` the string's bytes (Aeneas's `Str` is its
  bytes) and `str::is_empty` whether it has none.
-/
module
public import Aeneas
public import Http1.Types
public import CtHex.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace http1

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.head?

/-- `usize::try_from(u64)`: `Ok` where the value fits the target's `usize`. -/
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

/-- `usize::try_from(u32)`: `Ok` where the value fits the target's `usize`. -/
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

/-- `u64::try_from(usize)`: `Ok` where the value fits. -/
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 x

@[rust_fun "core::num::{u8}::is_ascii_alphanumeric"]
def core.num.U8.is_ascii_alphanumeric (x : Std.U8) : Result Bool :=
  ok (decide ((48 ≤ x.val ∧ x.val ≤ 57) ∨ (65 ≤ x.val ∧ x.val ≤ 90) ∨ (97 ≤ x.val ∧ x.val ≤ 122)))

@[rust_fun "core::num::{u8}::is_ascii_graphic"]
def core.num.U8.is_ascii_graphic (x : Std.U8) : Result Bool :=
  ok (decide (33 ≤ x.val ∧ x.val ≤ 126))

@[rust_fun "core::num::{u8}::to_ascii_lowercase"]
def core.num.U8.to_ascii_lowercase (x : Std.U8) : Result Std.U8 :=
  if 65 ≤ x.val ∧ x.val ≤ 90 then x + 32#u8 else ok x

@[rust_fun "core::slice::ascii::{[u8]}::make_ascii_lowercase"]
def core.slice.ascii.SliceU8.make_ascii_lowercase (s : Slice Std.U8) : Result (Slice Std.U8) :=
  Slice.mapM core.num.U8.to_ascii_lowercase s

@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type _} (inst : core.default.Default T) :
    Option T → Result T
  | some x => ok x
  | none => inst.default

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  ok o

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _)
    (_ : Option Never) : Result (Option T) :=
  ok none

@[rust_fun "core::slice::{core::default::Default<&'0 [@T]>}::default"]
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (Slice.new T)

@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) := ok s

@[rust_fun "core::str::{str}::is_empty"]
def core.str.Str.is_empty (s : Str) : Result Bool := ok (decide (s.val = []))

end http1
