/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- `ct_hex::nibble` is ct-hex's own extraction (`CtHex.Funs`), proved there to be the value of a
  hex digit of either case (`ct_hex.nibble_spec`); this file defines none of it.
- The integer conversions `TryFrom` are the library's: `Ok` exactly when the value fits.
- `<[T]>::first` is the first element, `None` for an empty slice.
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

/-- `u64::try_from(usize)`: `Ok` where the value fits. -/
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 x

end http1
