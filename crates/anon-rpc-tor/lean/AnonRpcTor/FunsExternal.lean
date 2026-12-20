/-
The items the extraction reaches and Aeneas's library does not define, written by hand from the
Rust documentation. `check.sh` fails when the extraction needs any other.
- `u32` and `usize` to `u16` conversions are Aeneas's `tryFromUScalar`: `Ok` of the value when it
  fits, `Err` otherwise.
- `split_at_checked` is `split_at` when the index is at most the length, and `None` past it.
- `split_first_chunk::<N>` is the first `N` elements as an array and the rest, or `None` when the
  slice is shorter.
- `mem::take` returns the value and leaves the type's default; a slice's default is empty.
- `<[T]>::first` is the first element, or `None` for an empty slice, and `Option<&T>::copied`
  copies the element out; a shared reference is the value in the extraction.
- `Drbg::fill_padding` overwrites all of `out` with the generator's next padding octets and
  advances the generator. Which octets those are is `rng.Drbg.paddingStream`, kept opaque: the
  Rust takes them from AES-CTR or SHAKE256, and a proof about a caller may use only that the
  slice keeps its length.
-/
module
public import Aeneas
public import AnonRpcTor.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace anon_rpc_tor
set_option linter.dupNamespace false

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u16, u32, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : Std.U32) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u16, usize, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

@[rust_fun "core::slice::{[@T]}::split_at_checked"]
def core.slice.Slice.split_at_checked {T : Type _} (s : Slice T) (n : Std.Usize) :
    Result (Option ((Slice T) × (Slice T))) :=
  if n.val ≤ s.length then do
    let p ← core.slice.Slice.split_at s n
    ok (some p)
  else ok none

@[rust_fun "core::slice::{[@T]}::split_first_chunk"]
def core.slice.Slice.split_first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option ((Array T N) × (Slice T))) :=
  if h : N.val ≤ s.length then
    ok (some (Array.make N (s.val.take N.val) (by simp only [List.length_take]; scalar_tac),
      .from (s.val.drop N.val) (by scalar_tac)))
  else ok none

@[rust_fun "core::slice::{core::default::Default<&'0 [@T]>}::default"]
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (Slice.new T)

@[rust_fun "core::mem::take"]
def core.mem.take {T : Type _} (defaultDefaultInst : core.default.Default T) (x : T) :
    Result (T × T) := do
  let d ← defaultDefaultInst.default
  ok (x, d)

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.head?

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  ok o

/-- The `n` padding octets the generator gives next, and the generator after them. -/
opaque rng.Drbg.paddingStream : rng.Drbg → (n : Nat) →
    { l : List Std.U8 // l.length = n } × rng.Drbg :=
  fun g n => (⟨List.replicate n 0#u8, List.length_replicate⟩, g)

def rng.Drbg.fill_padding (self : rng.Drbg) (out : Slice Std.U8) :
    Result (rng.Drbg × Slice Std.U8) :=
  let (p, g) := rng.Drbg.paddingStream self out.length
  ok (g, Slice.from p.val (by rw [p.property]; exact out.property))

end anon_rpc_tor
