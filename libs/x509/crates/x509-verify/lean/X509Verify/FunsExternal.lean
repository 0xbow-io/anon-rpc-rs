/-
The items the extraction reaches and Aeneas's library does not define. `check.sh` fails when the
extraction needs any other. `sha2_hmac::sha256::Sha256` and its functions are sha2-hmac's own
extraction, and `key_algorithm`, `signature_algorithm`, `signature_allowed` and `pkcs1v15_hash_of`
are rsa-verify's. The rest are written by hand.

As the Rust standard library documents them:

- `u8::try_from(u32)`, `u64::try_from(u128)` and `usize::try_from(u64)` succeed exactly when the
  value fits.
- `u64::checked_next_power_of_two` is the least power of two at or above the value, `None` when it
  doesn't fit.
- `u8::is_ascii_digit` is `0x30..=0x39`; `u8::is_ascii_alphanumeric` adds `0x41..=0x5a` and
  `0x61..=0x7a`.
- `usize::saturating_mul` is the product, or `usize::MAX` when the product doesn't fit.
- `RangeInclusive::contains` is `start <= item` and `item <= end`, or `item < end` once the range
  is exhausted (`RangeBounds::contains` with `end_bound`).
- `Result::is_ok_and` is `false` for `Err` and the predicate on the value for `Ok`.
- `Result::ok` is the value of `Ok`, and `None` for `Err`.
- `<[u8]>::is_ascii` is whether every octet is below `0x80`.
- `<[T]>::split_first` is the first element and the rest, `None` for an empty slice; `<[T]>::last`
  is the last element, `None` for an empty slice.
- `?` on an `Option` continues with the value of `Some` and returns `None` from `None`
  (`Try::branch` and `FromResidual::from_residual` for `Option`).
-/
module
public import Aeneas
public import X509Verify.Types
public import Sha2Hmac.Funs
public import RsaVerify.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
open x509_verify

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, u32, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : Std.U32) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun "core::num::{u8}::is_ascii_digit"]
def core.num.U8.is_ascii_digit (b : Std.U8) : Result Bool :=
  ok (decide (0x30 ≤ b.val ∧ b.val ≤ 0x39))

@[rust_fun "core::num::{u8}::is_ascii_alphanumeric"]
def core.num.U8.is_ascii_alphanumeric (b : Std.U8) : Result Bool :=
  ok (decide ((0x30 ≤ b.val ∧ b.val ≤ 0x39) ∨ (0x41 ≤ b.val ∧ b.val ≤ 0x5a) ∨
    (0x61 ≤ b.val ∧ b.val ≤ 0x7a)))

@[rust_fun "core::num::{usize}::saturating_mul"]
def core.num.Usize.saturating_mul (x y : Std.Usize) : Result Std.Usize :=
  ok ⟨BitVec.ofNat _ (Min.min Usize.max (x.val * y.val))⟩

@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains {Idx : Type _} {U : Type _}
    (_ : core.cmp.PartialOrd Idx Idx) (startLe : core.cmp.PartialOrd Idx U)
    (itemLe : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U) :
    Result Bool := do
  let lower ← startLe.le r.start item
  if lower then
    if r.exhausted then itemLe.lt item r.«end» else itemLe.le item r.«end»
  else ok false

@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_ok_and"]
def core.result.Result.is_ok_and {T : Type _} {E : Type _} {F : Type _}
    (fnOnce : core.ops.function.FnOnce F T Bool) (r : core.result.Result T E) (f : F) :
    Result Bool :=
  match r with
  | .Ok t => fnOnce.call_once f t
  | .Err _ => ok false

@[rust_fun "core::slice::{[@T]}::split_first"]
def core.slice.Slice.split_first {T : Type _} (s : Slice T) : Result (Option (T × Slice T)) :=
  match h : s.val with
  | [] => ok none
  | x :: rest => ok (some (x, Slice.from rest (by have := s.property; simp [h] at this; omega)))

@[rust_fun "core::slice::{[@T]}::last"]
def core.slice.Slice.last {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.getLast?

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some v => ok (.Continue v)
  | none => ok (.Break none)

@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _) :
    Option Never → Result (Option T)
  | _ => ok none

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u64, u128, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from (i : Std.U128) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize i

@[rust_fun "core::num::{u64}::checked_next_power_of_two"]
def core.num.U64.checked_next_power_of_two (x : Std.U64) : Result (Option Std.U64) :=
  if x.val.nextPowerOfTwo ≤ U64.max then ok (some ⟨BitVec.ofNat _ x.val.nextPowerOfTwo⟩)
  else ok none

@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T : Type _} {E : Type _} :
    core.result.Result T E → Result (Option T)
  | .Ok v => .ok (some v)
  | .Err _ => .ok none

@[rust_fun "core::slice::ascii::{[u8]}::is_ascii"]
def core.slice.ascii.SliceU8.is_ascii (s : Slice Std.U8) : Result Bool :=
  ok (decide (∀ b ∈ s.val, b.val < 0x80))
