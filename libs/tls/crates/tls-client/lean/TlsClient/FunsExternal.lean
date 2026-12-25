/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- `usize` to `u8` and `u16` conversions are Aeneas's `tryFromUScalar`, as it defines `usize` to
  `u32`: `Ok` of the value when it fits, `Err` otherwise.
- `<[T] as PartialEq<[U; N]>>::eq`, and the same through a shared borrow, is the element type's
  `eq` over equal lengths: false when the lengths differ, else every pair equal.
- `<Option<T> as Clone>::clone` clones the element of a `Some`.
- `<Option<T> as PartialEq>::eq` is true for two `None`s, the element's `eq` for two `Some`s, and
  false otherwise. `<bool as PartialEq>::ne` is exclusive or.
- `AsRef` through a shared borrow is the referent's `as_ref`, and a slice's `as_ref` is itself.
- `RangeInclusive::contains` is `start <= x && x <= end` through the bounds' `PartialOrd`.
- `Option`'s `?` continues with the value and breaks with `None`. `Option::as_ref` keeps the
  option, since a borrow of a value is the value here. `Result::is_err` is true for `Err`.
- `Vec::truncate` keeps the first `n` elements, or all of a shorter vector; `clear` keeps none.
- `drop_front` is the crate's `Vec::drain(..n)`: the elements from `n` on, and a panic past the
  end.
- `octets` is the borrowed slice of `Borrowed` and the vector's slice of `Owned`.
- `panic_bounds_check` panics.
- `Arc`'s `deref` is its referent.
- x509-verify's functions are its own extraction's. Its `Name` derives `Clone`, which copies it.
- The wipes write zeros through `ct-wipe`, whose volatile stores, compiler fence and assembly
  barrier keep the stores in the compiled code: each is the zeros it writes.
- `bool::then_some` is `Some` of the value when true and `None` otherwise.
- `ecc_field::dit::Guard::set` sets PSTATE.DIT on aarch64 CPUs that have it, and the guard's
  drop restores the caller's mode. Aeneas leaves the drop out. The guard and `set` are opaque, so
  a theorem over a call that holds one takes only that `set` returns.
- `versions::dual`, the client that offers TLS 1.3 and TLS 1.2 and runs whichever the server
  picks, is outside the extraction. Its type and functions are opaque: no theorem assumes anything
  of them, so the theorems about `versions::Client` cover the client that `new` returns, which
  never reaches them.
- `ct_equal` is `a.ct_eq(b).to_bool()` with ct-choice's `CtEq` for `[u8]`, written with that
  crate's own extraction (`Ct.Funs`), so ct-choice's theorems prove it.
-/
module
public import Aeneas
public import TlsClient.Types
public import X509Verify.Funs
public import Ct.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

-- In this crate's namespace, because the AEAD crates' and ml-kem's extractions define some of the
-- same names and tls-client-floor's package imports them all.
namespace tls_client
set_option linter.dupNamespace false

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u16, usize, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u8, usize, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

/-- Every pair of a list equal under `eq`, or the first failure. -/
def pairwiseEq {T U : Type _} (eq : T → U → Result Bool) : List T → List U → Result Bool
  | [], [] => ok true
  | x :: xs, y :: ys => do
    let e ← eq x y
    if e then pairwiseEq eq xs ys else ok false
  | _, _ => ok false

@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::eq"]
def Slice.Insts.CoreCmpPartialEqArray.eq {T : Type _} {U : Type _} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  pairwiseEq cmpPartialEqInst.eq s.val a.val

@[rust_fun
  "core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::eq"]
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq {T : Type _} {U : Type _} {N : Std.Usize}
    (cmpPartialEqInst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  pairwiseEq cmpPartialEqInst.eq s.val a.val

@[rust_fun "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone {T : Type _}
    (cloneCloneInst : core.clone.Clone T) : Option T → Result (Option T)
  | none => ok none
  | some x => do
    let y ← cloneCloneInst.clone x
    ok (some y)

@[rust_fun "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | none, none => ok true
  | some x, some y => cmpPartialEqInst.eq x y
  | _, _ => ok false

@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains {Idx : Type _} {U : Type _}
    (_cmpPartialOrdInst : core.cmp.PartialOrd Idx Idx) (cmpPartialOrdInst1 : core.cmp.PartialOrd Idx U)
    (cmpPartialOrdInst2 : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx)
    (x : U) : Result Bool := do
  let lower ← cmpPartialOrdInst1.le r.start x
  if lower then cmpPartialOrdInst2.le x r.«end» else ok false

@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<bool, bool>}::ne"]
def Bool.Insts.CoreCmpPartialEqBool.ne (a b : Bool) : Result Bool := ok (a != b)

@[rust_fun "core::convert::{core::convert::AsRef<&'0 @T, @U>}::as_ref"]
def Shared0T.Insts.CoreConvertAsRef.as_ref {T : Type _} {U : Type _}
    (AsRefInst : core.convert.AsRef T U) (x : T) : Result U :=
  AsRefInst.as_ref x

@[rust_fun "core::convert::{core::convert::AsRef<[@T], [@T]>}::as_ref"]
def Slice.Insts.CoreConvertAsRefSlice.as_ref {T : Type _} (s : Slice T) : Result (Slice T) := ok s

@[rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type _} (o : Option T) : Result (Option T) := ok o

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _)
    (_ : Option Never) : Result (Option T) :=
  ok none

@[rust_fun "core::panicking::panic_bounds_check"]
def core.panicking.panic_bounds_check (_ _ : Std.Usize) : Result Never := fail .arrayOutOfBounds

@[rust_fun "core::result::{core::result::Result<@T, @E>}::is_err"]
def core.result.Result.is_err {T : Type _} {E : Type _} : core.result.Result T E → Result Bool
  | .Ok _ => ok false
  | .Err _ => ok true

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::truncate"]
def alloc.vec.Vec.truncate {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (n : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  ok (.from (v.val.take n.val) (by have := v.property; simp only [List.length_take]; omega))

/-- `Vec::reserve_exact`: capacity isn't modeled, so the vector is unchanged. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::reserve_exact"]
def alloc.vec.Vec.reserve_exact {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (_ : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  ok v

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::clear"]
def alloc.vec.Vec.clear {T : Type _} (_A : Type _) (_ : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- The octets of either variant. -/
@[rust_fun "tls_client::roots::octets"]
def roots.octets (o : roots.Octets) : Result (Slice Std.U8) :=
  match o with
  | .Borrowed s => ok s
  | .Owned v => ok (alloc.vec.Vec.deref v)

/-- `Vec::drain(..n)`, dropped at once. -/
@[rust_fun "tls_client::connection::drop_front"]
def connection.drop_front (v : alloc.vec.Vec Std.U8) (n : Std.Usize) :
    Result (alloc.vec.Vec Std.U8) :=
  if n.val ≤ v.val.length then
    ok (.from (v.val.drop n.val) (by have := v.property; simp only [List.length_drop]; omega))
  else fail .panic

@[rust_fun "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref {T : Type _} (_ : Type _)
    (a : alloc.sync.Arc T) : Result T := ok a


/-- The derived clone of a pair of borrows. -/
def x509_verify.cert.Name.Insts.CoreCloneClone.clone (n : x509_verify.cert.Name) :
    Result x509_verify.cert.Name := ok n

/-- A `CtEq` implementation from its `ct_difference`, with the trait's provided `ct_eq` and
`ct_ne`. -/
def ctEqOf {T : Type _} (d : T → T → Result Std.U64) : ct_choice.traits.CtEq T where
  ct_difference := d
  ct_eq a b := d a b >>= ct_choice.choice.Choice.from_zero
  ct_ne a b := d a b >>= ct_choice.choice.Choice.from_nonzero

@[rust_fun "tls_client::schedule::ct_equal"]
def schedule.ct_equal (a b : Slice Std.U8) : Result Bool := do
  let c ← ct_choice.traits.CtEq.ct_eq.default
    (ctEqOf (ct_choice.Slice.Insts.Ct_choiceTraitsCtEq.ct_difference
      (ctEqOf ct_choice.U8.Insts.Ct_choiceTraitsCtEq.ct_difference))) a b
  ct_choice.choice.Choice.to_bool c

/-- A `Plain` value's wipe stores `T::default()`, which ct-wipe's `Plain` integers define as zero. -/
@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

/-- An array's wipe wipes each element in order. -/
@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize} (WipeInst : ct_wipe.wipe.Wipe T)
    (a : Array T N) : Result (Array T N) := do
  let l ← (a.val.mapM WipeInst.wipe)
  if h : l.length = N.val then ok (Array.make N l h) else fail .panic


def core.bool.Bool.then_some {T : Type _} (b : Bool) (t : T) : Result (Option T) :=
  ok (if b then some t else none)

opaque ecc_field.dit.dit_state.Guard.set : Result ecc_field.dit.dit_state.Guard

opaque versions.dual.Dual.new
  {P : Type _} {V : Type _} {Clause0_Clause0_Hash : Type _}
  {Clause0_Clause0_RecordKey : Type _} {Clause0_Clause0_Ecdh : Type _}
  {Clause0_Clause0_Kem : Type _} {Clause1_Clause0_Hash : Type _}
  {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh : Type _}
  {Clause1_Clause0_Kem : Type _} (prfPrfProviderInst : prf.PrfProvider P
  Clause0_Clause0_Hash Clause0_Clause0_RecordKey Clause0_Clause0_Ecdh
  Clause0_Clause0_Kem) (verifyAuthenticatorInst : verify.Authenticator V P
  Clause1_Clause0_Hash Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh
  Clause1_Clause0_Kem) :
  P → client.Config V → client.ServerName → Option group.NamedGroup →
    Result (core.result.Result (versions.dual.Dual P V Clause0_Clause0_Hash
    Clause0_Clause0_RecordKey Clause0_Clause0_Ecdh Clause0_Clause0_Kem)
    error.Error)

opaque versions.dual.Dual.input
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Slice Std.U8 → Result ((core.result.Result Std.Usize
    error.Error) × (versions.dual.Dual P V Clause0_Hash Clause0_RecordKey
    Clause0_Ecdh Clause0_Kem))

opaque versions.dual.Dual.output
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (Slice Std.U8)

opaque versions.dual.Dual.consume_output
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Std.Usize → Result (versions.dual.Dual P V Clause0_Hash
    Clause0_RecordKey Clause0_Ecdh Clause0_Kem)

opaque versions.dual.Dual.status
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result client.Status

opaque versions.dual.Dual.peer_closed
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result Bool

opaque versions.dual.Dual.has_plaintext
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result Bool

opaque versions.dual.Dual.error
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (Option error.Error)

opaque versions.dual.Dual.version
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (Option Std.U16)

opaque versions.dual.Dual.negotiated_group
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (Option group.NamedGroup)

opaque versions.dual.Dual.cipher_suite
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (Option suite.CipherSuite)

opaque versions.dual.Dual.suite_code
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (Option Std.U16)

opaque versions.dual.Dual.alpn_protocol
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (Option (Slice Std.U8))

opaque versions.dual.Dual.export
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result
    ((core.result.Result Unit error.Error) × (Slice Std.U8))

opaque versions.dual.Dual.read
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Slice Std.U8 → Result ((core.result.Result Std.Usize
    error.Error) × (versions.dual.Dual P V Clause0_Hash Clause0_RecordKey
    Clause0_Ecdh Clause0_Kem) × (Slice Std.U8))

opaque versions.dual.Dual.write
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Slice Std.U8 → Result ((core.result.Result Std.Usize
    error.Error) × (versions.dual.Dual P V Clause0_Hash Clause0_RecordKey
    Clause0_Ecdh Clause0_Kem))

opaque versions.dual.Dual.release_buffers
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (versions.dual.Dual P V Clause0_Hash
    Clause0_RecordKey Clause0_Ecdh Clause0_Kem)

opaque versions.dual.Dual.close
  {P : Type _} {V : Type _} {Clause0_Hash : Type _} {Clause0_RecordKey :
  Type _} {Clause0_Ecdh : Type _} {Clause0_Kem : Type _} {Clause1_Clause0_Hash
  : Type _} {Clause1_Clause0_RecordKey : Type _} {Clause1_Clause0_Ecdh :
  Type _} {Clause1_Clause0_Kem : Type _} (providerProviderInst :
  provider.Provider P Clause0_Hash Clause0_RecordKey Clause0_Ecdh Clause0_Kem)
  (verifyAuthenticatorInst : verify.Authenticator V P Clause1_Clause0_Hash
  Clause1_Clause0_RecordKey Clause1_Clause0_Ecdh Clause1_Clause0_Kem) :
  versions.dual.Dual P V Clause0_Hash Clause0_RecordKey Clause0_Ecdh
    Clause0_Kem → Result (versions.dual.Dual P V Clause0_Hash
    Clause0_RecordKey Clause0_Ecdh Clause0_Kem)

end tls_client
