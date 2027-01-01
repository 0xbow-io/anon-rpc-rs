/-
The items the extraction reaches and Aeneas's library does not define, written by hand from the
Rust documentation. `check.sh` fails when the extraction needs any other.
- `bool::then_some` is `Some` of the value when the flag is set.
- Integer `try_from` is `Ok` of the value when it fits the target, `Err` otherwise.
- `usize::wrapping_neg` is zero less the value, modulo 2^usize.
- `&u8 & u8` and `u8 ^= &u8` are the bitwise operations on the values.
- `Option::unwrap_or_default` is the value or the type's default; `and_then` calls the closure on
  the value. `?` on an `Option` continues with `Some` and returns `None`; `Result::ok` keeps `Ok`
  and drops `Err`.
- `<[T]>::first` is the first element or `None`; `split_first` is the first element and the rest;
  `strip_prefix` is the rest after the prefix, compared element by element with `PartialEq`, or
  `None`. A shared slice's default is empty, and a slice's `as_slice` is itself.
- A `str` is its UTF-8 octets (Aeneas's `Str`): `len` counts them and `as_bytes` gives them.
  `str::from_utf8` is `Ok` of the octets exactly when they are UTF-8. A `String` is Lean's
  `String`, whose octets are its `toByteArray`: `as_bytes` and `deref` give them, and
  `String::from(&str)` is the string of those octets. A `&str` is always UTF-8 in Rust, so the
  model fails only on octets no `&str` can hold.
- `VecDeque::len` is the length of the queue's list.
- `Vec::swap_remove(i)` returns element `i` and moves the last element into its place; it panics
  when `i` is not below the length. A `Vec`'s default is empty.
- `Wipe` writes the type's default into each element. The scalar the opaque field element models
  has no value to wipe.
- The functions `check.sh` keeps opaque: `chacha20_xor` replaces a buffer with as many octets
  (which octets is kept opaque), `derive_keys` and `https_host` are functions of their input,
  `Drbg::below(bound)` panics for a bound of 0 and is otherwise a draw of the generator reduced
  modulo the bound (its last line), `Surb::decode` reports a length no longer than its input
  (every successful return is `at + KEYS_LEN` after `bytes.get(at..at + KEYS_LEN)`), and
  `tunnel::receive::append` is `VecDeque::extend` from a slice: the octets go on the back, and it
  panics when the length would pass `usize::MAX`.
-/
module
public import Aeneas
public import AnonRpcNox.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false

namespace anon_rpc_nox

@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (b : Bool) (x : T) : Result (Option T) :=
  ok (if b then some x else none)

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, u64, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u8, usize, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u64, usize, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u32, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize i

@[rust_fun "core::num::{usize}::wrapping_neg"]
def core.num.Usize.wrapping_neg (x : Std.Usize) : Result Std.Usize :=
  ok (UScalar.wrapping_sub 0#usize x)

@[rust_fun "core::ops::bit::{core::ops::bit::BitAnd<&'0 u8, u8, u8>}::bitand"]
def Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand (x y : Std.U8) : Result Std.U8 :=
  ok (x &&& y)

@[rust_fun "core::ops::bit::{core::ops::bit::BitXorAssign<u8, &'0 u8>}::bitxor_assign"]
def U8.Insts.CoreOpsBitBitXorAssignShared0U8.bitxor_assign (x y : Std.U8) : Result Std.U8 :=
  ok (x ^^^ y)

@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type _} (defaultDefaultInst : core.default.Default T) :
    Option T → Result T
  | some x => ok x
  | none => defaultDefaultInst.default

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T : Type _} {U : Type _} {F : Type _}
    (opsfunctionFnOnceFTupleTOptionInst : core.ops.function.FnOnce F T (Option U)) :
    Option T → F → Result (Option U)
  | some x, f => opsfunctionFnOnceFTupleTOptionInst.call_once f x
  | none, _ => ok none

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

@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T)
  | .Ok x => .ok (some x)
  | .Err _ => .ok none

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.head?

@[rust_fun "core::slice::{[@T]}::split_first"]
def core.slice.Slice.split_first {T : Type _} (s : Slice T) : Result (Option (T × (Slice T))) :=
  match h : s.val with
  | [] => ok none
  | x :: r => ok (some (x, Slice.from r (by have := s.property; simp [h] at this; omega)))

/-- Whether `PartialEq` finds `p` at the front of `l`, element by element. -/
def listStartsWith {T : Type _} (inst : core.cmp.PartialEq T T) : List T → List T → Result Bool
  | [], _ => ok true
  | _ :: _, [] => ok false
  | a :: p, b :: l => do
    let e ← inst.eq b a
    if e then listStartsWith inst p l else ok false

@[rust_fun "core::slice::{[@T]}::strip_prefix"]
def core.slice.Slice.strip_prefix {T : Type _} {P : Type _}
    (SlicePatternInst : core.slice.SlicePattern P T) (cmpPartialEqInst : core.cmp.PartialEq T T)
    (s : Slice T) (pre : P) : Result (Option (Slice T)) := do
  let p ← SlicePatternInst.as_slice pre
  let starts ← listStartsWith cmpPartialEqInst p.val s.val
  if starts then
    ok (some (Slice.from (s.val.drop p.val.length)
      (by have := s.property; simp only [List.length_drop]; omega)))
  else ok none

@[rust_fun "core::slice::{core::default::Default<&'0 [@T]>}::default"]
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (Slice.new T)

@[rust_fun "core::slice::{core::slice::SlicePattern<[@T], @T>}::as_slice"]
def Slice.Insts.CoreSliceSlicePattern.as_slice {T : Type _} (s : Slice T) : Result (Slice T) :=
  ok s

/-- The octets of a slice as a `ByteArray`. -/
def octets (s : Slice Std.U8) : ByteArray := ⟨(s.val.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩

@[rust_fun "core::str::converts::from_utf8"]
def core.str.converts.from_utf8 (s : Slice Std.U8) :
    Result (core.result.Result Str core.str.error.Utf8Error) :=
  if (octets s).IsValidUTF8 then ok (.Ok s) else ok (.Err {})

@[rust_fun "core::str::{str}::len"]
def core.str.Str.len (s : Str) : Result Std.Usize :=
  ok (Slice.len s)

@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) :=
  ok s

/-- The octets of a string, as Rust's `as_bytes` gives them. -/
def stringOctets (s : String) : List Std.U8 :=
  s.toByteArray.data.toList.map (fun b => ⟨b.toBitVec⟩)

@[rust_fun "alloc::string::{alloc::string::String}::as_bytes"]
def alloc.string.String.as_bytes (s : String) : Result (Slice Std.U8) :=
  if h : (stringOctets s).length ≤ Std.Usize.max then ok (Slice.from (stringOctets s) h)
  else fail .panic

@[rust_fun "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  alloc.string.String.as_bytes s

@[rust_fun "alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from"]
def alloc.string.String.Insts.CoreConvertFromShared0Str.from (s : Str) : Result String :=
  if h : (octets s).IsValidUTF8 then ok (String.ofByteArray (octets s) h) else fail .panic

@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::len"]
def alloc.collections.vec_deque.VecDeque.len {T : Type _} {A : Type _}
    (q : alloc.collections.vec_deque.VecDeque T A) : Result Std.Usize :=
  ok (Std.Usize.ofNatCore q.val.length (by have := q.property; scalar_tac))

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::swap_remove"]
def alloc.vec.Vec.swap_remove {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (i : Std.Usize) :
    Result (T × (alloc.vec.Vec T)) :=
  if h : i.val < v.length then
    let last := v.val[v.length - 1]'(by scalar_tac)
    ok (v.val[i.val]'(by scalar_tac),
      alloc.vec.Vec.from (v.val.set i.val last).dropLast (by
        have := v.property; simp only [List.length_dropLast, List.length_set]; scalar_tac))
  else fail .panic

@[rust_fun "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type _) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_x : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize} (WipeInst : ct_wipe.wipe.Wipe T)
    (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (.from l (by scalar_tac)) else fail .panic

@[rust_const
  "ecc_25519::scalar::{ecc_field::element::FieldParams<ecc_25519::scalar::Order, 4>}::MODULUS"]
def ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS :
    Result (ecc_field.modulus.Modulus 4#usize) :=
  ok {}

@[rust_fun "ecc_field::wipe::{ecc_field::element::Fe<@F, @N>}::wipe"]
def ecc_field.wipe.Fe.wipe {F : Type _} {N : Std.Usize}
    (_ : ecc_field.element.FieldParams F N) (_ : ecc_field.element.Fe F N) :
    Result (ecc_field.element.Fe F N) :=
  ok {}

/-- The length `Surb::decode` consumes from a buffer, kept opaque with the reply block: no
longer than the buffer. -/
opaque surbDecoded : (s : Slice Std.U8) → Option (surb.Surb × { n : Nat // n ≤ s.length }) :=
  fun _ => none

def surb.node.Surb.decode (s : Slice Std.U8) : Result (Option (surb.Surb × Std.Usize)) :=
  match surbDecoded s with
  | none => ok none
  | some (surb, n) => ok (some (surb, Std.Usize.ofNatCore n.val (by
      have := n.property; scalar_tac)))

/-- The ChaCha20 keystream `chacha20_xor` adds to a buffer, kept opaque: the octets it gives for
a key, a nonce and a buffer, as many as the buffer holds. -/
opaque chacha20Of : Array Std.U8 32#usize → Array Std.U8 12#usize → (s : Slice Std.U8) →
    { l : List Std.U8 // l.length = s.length } :=
  fun _ _ s => ⟨s.val, rfl⟩

def primitives.chacha20_xor (key : Array Std.U8 32#usize) (nonce : Array Std.U8 12#usize)
    (data : Slice Std.U8) : Result (Slice Std.U8) :=
  ok (Slice.from (chacha20Of key nonce data).val
    (by rw [(chacha20Of key nonce data).property]; exact data.property))

/-- The next draw of the generator, and the generator after it, kept opaque. -/
opaque rng.Drbg.draw : rng.Drbg → Std.U64 × rng.Drbg := fun g => (0#u64, g)

def rng.Drbg.below (g : rng.Drbg) (bound : Std.U64) : Result (Std.U64 × rng.Drbg) := do
  let value ← (rng.Drbg.draw g).1 % bound
  ok (value, (rng.Drbg.draw g).2)

/-- The host of an `https://` URL, kept opaque. -/
opaque httpsHostOf : Str → Option Str := fun _ => none

def topology.https_host (url : Str) : Result (Option Str) :=
  ok (httpsHostOf url)

/-- The four keys and the blinding scalar of a hop, kept opaque. -/
opaque hopKeysOf : Array Std.U8 32#usize → sphinx.HopKeys :=
  fun k => { rho := k, mu := k, pi := k, blind := {} }

def sphinx.derive_keys (shared : Array Std.U8 32#usize) : Result sphinx.HopKeys :=
  ok (hopKeysOf shared)

def tunnel.receive.append
    (q : alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global) (bytes : Slice Std.U8) :
    Result (alloc.collections.vec_deque.VecDeque Std.U8 alloc.alloc.Global) :=
  if h : q.val.length + bytes.length ≤ Std.Usize.max then
    ok ⟨q.val ++ bytes.val, by simp only [List.length_append]; exact h⟩
  else fail .panic

end anon_rpc_nox
