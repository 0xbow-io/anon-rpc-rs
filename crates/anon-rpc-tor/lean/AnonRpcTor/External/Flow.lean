/-
The external functions the flow group's functions reach, written from the Rust documentation.
- `[T] == [U; N]` is false when the lengths differ, and otherwise true when every pair of items is
  equal under `PartialEq`, compared front to back (the standard library converts the slice to an
  array, then compares item by item).
- `u8`, `u16` and `u32` from `i32` (`TryFrom`) are `Ok` of the value when it is in the target's
  range, `Err` otherwise.
- `VecDeque` is its elements front to back (`FlowTypes.lean`). `clone` clones each element,
  `==` compares lengths and then the elements in order, `front` is the first element,
  `is_empty` a length of 0, `len` the length, `pop_front` removes and returns the first element,
  `push_back` appends one and panics when the length would pass `usize::MAX` (Rust's capacity
  overflow), and `default` is empty.
- `u32::saturating_div` is the quotient, as unsigned division never overflows; it panics on a
  zero divisor, which Aeneas's `/` models as failure.
- `u64::from_ne_bytes` is `from_le_bytes`: every target the crate ships on (aarch64, x86_64,
  wasm32) is little-endian, and the extraction uses it only on arrays of eight equal bytes, whose
  value doesn't depend on the order.
- `u64::wrapping_neg` is `0 - x` modulo `2^64`.
- `u8::is_ascii_digit` is `0x30 ≤ b ≤ 0x39`.
- `Option::replace` returns the old value and leaves `Some` of the new one.
- `Result::map_or` is the default for `Err` and the function of the value for `Ok`.
- `Iterator::rposition` on a slice iterator calls the predicate on the remaining elements from the
  back and returns the front-based index of the first it accepts, leaving the elements before it;
  with none accepted it returns `None` and the iterator is exhausted. The predicate's argument
  type is the `ExactSizeIterator` clause's item, so the model reads the elements through that
  clause's `next`, a number of times equal to the remaining length.
- `dirclient::text_len` is kept opaque by `check.sh` (Aeneas rejects the nested borrow of
  `as_chunks`'s `&[[u8; 8]]`); its model
  is the length of the longest prefix of the bytes whose bytes all pass `is_text` (tab, or at
  least a space and not DEL). `Proofs/FlowTextLen.lean` proves the SWAR mask `controls` flags
  exactly those lanes.
- `Drbg::array` fills `N` octets from the generator's SHAKE256 output stream and advances it.
  `rng::Drbg` has no fields here (`TypesExternal.lean`), so which octets those are is
  `rng.Drbg.squeeze`, kept opaque: a proof about a caller may use only that it returns `N` octets.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import Ct.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

/-- Item-by-item equality of two lists of the same length under `PartialEq`. -/
def flowListEq {T U : Type _} (inst : core.cmp.PartialEq T U) : List T → List U → Result Bool
  | [], [] => ok true
  | a :: l, b :: m => do
    let e ← inst.eq a b
    if e then flowListEq inst l m else ok false
  | _, _ => ok false

/-- Each element cloned, in order. -/
def flowCloneList {T : Type _} (inst : core.clone.Clone T) : List T → Result (List T)
  | [] => ok []
  | x :: l => do
    let y ← inst.clone x
    let r ← flowCloneList inst l
    ok (y :: r)

/-- The next `n` items of an iterator, stopping early at `None`. -/
def flowTakeItems {S I : Type _} (inst : core.iter.traits.iterator.Iterator S I) :
    Nat → S → Result (List I)
  | 0, _ => ok []
  | n + 1, s => do
    let (o, s') ← inst.next s
    match o with
    | none => ok []
    | some x => do
      let r ← flowTakeItems inst n s'
      ok (x :: r)

/-- The predicate called on the items of `l`, which runs back to front, until it accepts one: the
front-based index of that item (the number of items before it), or `None`. -/
def flowRposition {T P : Type _} (inst : core.ops.function.FnMut P T Bool) :
    List T → P → Result (Option Nat)
  | [], _ => ok none
  | x :: rest, p => do
    let (accepted, p') ← inst.call_mut p x
    if accepted then ok (some rest.length) else flowRposition inst rest p'

/-- `dirclient::is_text`: a tab, or a byte at least a space that is not DEL. -/
def flowIsText (b : Std.U8) : Bool := b.val = 9 || (32 ≤ b.val && b.val ≠ 127)

/-- The `n` octets the generator's output stream gives next, and the generator after them. -/
opaque rng.Drbg.squeeze : rng.Drbg → (n : Nat) →
    { l : List Std.U8 // l.length = n } × rng.Drbg :=
  fun g n => (⟨List.replicate n 0#u8, List.length_replicate⟩, g)

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq]:
    Source: '/rustc/library/core/src/array/equality.rs', lines 48:4-48:40
    Name pattern: [core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::eq]
    Visibility: public -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::eq"]
def Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool :=
  if s.val.length = a.val.length then flowListEq cmpPartialEqInst s.val a.val else ok false

/-- [core::convert::num::{impl core::convert::TryFrom<i32, core::num::error::TryFromIntError> for u16}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 406:12-406:64; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 499:0-499:43
    Name pattern: [core::convert::num::{core::convert::TryFrom<u16, i32, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u16, i32, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromI32TryFromIntError.try_from (i : Std.I32) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  if 0 ≤ i.val ∧ i.val ≤ (Std.U16.max : Int) then ok (.Ok ⟨BitVec.ofNat _ i.val.toNat⟩)
  else ok (.Err ())

/-- [core::convert::num::{impl core::convert::TryFrom<i32, core::num::error::TryFromIntError> for u32}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 360:12-360:64; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 500:0-500:51
    Name pattern: [core::convert::num::{core::convert::TryFrom<u32, i32, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u32, i32, core::num::error::TryFromIntError>}::try_from"]
def U32.Insts.CoreConvertTryFromI32TryFromIntError.try_from (i : Std.I32) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  if 0 ≤ i.val ∧ i.val ≤ (Std.U32.max : Int) then ok (.Ok ⟨BitVec.ofNat _ i.val.toNat⟩)
  else ok (.Err ())

/-- [core::convert::num::{impl core::convert::TryFrom<i32, core::num::error::TryFromIntError> for u8}::try_from]:
    Source: '/rustc/library/core/src/convert/num.rs', lines 406:12-406:64; this code is generated from a macro invocation at: '/rustc/library/core/src/convert/num.rs', lines 499:0-499:43
    Name pattern: [core::convert::num::{core::convert::TryFrom<u8, i32, core::num::error::TryFromIntError>}::try_from]
    Visibility: public -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, i32, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromI32TryFromIntError.try_from (i : Std.I32) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  if 0 ≤ i.val ∧ i.val ≤ (Std.U8.max : Int) then ok (.Ok ⟨BitVec.ofNat _ i.val.toNat⟩)
  else ok (.Err ())

/-- [alloc::collections::vec_deque::{impl core::clone::Clone for alloc::collections::vec_deque::VecDeque<T, A>}::clone]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 120:4-120:27
    Name pattern: [alloc::collections::vec_deque::{core::clone::Clone<alloc::collections::vec_deque::VecDeque<@T, @A>>}::clone]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{core::clone::Clone<alloc::collections::vec_deque::VecDeque<@T, @A>>}::clone"]
def alloc.collections.vec_deque.VecDeque.Insts.CoreCloneClone.clone
  {T : Type _} {A : Type _} (corecloneCloneInst : core.clone.Clone T)
  (_corecloneCloneInst1 : core.clone.Clone A)
  (q : alloc.collections.vec_deque.VecDeque T A) :
  Result (alloc.collections.vec_deque.VecDeque T A) := do
  let l ← flowCloneList corecloneCloneInst q.val
  if h : l.length ≤ Std.Usize.max then ok ⟨l, h⟩ else fail .panic

/-- [alloc::collections::vec_deque::{impl core::cmp::PartialEq<alloc::collections::vec_deque::VecDeque<T, A>> for alloc::collections::vec_deque::VecDeque<T, A>}::eq]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 3863:4-3863:38
    Name pattern: [alloc::collections::vec_deque::{core::cmp::PartialEq<alloc::collections::vec_deque::VecDeque<@T, @A>, alloc::collections::vec_deque::VecDeque<@T, @A>>}::eq]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{core::cmp::PartialEq<alloc::collections::vec_deque::VecDeque<@T, @A>, alloc::collections::vec_deque::VecDeque<@T, @A>>}::eq"]
def alloc.collections.vec_deque.VecDeque.Insts.CoreCmpPartialEqVecDeque.eq
  {T : Type _} {A : Type _} (corecmpPartialEqInst : core.cmp.PartialEq T T)
  (a b : alloc.collections.vec_deque.VecDeque T A) : Result Bool :=
  if a.val.length = b.val.length then flowListEq corecmpPartialEqInst a.val b.val else ok false

/-- [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<T, A>}::front]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 2152:4-2152:37
    Name pattern: [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::front]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::front"]
def alloc.collections.vec_deque.VecDeque.front
  {T : Type _} {A : Type _} (q : alloc.collections.vec_deque.VecDeque T A) :
  Result (Option T) :=
  ok q.val.head?

/-- [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<T, A>}::is_empty]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 1825:4-1825:34
    Name pattern: [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::is_empty]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::is_empty"]
def alloc.collections.vec_deque.VecDeque.is_empty
  {T : Type _} {A : Type _} (q : alloc.collections.vec_deque.VecDeque T A) : Result Bool :=
  ok q.val.isEmpty

/-- [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<T, A>}::len]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 1808:4-1808:30
    Name pattern: [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::len]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::len"]
def alloc.collections.vec_deque.VecDeque.len
  {T : Type _} {A : Type _} (q : alloc.collections.vec_deque.VecDeque T A) :
  Result Std.Usize :=
  ok (Std.Usize.ofNatCore q.val.length (by have := q.property; scalar_tac))

/-- [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<T, A>}::pop_front]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 2242:4-2242:44
    Name pattern: [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::pop_front]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::pop_front"]
def alloc.collections.vec_deque.VecDeque.pop_front
  {T : Type _} {A : Type _} (q : alloc.collections.vec_deque.VecDeque T A) :
  Result ((Option T) × (alloc.collections.vec_deque.VecDeque T A)) :=
  ok (q.val.head?, ⟨q.val.tail, Nat.le_trans (by simp) q.property⟩)

/-- [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<T, A>}::push_back]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 2385:4-2385:41
    Name pattern: [alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::push_back]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::push_back"]
def alloc.collections.vec_deque.VecDeque.push_back
  {T : Type _} {A : Type _} (q : alloc.collections.vec_deque.VecDeque T A) (x : T) :
  Result (alloc.collections.vec_deque.VecDeque T A) :=
  if h : q.val.length + 1 ≤ Std.Usize.max then ok ⟨q.val ++ [x], by simpa using h⟩
  else fail .panic

/-- [alloc::collections::vec_deque::{impl core::default::Default for alloc::collections::vec_deque::VecDeque<T, alloc::alloc::Global>}::default]:
    Source: '/rustc/library/alloc/src/collections/vec_deque/mod.rs', lines 167:4-167:31
    Name pattern: [alloc::collections::vec_deque::{core::default::Default<alloc::collections::vec_deque::VecDeque<@T, alloc::alloc::Global>>}::default]
    Visibility: public -/
@[rust_fun
  "alloc::collections::vec_deque::{core::default::Default<alloc::collections::vec_deque::VecDeque<@T, alloc::alloc::Global>>}::default"]
def alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default
  (T : Type _) :
  Result (alloc.collections.vec_deque.VecDeque T alloc.alloc.Global) :=
  ok ⟨[], by simp⟩

/-- [core::num::{u32}::saturating_div]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 2640:8-2640:60; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1292:4-1316:5
    Name pattern: [core::num::{u32}::saturating_div]
    Visibility: public -/
@[rust_fun "core::num::{u32}::saturating_div"]
def core.num.U32.saturating_div (x y : Std.U32) : Result Std.U32 := x / y

/-- [core::num::{u64}::from_ne_bytes]:
    Source: '/rustc/library/core/src/num/uint_macros.rs', lines 4181:8-4181:74; this code is generated from a macro invocation at: '/rustc/library/core/src/num/mod.rs', lines 1324:4-1348:5
    Name pattern: [core::num::{u64}::from_ne_bytes]
    Visibility: public -/
@[rust_fun "core::num::{u64}::from_ne_bytes"]
def core.num.U64.from_ne_bytes (a : Array Std.U8 8#usize) : Result Std.U64 :=
  ok (core.num.U64.from_le_bytes a)

/-- [core::option::{core::option::Option<T>}::replace]:
    Source: '/rustc/library/core/src/option.rs', lines 1962:4-1962:58
    Name pattern: [core::option::{core::option::Option<@T>}::replace]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::replace"]
def core.option.Option.replace
  {T : Type _} (o : Option T) (x : T) : Result ((Option T) × (Option T)) :=
  ok (o, some x)

/-- [core::result::{core::result::Result<T, E>}::map_or]:
    Source: '/rustc/library/core/src/result.rs', lines 864:4-869:28
    Name pattern: [core::result::{core::result::Result<@T, @E>}::map_or]
    Visibility: public -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::map_or"]
def core.result.Result.map_or
  {T : Type _} {E : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTUInst : core.ops.function.FnOnce F T U)
  (r : core.result.Result T E) (default : U) (f : F) : Result U :=
  match r with
  | .Ok v => opsfunctionFnOnceFTupleTUInst.call_once f v
  | .Err _ => ok default

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::rposition]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 394:12-396:69; this code is generated from a macro invocation at: '/rustc/library/core/src/slice/iter.rs', lines 140:0-148:2
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::rposition]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::rposition"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
  {T : Type _} {P : Type _} {Clause1_Clause0_Item : Type _}
  {Clause2_Clause0_Item : Type _}
  (opsfunctionFnMutPTupleClause1_Clause0_ItemBoolInst : core.ops.function.FnMut
  P Clause1_Clause0_Item Bool)
  (itertraitsexact_sizeExactSizeIteratorIterClause1_Clause0_ItemInst :
  core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T)
  Clause1_Clause0_Item)
  (_itertraitsdouble_endedDoubleEndedIteratorIterClause2_Clause0_ItemInst :
  core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T)
  Clause2_Clause0_Item)
  (it : core.slice.iter.Iter T) (p : P) :
  Result ((Option Std.Usize) × (core.slice.iter.Iter T)) := do
  let items ← flowTakeItems
    itertraitsexact_sizeExactSizeIteratorIterClause1_Clause0_ItemInst.iteratorInst
    (it.slice.val.length - it.i) it
  let found ← flowRposition opsfunctionFnMutPTupleClause1_Clause0_ItemBoolInst items.reverse p
  let keep := it.i + found.getD 0
  let front : Slice T :=
    Slice.from (it.slice.val.take keep) (by have := it.slice.property; simp only [List.length_take]; omega)
  let rest : core.slice.iter.Iter T := { slice := front, i := it.i }
  match found with
  | none => ok (none, rest)
  | some n =>
    if h : n ≤ Std.Usize.max then ok (some (Std.Usize.ofNatCore n (by scalar_tac)), rest)
    else fail .integerOverflow

/-- [anon_rpc_tor::dirclient::text_len]:
    Source: 'crates/anon-rpc-tor/src/dirclient.rs', lines 208:0-227:1 -/
def dirclient.text_len (s : Slice Std.U8) : Result Std.Usize :=
  let n := (s.val.takeWhile flowIsText).length
  if h : n ≤ Std.Usize.max then ok (Std.Usize.ofNatCore n (by scalar_tac)) else fail .panic

/-- [anon_rpc_tor::rng::{anon_rpc_tor::rng::Drbg}::array]:
    Source: 'crates/anon-rpc-tor/src/rng.rs', lines 103:4-107:5
    Visibility: public -/
def rng.Drbg.array
  (N : Std.Usize) (g : rng.Drbg) : Result ((Array Std.U8 N) × rng.Drbg) :=
  let (b, g') := rng.Drbg.squeeze g N.val
  ok (Array.from b.val b.property, g')

end anon_rpc_tor
