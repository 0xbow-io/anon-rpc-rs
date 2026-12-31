/-
The items the extraction reaches and Aeneas's library does not define, written by hand from the
Rust documentation. `check.sh` fails when the extraction needs any other.
- Integer `try_from` is `Ok` of the value when it fits the target, `Err` otherwise.
- `bool::then_some` is `Some` of the value when the flag is set.
- `mem::take` returns the value and leaves the type's default; a mutable slice's default is
  empty.
- The socket address getters read the fields of `TypesExternal.lean`'s structures.
- `u32::count_ones` counts the set bits. `usize::next_multiple_of` is the value when `rhs`
  divides it and the value plus `rhs` less the remainder otherwise; it panics for `rhs` of 0 and
  on overflow, as Rust's debug build does.
- `RangeTo`'s bounds are unbounded below and exclusive above.
- `Option::as_ref` is the option itself, since a shared reference is the value here. `?` on an
  `Option` continues with `Some` and returns `None`; `Result::ok` keeps `Ok` and drops `Err`.
- `<[T]>::first` is the first element or `None`; `split_first_mut` is the first element and the
  rest, with a back function that puts both back; `split_first_chunk::<N>` is the first `N`
  elements and the rest, or `None` when the slice is shorter. `copy_within(src, dest)` copies
  the range `src` to `dest` as `memmove` does, and panics when either end leaves the slice.
- `VecDeque`'s `len`, `contains`, `pop_front` and `push_back` act on the queue's list, front
  first; `push_back` panics when the length would pass `usize::MAX`.
- `Vec::swap_remove(i)` returns element `i` and moves the last element into its place; it panics
  when `i` is not below the length.
- `Wipe` writes the type's default into each element, as x25519's extraction models it.
- x25519's functions are x25519's own extraction's (`X25519.Funs`), so its theorems apply.
- The cryptography the proofs treat as opaque: `crypt::stream` replaces a buffer with the same
  number of octets, `dir::hash::sha256` is a function of the concatenation of its parts,
  `sphinx::expand` and `sphinx::hmac_sha256` are functions of their inputs, and `Drbg::fill` and
  `Drbg::array` give octets that depend only on the generator, which they advance. Which octets
  each gives is kept opaque, so a theorem may use only their lengths and that the functions
  return.
-/
module
public import Aeneas
public import AnonRpcNym.Types
public import X25519.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false

namespace anon_rpc_nym

@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (b : Bool) (x : T) : Result (Option T) :=
  ok (if b then some x else none)

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, u64, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u32, u64, core::num::error::TryFromIntError>}::try_from"]
def U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U32 i

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<i64, u64, core::num::error::TryFromIntError>}::try_from"]
def I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  if x.val ≤ I64.max then ok (.Ok (UScalar.hcast .I64 x)) else ok (.Err ())

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u8, usize, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

/-- `mem::take` on a `&mut &mut [T]`: the slice that was there, the empty slice left behind, and
the back function, which gives the taken slice's final contents back to the outer borrow. -/
@[rust_fun "core::mem::take"]
def core.mem.take {T : Type _} (defaultDefaultInst : core.default.Default T) (x : T) :
    Result (T × T × (T → T → T)) := do
  let d ← defaultDefaultInst.default
  ok (x, d, fun _ taken => taken)

@[rust_fun "core::slice::{core::default::Default<&'0 mut [@T]>}::default"]
def Mut0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (Slice.new T)

@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv4Addr}::octets"]
def core.net.ip_addr.Ipv4Addr.octets (a : core.net.ip_addr.Ipv4Addr) :
    Result (Array Std.U8 4#usize) :=
  ok a.bytes

@[rust_fun "core::net::ip_addr::{core::net::ip_addr::Ipv6Addr}::octets"]
def core.net.ip_addr.Ipv6Addr.octets (a : core.net.ip_addr.Ipv6Addr) :
    Result (Array Std.U8 16#usize) :=
  ok a.bytes

@[rust_fun "core::net::socket_addr::{core::net::socket_addr::SocketAddrV4}::ip"]
def core.net.socket_addr.SocketAddrV4.ip (a : core.net.socket_addr.SocketAddrV4) :
    Result core.net.ip_addr.Ipv4Addr :=
  ok a.address

@[rust_fun "core::net::socket_addr::{core::net::socket_addr::SocketAddrV4}::port"]
def core.net.socket_addr.SocketAddrV4.port (a : core.net.socket_addr.SocketAddrV4) :
    Result Std.U16 :=
  ok a.portNumber

@[rust_fun "core::net::socket_addr::{core::net::socket_addr::SocketAddrV6}::ip"]
def core.net.socket_addr.SocketAddrV6.ip (a : core.net.socket_addr.SocketAddrV6) :
    Result core.net.ip_addr.Ipv6Addr :=
  ok a.address

@[rust_fun "core::net::socket_addr::{core::net::socket_addr::SocketAddrV6}::port"]
def core.net.socket_addr.SocketAddrV6.port (a : core.net.socket_addr.SocketAddrV6) :
    Result Std.U16 :=
  ok a.portNumber

@[rust_fun "core::num::{u32}::count_ones"]
def core.num.U32.count_ones (x : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range 32).countP fun i => x.val.testBit i)⟩

@[rust_fun "core::num::{usize}::next_multiple_of"]
def core.num.Usize.next_multiple_of (x rhs : Std.Usize) : Result Std.Usize :=
  if rhs.val = 0 then fail .panic
  else if x.val % rhs.val = 0 then ok x
  else if h : x.val + (rhs.val - x.val % rhs.val) ≤ Std.Usize.max then
    ok (Std.Usize.ofNatCore (x.val + (rhs.val - x.val % rhs.val)) (by scalar_tac))
  else fail .integerOverflow

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeTo<@T>, @T>}::end_bound"]
def core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type _}
    (r : core.ops.range.RangeTo T) : Result (core.ops.range.Bound T) :=
  ok (.Excluded r.«end»)

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::RangeTo<@T>, @T>}::start_bound"]
def core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type _}
    (_ : core.ops.range.RangeTo T) : Result (core.ops.range.Bound T) :=
  ok .Unbounded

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

@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T : Type _} {E : Type _} : core.result.Result T E → Result (Option T)
  | .Ok x => .ok (some x)
  | .Err _ => .ok none

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.head?

@[rust_fun "core::slice::{[@T]}::split_first_mut"]
def core.slice.Slice.split_first_mut {T : Type _} (s : Slice T) :
    Result ((Option (T × (Slice T))) × (Option (T × (Slice T)) → Slice T)) :=
  if h : 0 < s.length then
    ok (some (s.val[0]'(by scalar_tac), .from (s.val.drop 1) (by simp; scalar_tac)),
      fun o => match o with
        | some (x, r) =>
          if hr : r.length = s.length - 1 then .from (x :: r.val) (by simp; scalar_tac)
          else s
        | none => s)
  else ok (none, fun _ => s)

@[rust_fun "core::slice::{[@T]}::split_first_chunk"]
def core.slice.Slice.split_first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option ((Array T N) × (Slice T))) :=
  if h : N.val ≤ s.length then
    ok (some (Array.make N (s.val.take N.val) (by simp only [List.length_take]; scalar_tac),
      .from (s.val.drop N.val) (by scalar_tac)))
  else ok none

/-- The first index a lower bound admits. -/
def startIndex : core.ops.range.Bound Std.Usize → Nat
  | .Included i => i.val
  | .Excluded i => i.val + 1
  | .Unbounded => 0

/-- The first index past what an upper bound admits, in a slice of `length` elements. -/
def endIndex (length : Nat) : core.ops.range.Bound Std.Usize → Nat
  | .Included i => i.val + 1
  | .Excluded i => i.val
  | .Unbounded => length

@[rust_fun "core::slice::{[@T]}::copy_within"]
def core.slice.Slice.copy_within {T : Type _} {R : Type _}
    (inst : core.ops.range.RangeBounds R Std.Usize) (_ : core.marker.Copy T)
    (s : Slice T) (src : R) (dest : Std.Usize) : Result (Slice T) := do
  let low ← inst.start_bound src
  let high ← inst.end_bound src
  let first := startIndex low
  let past := endIndex s.length high
  if h : first ≤ past ∧ past ≤ s.length ∧ dest.val + (past - first) ≤ s.length then
    let moved := (s.val.drop first).take (past - first)
    ok (Slice.from (s.val.take dest.val ++ moved ++ s.val.drop (dest.val + (past - first)))
      (by
        have := s.property
        simp only [Slice.length] at h
        simp only [moved, List.length_append, List.length_take, List.length_drop]; omega))
  else fail .panic

@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::len"]
def alloc.collections.vec_deque.VecDeque.len {T : Type _} {A : Type _}
    (q : alloc.collections.vec_deque.VecDeque T A) : Result Std.Usize :=
  ok (Std.Usize.ofNatCore q.val.length (by have := q.property; scalar_tac))

/-- Whether `PartialEq` finds `x` among the items of `l`. -/
def listContains {T : Type _} (inst : core.cmp.PartialEq T T) (x : T) : List T → Result Bool
  | [] => ok false
  | a :: l => do
    let e ← inst.eq a x
    if e then ok true else listContains inst x l

@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::contains"]
def alloc.collections.vec_deque.VecDeque.contains {T : Type _} {A : Type _}
    (corecmpPartialEqInst : core.cmp.PartialEq T T)
    (q : alloc.collections.vec_deque.VecDeque T A) (x : T) : Result Bool :=
  listContains corecmpPartialEqInst x q.val

@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::pop_front"]
def alloc.collections.vec_deque.VecDeque.pop_front {T : Type _} {A : Type _}
    (q : alloc.collections.vec_deque.VecDeque T A) :
    Result ((Option T) × (alloc.collections.vec_deque.VecDeque T A)) :=
  ok (q.val.head?, ⟨q.val.tail, Nat.le_trans (by simp) q.property⟩)

@[rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::push_back"]
def alloc.collections.vec_deque.VecDeque.push_back {T : Type _} {A : Type _}
    (q : alloc.collections.vec_deque.VecDeque T A) (x : T) :
    Result (alloc.collections.vec_deque.VecDeque T A) :=
  if h : q.val.length + 1 ≤ Std.Usize.max then ok ⟨q.val ++ [x], by simpa using h⟩
  else fail .panic

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::swap_remove"]
def alloc.vec.Vec.swap_remove {T : Type _} (A : Type _) (v : alloc.vec.Vec T) (i : Std.Usize) :
    Result (T × (alloc.vec.Vec T)) :=
  if h : i.val < v.length then
    let last := v.val[v.length - 1]'(by scalar_tac)
    ok (v.val[i.val]'(by scalar_tac),
      alloc.vec.Vec.from (v.val.set i.val last).dropLast (by
        have := v.property; simp only [List.length_dropLast, List.length_set]; scalar_tac))
  else fail .panic

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_x : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize} (WipeInst : ct_wipe.wipe.Wipe T)
    (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (.from l (by scalar_tac)) else fail .panic

@[rust_fun "x25519::x25519_base"]
def x25519.x25519_base (k : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) :=
  _root_.x25519.x25519_base k

@[rust_fun "x25519::unclamped::{x25519::unclamped::ClampedChain}::new"]
def x25519.unclamped.ClampedChain.new (k : Array Std.U8 32#usize) :
    Result x25519.unclamped.ClampedChain :=
  _root_.x25519.unclamped.ClampedChain.new k

@[rust_fun "x25519::unclamped::{x25519::unclamped::ClampedChain}::blind"]
def x25519.unclamped.ClampedChain.blind (c : x25519.unclamped.ClampedChain)
    (f : Array Std.U8 32#usize) : Result x25519.unclamped.ClampedChain :=
  _root_.x25519.unclamped.ClampedChain.blind c f

@[rust_fun "x25519::unclamped::{x25519::unclamped::ClampedChain}::x25519"]
def x25519.unclamped.ClampedChain.x25519 (c : x25519.unclamped.ClampedChain)
    (u : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) :=
  _root_.x25519.unclamped.ClampedChain.x25519 c u

/-- The AES-128-CTR keystream `crypt::stream` adds to a buffer, kept opaque: the octets it
gives for a key and a buffer, as many as the buffer holds. -/
opaque crypt.streamed : Array Std.U8 16#usize → (s : Slice Std.U8) →
    { l : List Std.U8 // l.length = s.length } :=
  fun _ s => ⟨s.val, rfl⟩

def crypt.stream (key : Array Std.U8 16#usize) (data : Slice Std.U8) : Result (Slice Std.U8) :=
  ok (Slice.from (crypt.streamed key data).val
    (by rw [(crypt.streamed key data).property]; exact data.property))

/-- SHA-256 of an octet string, kept opaque. -/
opaque sha256Of : List Std.U8 → Array Std.U8 32#usize := fun _ => Array.repeat 32#usize 0#u8

def dir.hash.sha256 (parts : Slice (Slice Std.U8)) : Result (Array Std.U8 32#usize) :=
  ok (sha256Of (parts.val.flatMap (·.val)))

/-- The octets the generator gives next, and the generator after them, kept opaque. -/
opaque rng.Drbg.next : rng.Drbg → (n : Nat) → { l : List Std.U8 // l.length = n } × rng.Drbg :=
  fun g n => (⟨List.replicate n 0#u8, List.length_replicate⟩, g)

def rng.Drbg.fill (g : rng.Drbg) (out : Slice Std.U8) : Result (rng.Drbg × (Slice Std.U8)) :=
  let (p, g1) := rng.Drbg.next g out.length
  ok (g1, Slice.from p.val (by rw [p.property]; exact out.property))

def rng.Drbg.array (N : Std.Usize) (g : rng.Drbg) : Result ((Array Std.U8 N) × rng.Drbg) :=
  let (p, g1) := rng.Drbg.next g N.val
  ok (Array.make N p.val (by rw [p.property]), g1)

/-- The 288 octets HKDF-SHA-256 expands a shared secret to under Sphinx's info string, kept
opaque. -/
opaque sphinx.expanded : Array Std.U8 32#usize → Array Std.U8 288#usize :=
  fun _ => Array.repeat 288#usize 0#u8

def sphinx.expand (shared : Array Std.U8 32#usize) (_out : Array Std.U8 288#usize) :
    Result (Array Std.U8 288#usize) :=
  ok (sphinx.expanded shared)

/-- HMAC-SHA-256 of a routing block, kept opaque. -/
opaque sphinx.hmacOf : Array Std.U8 16#usize → Array Std.U8 300#usize → Array Std.U8 32#usize :=
  fun _ _ => Array.repeat 32#usize 0#u8

def sphinx.hmac_sha256 (key : Array Std.U8 16#usize) (routing : Array Std.U8 300#usize) :
    Result (Array Std.U8 32#usize) :=
  ok (sphinx.hmacOf key routing)

end anon_rpc_nym
