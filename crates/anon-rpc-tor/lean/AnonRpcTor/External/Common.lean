/-
The external functions the shared instances' functions reach, written from the Rust documentation
(and, where the documentation leaves a case to the implementation, from `core`'s source, which
fixes it). The helpers are in `anon_rpc_tor.stdModel`.
- `bool != bool` is `a != b`.
- `(A, B) == (A, B)` is `a.0 == b.0 && a.1 == b.1`, and `!=` is `a.0 != b.0 || a.1 != b.1`, each
  short-circuiting as the tuple macro writes it.
- `Ord` on `&A` is `Ord` on `A`; a shared reference is the value in the extraction.
- `[T] != [U; N]` is true unless the lengths match and every pair of items is `==`, comparing from
  the front and stopping at the first difference.
- `str`'s `partial_cmp` is `Some` of the lexicographic order of the UTF-8 bytes.
- `Ordering`'s `==` is equality of the variant. `Option`'s `assert_fields_are_eq` does nothing;
  `Option`'s `Ord` and `PartialOrd` put `None` below every `Some` and compare two `Some`s by the
  value. `SocketAddrV4`'s `==` compares the octets and the port, and `clone` copies.
- `BTreeSet::default` is the empty set.
- `Iterator::rposition`, the trait's default, calls the predicate on the items from the back and
  returns the index (counted from the front) of the first it accepts, having consumed the items
  from the back up to and including it, or `None` with every item consumed.
- `FromStr` for `u8`, `u16`, `u32`, `u64` and `i32` is `from_str_radix(s, 10)`: an optional `+`
  (or `-` for `i32`), then ASCII digits only; an empty string is `Empty`, a lone sign or another
  byte `InvalidDigit`, and a value past the type's range `PosOverflow` or `NegOverflow`, whichever
  the scan from the left meets first.
- `FromStr` for `Ipv4Addr`, `IpAddr`, `SocketAddrV4` and `SocketAddr` is `core::net::parser`'s
  grammar: four decimal octets of one to three digits with no leading zero, IPv6's eight groups of
  one to four hex digits with at most one `::` and an optional trailing IPv4 address, a `:port` of
  decimal digits (leading zeros allowed) that fits `u16`, and `[ipv6%scope]:port` for IPv6 socket
  addresses. The whole string must be consumed; the error names the parser.
- `get`, `get_mut`, `index` and `index_mut` of `str` by `a..b`, `a..` and `a..=b` give the bytes of
  the range when its ends are character boundaries (and `a <= b`), and `None` or a panic
  otherwise, as the `..b` ones in `FunsExternal.lean` do. `get_unchecked` and `get_unchecked_mut`
  work on raw pointers that this model has no heap for; they fail.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import Ct.Funs
public import Sha2Hmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

namespace stdModel

/-- A test string: the first 64 characters of an ASCII `String`, one byte each. -/
def asciiStr (s : String) : Str :=
  Slice.from ((s.toList.take 64).map fun c => (⟨BitVec.ofNat 8 c.toNat⟩ : Std.U8)) (by
    simp only [List.length_map, List.length_take]; scalar_tac)

/-! ### Integers -/

/-- The value of an ASCII decimal digit `0`..=`9` (`char::to_digit(10)` on the byte). -/
def decDigit (b : Std.U8) : Option Nat :=
  if 0x30 ≤ b.val ∧ b.val ≤ 0x39 then some (b.val - 0x30) else none

/-- The value of an ASCII hex digit `0`..=`9`, `a`..=`f` or `A`..=`F` (`char::to_digit(16)` on the
byte). -/
def hexDigit (b : Std.U8) : Option Nat :=
  if 0x30 ≤ b.val ∧ b.val ≤ 0x39 then some (b.val - 0x30)
  else if 0x61 ≤ b.val ∧ b.val ≤ 0x66 then some (b.val - 0x57)
  else if 0x41 ≤ b.val ∧ b.val ≤ 0x46 then some (b.val - 0x37)
  else none

/-- The digit loop of `from_str_radix(_, 10)` on the magnitude, from `acc`: each byte must be a
digit (`InvalidDigit`), then the running magnitude must stay at most `bound` (`over`), checked in
that order byte by byte from the left, as `core::num`'s checked loop does. -/
def parseDecDigits (bound : Nat) (over : core.num.error.IntErrorKind) :
    Nat → List Std.U8 → Except core.num.error.IntErrorKind Nat
  | acc, [] => .ok acc
  | acc, b :: rest =>
    match decDigit b with
    | none => .error .InvalidDigit
    | some d =>
      if acc * 10 + d ≤ bound then parseDecDigits bound over (acc * 10 + d) rest
      else .error over

/-- `from_str_radix(s, 10)` for an unsigned type whose maximum is `max`: `Empty` for no bytes,
`InvalidDigit` for a lone `+` or `-`, then the digits after an optional `+`. A `-` is not a
digit. -/
def parseUnsignedDec (max : Nat) : List Std.U8 → Except core.num.error.IntErrorKind Nat
  | [] => .error .Empty
  | [b] =>
    if b.val = 0x2B ∨ b.val = 0x2D then .error .InvalidDigit
    else parseDecDigits max .PosOverflow 0 [b]
  | b :: rest =>
    if b.val = 0x2B then parseDecDigits max .PosOverflow 0 rest
    else parseDecDigits max .PosOverflow 0 (b :: rest)

/-- `from_str_radix(s, 10)` for a signed type whose range is `-(max + 1)..=max`: as
`parseUnsignedDec`, and a leading `-` reads a magnitude of at most `max + 1`, past which it is
`NegOverflow`. -/
def parseSignedDec (max : Nat) : List Std.U8 → Except core.num.error.IntErrorKind Int
  | [] => .error .Empty
  | [b] =>
    if b.val = 0x2B ∨ b.val = 0x2D then .error .InvalidDigit
    else Int.ofNat <$> parseDecDigits max .PosOverflow 0 [b]
  | b :: rest =>
    if b.val = 0x2B then Int.ofNat <$> parseDecDigits max .PosOverflow 0 rest
    else if b.val = 0x2D then
      (fun n => -(n : Int)) <$> parseDecDigits (max + 1) .NegOverflow 0 rest
    else Int.ofNat <$> parseDecDigits max .PosOverflow 0 (b :: rest)

/-- A parse's result as `FromStr` returns it, the value made by `mk`. -/
def intResult {α : Type _} {T : Type _} (mk : α → T) :
    Except core.num.error.IntErrorKind α → core.result.Result T core.num.error.ParseIntError
  | .ok n => .Ok (mk n)
  | .error k => .Err ⟨k⟩

/-! ### Network addresses (`core::net::parser`) -/

/-- `Parser::read_given_char`: the rest after the byte `c`, or `None`. -/
def readChar (c : Nat) : List Std.U8 → Option (List Std.U8)
  | b :: rest => if b.val = c then some rest else none
  | [] => none

/-- The longest run of bytes at the front that `digit` accepts, as digit values, and the rest. -/
def digitRun (digit : Std.U8 → Option Nat) : List Std.U8 → List Nat × List Std.U8
  | [] => ([], [])
  | b :: rest =>
    match digit b with
    | none => ([], b :: rest)
    | some d => let (ds, r) := digitRun digit rest; (d :: ds, r)

/-- The number the digits `ds` write in base `radix`, most significant first. -/
def digitsValue (radix : Nat) (ds : List Nat) : Nat := ds.foldl (fun acc d => acc * radix + d) 0

/-- `Parser::read_number(radix, max_digits, allow_zero_prefix)` into a type whose maximum is `max`:
the longest run of digits, refused when it is empty, longer than `max_digits`, worth more than
`max`, or, without `allow_zero_prefix`, longer than one digit and led by `0`. The run's values grow
digit by digit, so `core`'s per-digit overflow check refuses exactly the runs worth more than
`max`. -/
def readNumber (digit : Std.U8 → Option Nat) (radix : Nat) (maxDigits : Option Nat)
    (zeroPrefix : Bool) (max : Nat) (l : List Std.U8) : Option (Nat × List Std.U8) :=
  let (ds, rest) := digitRun digit l
  if ds = [] then none
  else if (match maxDigits with | some m => decide (m < ds.length) | none => false) then none
  else if max < digitsValue radix ds then none
  else if !zeroPrefix && decide (ds.head? = some 0) && decide (1 < ds.length) then none
  else some (digitsValue radix ds, rest)

/-- `Parser::read_ipv4_addr`: four octets `read_number(10, Some(3), false)` into `u8`, separated by
`.`. The input may go on after them. -/
def readIpv4 (l : List Std.U8) : Option ((Nat × Nat × Nat × Nat) × List Std.U8) := do
  let (a, l) ← readNumber decDigit 10 (some 3) false 255 l
  let l ← readChar 0x2E l
  let (b, l) ← readNumber decDigit 10 (some 3) false 255 l
  let l ← readChar 0x2E l
  let (c, l) ← readNumber decDigit 10 (some 3) false 255 l
  let l ← readChar 0x2E l
  let (d, l) ← readNumber decDigit 10 (some 3) false 255 l
  some ((a, b, c, d), l)

/-- `read_groups` of `Parser::read_ipv6_addr` with `k` of `limit` slots left, the next at index
`i`: at each index short of the last two-group window it first tries a `:`-separated IPv4 address
(two groups, and stop), then a `:`-separated group `read_number(16, Some(4), true)` into `u16`; it
stops at the first that fails. It returns the groups, whether an IPv4 address ended them, and the
rest. -/
def readGroups (limit : Nat) : Nat → Nat → List Std.U8 → List Nat × Bool × List Std.U8
  | 0, _, l => ([], false, l)
  | k + 1, i, l =>
    let sep : Option (List Std.U8) := if 0 < i then readChar 0x3A l else some l
    let v4 := if i + 1 < limit then sep.bind readIpv4 else none
    match v4 with
    | some ((a, b, c, d), l') => ([a * 256 + b, c * 256 + d], true, l')
    | none =>
      match sep.bind (readNumber hexDigit 16 (some 4) true 65535) with
      | none => ([], false, l)
      | some (g, l') => let (gs, f, r) := readGroups limit k (i + 1) l'; (g :: gs, f, r)

/-- `Parser::read_ipv6_addr`: up to eight groups; fewer must not end in an IPv4 address and must be
followed by `::` and up to `7 - head` more groups, the `::` standing for the zero groups between. -/
def readIpv6 (l : List Std.U8) : Option (List Nat × List Std.U8) :=
  let (head, v4, l) := readGroups 8 8 0 l
  if head.length = 8 then some (head, l)
  else if v4 then none
  else do
    let l ← readChar 0x3A l
    let l ← readChar 0x3A l
    let (tail, _, l) := readGroups (7 - head.length) (7 - head.length) 0 l
    some (head ++ List.replicate (8 - head.length - tail.length) 0 ++ tail, l)

/-- `Parser::read_port`: `:` then `read_number(10, None, true)` into `u16`. -/
def readPort (l : List Std.U8) : Option (Nat × List Std.U8) := do
  let l ← readChar 0x3A l
  readNumber decDigit 10 none true 65535 l

/-- `Parser::read_socket_addr_v4`: an IPv4 address and a port. -/
def readSocketV4 (l : List Std.U8) :
    Option (((Nat × Nat × Nat × Nat) × Nat) × List Std.U8) := do
  let (ip, l) ← readIpv4 l
  let (port, l) ← readPort l
  some ((ip, port), l)

/-- `Parser::read_socket_addr_v6`: `[`, an IPv6 address, an optional `%` and scope id
`read_number(10, None, true)` into `u32` (0 when it fails to parse), `]`, and a port. -/
def readSocketV6 (l : List Std.U8) : Option ((List Nat × Nat × Nat) × List Std.U8) := do
  let l ← readChar 0x5B l
  let (ip, l) ← readIpv6 l
  let scope? := (readChar 0x25 l).bind (readNumber decDigit 10 none true 4294967295)
  let (scope, l) := match scope? with
    | some (s, l') => (s, l')
    | none => (0, l)
  let l ← readChar 0x5D l
  let (port, l) ← readPort l
  some ((ip, scope, port), l)

/-- An octet from a number below 256. -/
def octet (n : Nat) : Std.U8 := ⟨BitVec.ofNat 8 n⟩

/-- The `Ipv4Addr` with these octets, most significant first. -/
def ipv4Of (o : Nat × Nat × Nat × Nat) : core.net.ip_addr.Ipv4Addr :=
  ⟨Array.make 4#usize [octet o.1, octet o.2.1, octet o.2.2.1, octet o.2.2.2]⟩

/-- The `Ipv6Addr` with these eight 16-bit groups, most significant first (`Ipv6Addr::new`). -/
def ipv6Of (gs : List Nat) : core.net.ip_addr.Ipv6Addr :=
  ⟨Array.make 16#usize (List.ofFn fun (j : Fin 16) =>
    let g := gs.getD (j.val / 2) 0
    octet (if j.val % 2 = 0 then g / 256 else g % 256)) (by simp)⟩

/-- `Parser::parse_with`: the parse's value when it consumed the whole input, and
`AddrParseError(kind)` otherwise. -/
def parseWith {α : Type _} (r : Option (α × List Std.U8)) (kind : core.net.parser.AddrKind) :
    core.result.Result α core.net.parser.AddrParseError :=
  match r with
  | some (a, []) => .Ok a
  | _ => .Err ⟨kind⟩

/-- `Parser::read_ip_addr`: an IPv4 address, or else an IPv6 address. -/
def readIp (l : List Std.U8) : Option (core.net.ip_addr.IpAddr × List Std.U8) :=
  match readIpv4 l with
  | some (v4, l') => some (.V4 (ipv4Of v4), l')
  | none => (readIpv6 l).map fun (g, l') => (.V6 (ipv6Of g), l')

/-- The `SocketAddrV4` a `readSocketV4` parse gives. -/
def socketV4Of (p : (Nat × Nat × Nat × Nat) × Nat) : core.net.socket_addr.SocketAddrV4 :=
  ⟨ipv4Of p.1, ⟨BitVec.ofNat 16 p.2⟩⟩

/-- `Parser::read_socket_addr`: an IPv4 socket address, or else an IPv6 one, whose flow label is
0 (`SocketAddrV6::new(ip, port, 0, scope_id)`). -/
def readSocket (l : List Std.U8) : Option (core.net.socket_addr.SocketAddr × List Std.U8) :=
  match readSocketV4 l with
  | some (p, l') => some (.V4 (socketV4Of p), l')
  | none => (readSocketV6 l).map fun ((g, scope, port), l') =>
    (.V6 ⟨ipv6Of g, ⟨BitVec.ofNat 16 port⟩, 0#u32, ⟨BitVec.ofNat 32 scope⟩⟩, l')

/-! ### Comparisons -/

/-- Item-by-item `==` of two lists, from the front, stopping at the first difference; lists of
different lengths differ. -/
def listEq {T U : Type _} (inst : core.cmp.PartialEq T U) : List T → List U → Result Bool
  | [], [] => ok true
  | a :: l, b :: m => do
    let e ← inst.eq a b
    if e then listEq inst l m else ok false
  | _, _ => ok false

/-- The lexicographic order of two byte strings: the first differing byte decides, and a proper
prefix is less. -/
def bytesCmp : List Std.U8 → List Std.U8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: l, b :: m => if a.val < b.val then .lt else if b.val < a.val then .gt else bytesCmp l m

/-! ### `str` slicing -/

/-- `str::is_char_boundary`: 0, the length, or an index whose byte starts a UTF-8 sequence (is not
a continuation byte 0x80..=0xBF); an index past the length is not. -/
def isCharBoundary (s : Str) (n : Nat) : Bool :=
  n == 0 || n == s.length || (match s.val[n]? with
    | some b => b.val < 0x80 || 0xC0 ≤ b.val
    | none => false)

/-- The bytes `a..b` of `s`. -/
def strRange (s : Str) (a b : Nat) : Str :=
  Slice.from ((s.val.drop a).take (b - a)) (by
    simp only [List.length_take, List.length_drop]; have := s.property; omega)

/-- The bytes `a..` of `s`. -/
def strFrom (s : Str) (a : Nat) : Str :=
  Slice.from (s.val.drop a) (by simp only [List.length_drop]; have := s.property; omega)

/-- `s` with the bytes from `a` on overwritten by `t`'s, the write-back of a mutable sub-`str`. -/
def strWrite (s : Str) (a : Nat) (t : Str) : Str :=
  Slice.from (List.setSlice! s.val a t.val) (by
    simp only [List.length_setSlice!]; exact Slice.property s)

/-- `a..b` is a valid `str` range of `s`: `a <= b` and both ends are character boundaries. -/
def rangeOk (s : Str) (a b : Nat) : Bool :=
  decide (a ≤ b) && isCharBoundary s a && isCharBoundary s b

/-- `RangeInclusive::into_slice_range`: `start..end + 1`, or `end + 1..end + 1` once the range is
exhausted. -/
def inclusiveBounds (r : core.ops.range.RangeInclusive Std.Usize) : Nat × Nat :=
  (if r.exhausted then r.end.val + 1 else r.start.val, r.end.val + 1)

end stdModel

open stdModel

/-! ### Comparisons -/

/-- [core::cmp::impls::{impl core::cmp::PartialEq<bool> for bool}::ne]: `a != b`, as Rust's
`bool` defines it. -/
@[rust_fun "core::cmp::impls::{core::cmp::PartialEq<bool, bool>}::ne"]
def Bool.Insts.CoreCmpPartialEqBool.ne (a b : Bool) : Result Bool := ok (a != b)

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::eq]: `a.0 == b.0 && a.1 == b.1`,
as the tuple macro writes it: the second fields are compared only when the first are equal. -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq
    {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
    (cmpPartialEqInst1 : core.cmp.PartialEq T T) (a b : U × T) : Result Bool := do
  let e ← cmpPartialEqInst.eq a.1 b.1
  if e then cmpPartialEqInst1.eq a.2 b.2 else ok false

/-- [core::tuple::{impl core::cmp::PartialEq<(U, T)> for (U, T)}::ne]: `a.0 != b.0 || a.1 != b.1`,
as the tuple macro writes it, with the fields' own `ne`: the second fields are compared only when
the first are not unequal. -/
@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::ne"]
def Pair.Insts.CoreCmpPartialEqPair.ne
    {U : Type _} {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq U U)
    (cmpPartialEqInst1 : core.cmp.PartialEq T T) (a b : U × T) : Result Bool := do
  let n ← cmpPartialEqInst.ne a.1 b.1
  if n then ok true else cmpPartialEqInst1.ne a.2 b.2

/-- [core::cmp::impls::{impl core::cmp::Ord for &'_0 A}::cmp]: `Ord` on `&A` is `A`'s `cmp` of the
referents; a shared reference is the value in the extraction. -/
@[rust_fun "core::cmp::impls::{core::cmp::Ord<&'0 @A>}::cmp"]
def Shared0A.Insts.CoreCmpOrd.cmp {A : Type _} (OrdInst : core.cmp.Ord A) (a b : A) :
    Result Ordering :=
  OrdInst.cmp a b

/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne]: true unless the
lengths match and every pair of items is `==`. `core` turns the slice into an array
(`try_into`, `Err` and so `true` when the lengths differ) and compares the two as slices
(`SlicePartialEq::equal`): the items from the front, stopping at the first that differ, and `ne`
is the negation. -/
@[rust_fun "core::array::equality::{core::cmp::PartialEq<[@T], [@U; @N]>}::ne"]
def Slice.Insts.CoreCmpPartialEqArray.ne
    {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst : core.cmp.PartialEq T U)
    (s : Slice T) (a : Array U N) : Result Bool :=
  if s.val.length = a.val.length then do
    let e ← listEq cmpPartialEqInst s.val a.val
    ok (!e)
  else ok true

/-- [core::str::traits::{impl core::cmp::PartialOrd<str> for str}::partial_cmp]:
`Some(self.cmp(other))`, and `str`'s `Ord` is the lexicographic order of the UTF-8 bytes
(`self.as_bytes().cmp(other.as_bytes())`). -/
@[rust_fun "core::str::traits::{core::cmp::PartialOrd<str, str>}::partial_cmp"]
def Str.Insts.CoreCmpPartialOrdStr.partial_cmp (a b : Str) : Result (Option Ordering) :=
  ok (some (bytesCmp a.val b.val))

/-- [core::cmp::{impl core::cmp::PartialEq<core::cmp::Ordering> for core::cmp::Ordering}::eq]: the
derived `==` of a field-less enum, true exactly for the same variant. -/
@[rust_fun
  "core::cmp::{core::cmp::PartialEq<core::cmp::Ordering, core::cmp::Ordering>}::eq"]
def core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq (a b : Ordering) : Result Bool :=
  ok (decide (a = b))

/-- [core::option::{impl core::cmp::Eq for core::option::Option<T>}::assert_fields_are_eq]: the
derived `Eq`'s compile-time check, which does nothing at run time. -/
@[rust_fun
  "core::option::{core::cmp::Eq<core::option::Option<@T>>}::assert_fields_are_eq"]
def core.option.Option.Insts.CoreCmpEq.assert_fields_are_eq
    {T : Type _} (_cmpEqInst : core.cmp.Eq T) (_o : Option T) : Result Unit :=
  ok ()

/-- [core::option::{impl core::cmp::Ord for core::option::Option<T>}::cmp]: `None` is less than any
`Some`, and two `Some`s compare by `T`'s `cmp`, as Rust documents for `Option`'s `Ord`. -/
@[rust_fun "core::option::{core::cmp::Ord<core::option::Option<@T>>}::cmp"]
def core.option.Option.Insts.CoreCmpOrd.cmp
    {T : Type _} (cmpOrdInst : core.cmp.Ord T) (a b : Option T) : Result Ordering :=
  match a, b with
  | some x, some y => cmpOrdInst.cmp x y
  | some _, none => ok .gt
  | none, some _ => ok .lt
  | none, none => ok .eq

/-- [core::option::{impl core::cmp::PartialOrd<core::option::Option<T>> for core::option::Option<T>}::partial_cmp]:
`None` is less than any `Some`, and two `Some`s compare by `T`'s `partial_cmp`, as `core`'s
`match (self, other)` writes it. -/
@[rust_fun
  "core::option::{core::cmp::PartialOrd<core::option::Option<@T>, core::option::Option<@T>>}::partial_cmp"]
def core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
    {T : Type _} (cmpPartialOrdInst : core.cmp.PartialOrd T T) (a b : Option T) :
    Result (Option Ordering) :=
  match a, b with
  | some x, some y => cmpPartialOrdInst.partial_cmp x y
  | some _, none => ok (some .gt)
  | none, some _ => ok (some .lt)
  | none, none => ok (some .eq)

/-- [core::net::socket_addr::{impl core::clone::Clone for core::net::socket_addr::SocketAddrV4}::clone]:
`SocketAddrV4` is `Copy`, and `clone` returns the same address. -/
@[rust_fun
  "core::net::socket_addr::{core::clone::Clone<core::net::socket_addr::SocketAddrV4>}::clone"]
def core.net.socket_addr.SocketAddrV4.Insts.CoreCloneClone.clone
    (a : core.net.socket_addr.SocketAddrV4) : Result core.net.socket_addr.SocketAddrV4 :=
  ok a

/-- [core::net::socket_addr::{impl core::cmp::PartialEq<core::net::socket_addr::SocketAddrV4> for core::net::socket_addr::SocketAddrV4}::eq]:
the derived `==`: the same octets and the same port. -/
@[rust_fun
  "core::net::socket_addr::{core::cmp::PartialEq<core::net::socket_addr::SocketAddrV4, core::net::socket_addr::SocketAddrV4>}::eq"]
def core.net.socket_addr.SocketAddrV4.Insts.CoreCmpPartialEqSocketAddrV4.eq
    (a b : core.net.socket_addr.SocketAddrV4) : Result Bool :=
  ok (decide (a.ip.octets = b.ip.octets ∧ a.port = b.port))

/-- [alloc::collections::btree::set::{impl core::default::Default for alloc::collections::btree::set::BTreeSet<T, alloc::alloc::Global>}::default]:
`BTreeSet::new()`, the empty set. -/
@[rust_fun
  "alloc::collections::btree::set::{core::default::Default<alloc::collections::btree::set::BTreeSet<@T, alloc::alloc::Global>>}::default"]
def alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default (T : Type _) :
    Result (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) :=
  ok ⟨[]⟩

/-! ### `Iterator::rposition` -/

/-- The items `next` gives from `it`, in order, until it gives `None`. The extraction's iterators
are values, so reading them from a copy leaves `it` as it is. -/
def stdModel.iterItems {Self Item : Type _} (inst : core.iter.traits.iterator.Iterator Self Item)
    (it : Self) : Result (List Item) :=
  loop (fun (st : Self × List Item) => do
    let (it, acc) := st
    let (o, it') ← inst.next it
    match o with
    | none => ok (.done acc.reverse)
    | some x => ok (.cont (it', x :: acc))) (it, [])

/-- `n` calls of `next_back`, their items dropped. -/
def stdModel.nextBackN {Self Item : Type _}
    (inst : core.iter.traits.double_ended.DoubleEndedIterator Self Item) :
    Nat → Self → Result Self
  | 0, it => ok it
  | n + 1, it => do
    let (_, it') ← inst.next_back it
    stdModel.nextBackN inst n it'

/-- `try_rfold`'s loop in `rposition`: the items from the back, the counter `i` one past the
index of the next; each item takes one from `i` and the predicate's acceptance stops with `i`. -/
def stdModel.rpositionFrom {T P : Type _} (inst : core.ops.function.FnMut P T Bool) :
    List T → P → Nat → Result (Option Nat)
  | [], _, _ => ok none
  | x :: rest, p, i => do
    let (accepted, p') ← inst.call_mut p x
    if accepted then ok (some (i - 1)) else stdModel.rpositionFrom inst rest p' (i - 1)

/-- [core::iter::traits::iterator::Iterator::rposition]: the trait's default,
`let n = self.len(); self.try_rfold(n, |i, x| { let i = i - 1; if predicate(x) { Break(i) } else
{ Continue(i) } }).break_value()`. It calls the predicate on the items from the back and returns
the index, counted from the front, of the first it accepts, having taken the items from the back
up to and including it; `None` with every item taken. `len` is the number of items left
(`ExactSizeIterator`'s contract), which this model counts with `next` on a copy, and the items the
predicate sees are those, since Aeneas gives the trait records separate item types. An index past
`usize::MAX` would need a `len` that no `usize` holds, and the model fails there. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::rposition"]
def core.iter.traits.iterator.Iterator.rposition.default
    {Self : Type _} {P : Type _} {Clause0_Item : Type _} {Clause2_Clause0_Item : Type _}
    {Clause3_Clause0_Item : Type _}
    (IteratorInst : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (opsfunctionFnMutPTupleClause0_ItemBoolInst : core.ops.function.FnMut P Clause0_Item Bool)
    (_exact_sizeExactSizeIteratorInst :
      core.iter.traits.exact_size.ExactSizeIterator Self Clause2_Clause0_Item)
    (double_endedDoubleEndedIteratorInst :
      core.iter.traits.double_ended.DoubleEndedIterator Self Clause3_Clause0_Item)
    (it : Self) (p : P) : Result ((Option Std.Usize) × Self) := do
  let items ← stdModel.iterItems IteratorInst it
  let found ← stdModel.rpositionFrom opsfunctionFnMutPTupleClause0_ItemBoolInst items.reverse p
    items.length
  match found with
  | none =>
    let it' ← stdModel.nextBackN double_endedDoubleEndedIteratorInst items.length it
    ok (none, it')
  | some i =>
    if h : i ≤ Usize.max then
      let it' ← stdModel.nextBackN double_endedDoubleEndedIteratorInst (items.length - i) it
      ok (some (Usize.ofNatCore i (by scalar_tac)), it')
    else fail .panic

/-! ### `FromStr` for integers -/

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u8}::from_str]:
`u8::from_str_radix(s, 10)`: an optional `+`, then ASCII digits; `Empty` for `""`, `InvalidDigit`
for a lone sign or any other byte, `PosOverflow` past 255, the first met from the left. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u8, core::num::error::ParseIntError>}::from_str"]
def U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U8 core.num.error.ParseIntError) :=
  ok (intResult (fun n => ⟨BitVec.ofNat _ n⟩) (parseUnsignedDec 255 s.val))

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u16}::from_str]:
`u16::from_str_radix(s, 10)`, as for `u8` with the maximum 65535. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u16, core::num::error::ParseIntError>}::from_str"]
def U16.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U16 core.num.error.ParseIntError) :=
  ok (intResult (fun n => ⟨BitVec.ofNat _ n⟩) (parseUnsignedDec 65535 s.val))

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u32}::from_str]:
`u32::from_str_radix(s, 10)`, as for `u8` with the maximum 4294967295. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u32, core::num::error::ParseIntError>}::from_str"]
def U32.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U32 core.num.error.ParseIntError) :=
  ok (intResult (fun n => ⟨BitVec.ofNat _ n⟩) (parseUnsignedDec 4294967295 s.val))

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for u64}::from_str]:
`u64::from_str_radix(s, 10)`, as for `u8` with the maximum 18446744073709551615. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<u64, core::num::error::ParseIntError>}::from_str"]
def U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.U64 core.num.error.ParseIntError) :=
  ok (intResult (fun n => ⟨BitVec.ofNat _ n⟩) (parseUnsignedDec 18446744073709551615 s.val))

/-- [core::num::{impl core::str::traits::FromStr<core::num::error::ParseIntError> for i32}::from_str]:
`i32::from_str_radix(s, 10)`: an optional `+` or `-`, then ASCII digits; `Empty` for `""`,
`InvalidDigit` for a lone sign or any other byte, `PosOverflow` past 2147483647 and `NegOverflow`
below -2147483648, the first met from the left. -/
@[rust_fun
  "core::num::{core::str::traits::FromStr<i32, core::num::error::ParseIntError>}::from_str"]
def I32.Insts.CoreStrTraitsFromStrParseIntError.from_str (s : Str) :
    Result (core.result.Result Std.I32 core.num.error.ParseIntError) :=
  ok (intResult (fun n => ⟨BitVec.ofInt _ n⟩) (parseSignedDec 2147483647 s.val))

/-! ### `FromStr` for network addresses -/

/-- [core::net::parser::{impl core::str::traits::FromStr<core::net::parser::AddrParseError> for core::net::ip_addr::Ipv4Addr}::from_str]:
`Ipv4Addr::parse_ascii(s.as_bytes())`: `AddrParseError(Ipv4)` for more than 15 bytes, else four
`.`-separated decimal octets, each one to three digits, at most 255, with no leading `0` unless it
is the only digit, and nothing after them. -/
@[rust_fun
  "core::net::parser::{core::str::traits::FromStr<core::net::ip_addr::Ipv4Addr, core::net::parser::AddrParseError>}::from_str"]
def core.net.ip_addr.Ipv4Addr.Insts.CoreStrTraitsFromStrAddrParseError.from_str (s : Str) :
    Result (core.result.Result core.net.ip_addr.Ipv4Addr core.net.parser.AddrParseError) :=
  if 15 < s.length then ok (.Err ⟨.Ipv4⟩)
  else ok (parseWith ((readIpv4 s.val).map fun (o, l) => (ipv4Of o, l)) .Ipv4)

/-- [core::net::parser::{impl core::str::traits::FromStr<core::net::parser::AddrParseError> for core::net::ip_addr::IpAddr}::from_str]:
`IpAddr::parse_ascii(s.as_bytes())`: an IPv4 address as `Ipv4Addr` reads it, or else an IPv6
address (eight groups of one to four hex digits, one `::` for one or more zero groups, an IPv4
address in the last two groups), with nothing after it; `AddrParseError(Ip)` otherwise. -/
@[rust_fun
  "core::net::parser::{core::str::traits::FromStr<core::net::ip_addr::IpAddr, core::net::parser::AddrParseError>}::from_str"]
def core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str (s : Str) :
    Result (core.result.Result core.net.ip_addr.IpAddr core.net.parser.AddrParseError) :=
  ok (parseWith (readIp s.val) .Ip)

/-- [core::net::parser::{impl core::str::traits::FromStr<core::net::parser::AddrParseError> for core::net::socket_addr::SocketAddrV4}::from_str]:
`SocketAddrV4::parse_ascii(s.as_bytes())`: an IPv4 address, `:`, and a decimal port of any number
of digits (leading zeros allowed) worth at most 65535, with nothing after it;
`AddrParseError(SocketV4)` otherwise. -/
@[rust_fun
  "core::net::parser::{core::str::traits::FromStr<core::net::socket_addr::SocketAddrV4, core::net::parser::AddrParseError>}::from_str"]
def core.net.socket_addr.SocketAddrV4.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (s : Str) :
    Result (core.result.Result core.net.socket_addr.SocketAddrV4 core.net.parser.AddrParseError) :=
  ok (parseWith ((readSocketV4 s.val).map fun (p, l) => (socketV4Of p, l)) .SocketV4)

/-- [core::net::parser::{impl core::str::traits::FromStr<core::net::parser::AddrParseError> for core::net::socket_addr::SocketAddr}::from_str]:
`SocketAddr::parse_ascii(s.as_bytes())`: an IPv4 socket address, or else `[`, an IPv6 address, an
optional `%` and decimal scope id (0 when absent or unparsable), `]` and a port, with nothing
after it; the flow label is 0. `AddrParseError(Socket)` otherwise. -/
@[rust_fun
  "core::net::parser::{core::str::traits::FromStr<core::net::socket_addr::SocketAddr, core::net::parser::AddrParseError>}::from_str"]
def core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str (s : Str) :
    Result (core.result.Result core.net.socket_addr.SocketAddr core.net.parser.AddrParseError) :=
  ok (parseWith (readSocket s.val) .Socket)

/-! ### `str` slicing by `a..b` -/

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get]:
the bytes `start..end` when `start <= end` and both are character boundaries, `None` otherwise. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (r : core.ops.range.Range Std.Usize) (s : Str) : Result (Option Str) :=
  if rangeOk s r.start.val r.end.val then ok (some (strRange s r.start.val r.end.val))
  else ok none

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_mut]:
`get`'s sub-`str`, and the write-back that puts its bytes back from `start`. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (r : core.ops.range.Range Std.Usize) (s : Str) :
    Result ((Option Str) × (Option Str → Str)) :=
  if rangeOk s r.start.val r.end.val then
    ok (some (strRange s r.start.val r.end.val), fun s' => match s' with
      | none => s
      | some s' => strWrite s r.start.val s')
  else ok (none, fun _ => s)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked]:
works on a raw pointer that this model has no heap for; it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    (_ : core.ops.range.Range Std.Usize) (_ : ConstRawPtr Str) : Result (ConstRawPtr Str) :=
  fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::get_unchecked_mut]:
works on a raw pointer that this model has no heap for; it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
    (_ : core.ops.range.Range Std.Usize) (_ : MutRawPtr Str) : Result (MutRawPtr Str) :=
  fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index]:
`get`'s sub-`str`; it panics (`slice_error_fail`) where `get` gives `None`. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (r : core.ops.range.Range Std.Usize) (s : Str) : Result Str :=
  if rangeOk s r.start.val r.end.val then ok (strRange s r.start.val r.end.val)
  else fail .panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::Range<usize>}::index_mut]:
`index`'s sub-`str` and its write-back; it panics where `get` gives `None`. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (r : core.ops.range.Range Std.Usize) (s : Str) : Result (Str × (Str → Str)) :=
  if rangeOk s r.start.val r.end.val then
    ok (strRange s r.start.val r.end.val, fun s' => strWrite s r.start.val s')
  else fail .panic

/-! ### `str` slicing by `a..` -/

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get]:
the bytes from `start` on when `start` is a character boundary, `None` otherwise. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) : Result (Option Str) :=
  if isCharBoundary s r.start.val then ok (some (strFrom s r.start.val)) else ok none

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_mut]:
`get`'s sub-`str`, and the write-back that puts its bytes back from `start`. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) :
    Result ((Option Str) × (Option Str → Str)) :=
  if isCharBoundary s r.start.val then
    ok (some (strFrom s r.start.val), fun s' => match s' with
      | none => s
      | some s' => strWrite s r.start.val s')
  else ok (none, fun _ => s)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked]:
works on a raw pointer that this model has no heap for; it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    (_ : core.ops.range.RangeFrom Std.Usize) (_ : ConstRawPtr Str) : Result (ConstRawPtr Str) :=
  fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::get_unchecked_mut]:
works on a raw pointer that this model has no heap for; it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
    (_ : core.ops.range.RangeFrom Std.Usize) (_ : MutRawPtr Str) : Result (MutRawPtr Str) :=
  fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index]:
`get`'s sub-`str`; it panics (`slice_error_fail`) where `get` gives `None`. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) : Result Str :=
  if isCharBoundary s r.start.val then ok (strFrom s r.start.val) else fail .panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeFrom<usize>}::index_mut]:
`index`'s sub-`str` and its write-back; it panics where `get` gives `None`. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) : Result (Str × (Str → Str)) :=
  if isCharBoundary s r.start.val then
    ok (strFrom s r.start.val, fun s' => strWrite s r.start.val s')
  else fail .panic

/-! ### `str` slicing by `a..=b` -/

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeInclusive<usize>}::get]:
`None` when `end == usize::MAX`, else `into_slice_range().get(s)`, the range `start..end + 1`
(`end + 1..end + 1` once exhausted). An `end` of `usize::MAX` makes `end + 1` pass every `str`'s
length, which is not a character boundary, so the `a..b` check gives that `None` too. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeInclusive<usize>, str, str>}::get"]
def core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (r : core.ops.range.RangeInclusive Std.Usize) (s : Str) : Result (Option Str) :=
  let (a, b) := inclusiveBounds r
  if rangeOk s a b then ok (some (strRange s a b)) else ok none

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeInclusive<usize>}::get_mut]:
`get`'s sub-`str`, and the write-back that puts its bytes back from the range's start. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeInclusive<usize>, str, str>}::get_mut"]
def core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (r : core.ops.range.RangeInclusive Std.Usize) (s : Str) :
    Result ((Option Str) × (Option Str → Str)) :=
  let (a, b) := inclusiveBounds r
  if rangeOk s a b then
    ok (some (strRange s a b), fun s' => match s' with
      | none => s
      | some s' => strWrite s a s')
  else ok (none, fun _ => s)

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeInclusive<usize>}::get_unchecked]:
works on a raw pointer that this model has no heap for; it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeInclusive<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    (_ : core.ops.range.RangeInclusive Std.Usize) (_ : ConstRawPtr Str) :
    Result (ConstRawPtr Str) :=
  fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeInclusive<usize>}::get_unchecked_mut]:
works on a raw pointer that this model has no heap for; it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeInclusive<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
    (_ : core.ops.range.RangeInclusive Std.Usize) (_ : MutRawPtr Str) :
    Result (MutRawPtr Str) :=
  fail .undef

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeInclusive<usize>}::index]:
`get`'s sub-`str`; it panics where `get` gives `None` (`str_index_overflow_fail` for an `end` of
`usize::MAX`, `slice_error_fail` otherwise). -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeInclusive<usize>, str, str>}::index"]
def core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (r : core.ops.range.RangeInclusive Std.Usize) (s : Str) : Result Str :=
  let (a, b) := inclusiveBounds r
  if rangeOk s a b then ok (strRange s a b) else fail .panic

/-- [core::str::traits::{impl core::slice::index::SliceIndex<str, str> for core::ops::range::RangeInclusive<usize>}::index_mut]:
`index`'s sub-`str` and its write-back; it panics where `get` gives `None`. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeInclusive<usize>, str, str>}::index_mut"]
def core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (r : core.ops.range.RangeInclusive Std.Usize) (s : Str) : Result (Str × (Str → Str)) :=
  let (a, b) := inclusiveBounds r
  if rangeOk s a b then ok (strRange s a b, fun s' => strWrite s a s') else fail .panic

/-! ### Checks on concrete inputs -/

section checks

/-- `"aé"`: `a`, then `é` as the two bytes 0xC3 0xA9. -/
def stdModel.aAcute : Str := Slice.from [97#u8, 195#u8, 169#u8] (by simp; scalar_tac)

/-- `"é"`. -/
def stdModel.acute : Str := Slice.from [195#u8, 169#u8] (by simp; scalar_tac)

-- bool, tuples, `Ord` on references, `Ordering`, `Option`
example : Bool.Insts.CoreCmpPartialEqBool.ne true false = ok true := rfl
example : Bool.Insts.CoreCmpPartialEqBool.ne true true = ok false := rfl
example : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqBool core.cmp.PartialEqBool
    (true, false) (true, false) = ok true := by
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqBool.eq]
example : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqBool core.cmp.PartialEqBool
    (true, false) (true, true) = ok false := by
  simp [Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqBool.eq]
example : Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqBool core.cmp.PartialEqBool
    (true, false) (false, false) = ok true := by
  simp [Pair.Insts.CoreCmpPartialEqPair.ne, core.cmp.impls.PartialEqBool.eq]
example : Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqBool core.cmp.PartialEqBool
    (true, false) (true, false) = ok false := by
  simp [Pair.Insts.CoreCmpPartialEqPair.ne, core.cmp.impls.PartialEqBool.eq]
example : core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq .lt .lt = ok true := rfl
example : core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq .lt .gt = ok false := rfl
example : core.option.Option.Insts.CoreCmpEq.assert_fields_are_eq
    ({ partialEqInst := core.cmp.PartialEqBool } : core.cmp.Eq Bool) (some true) = ok () := rfl

/-- `Ord` on `bool`, `false < true`, for the checks. -/
def stdModel.boolOrd : core.cmp.Ord Bool where
  eqInst := { partialEqInst := core.cmp.PartialEqBool }
  partialOrdInst := {
    partialEqInst := core.cmp.PartialEqBool
    partial_cmp := fun a b => ok (some (compare a b)) }
  cmp := fun a b => ok (compare a b)

example : Shared0A.Insts.CoreCmpOrd.cmp stdModel.boolOrd false true = ok .lt := rfl
example : Shared0A.Insts.CoreCmpOrd.cmp stdModel.boolOrd true true = ok .eq := rfl
example : core.option.Option.Insts.CoreCmpOrd.cmp stdModel.boolOrd none (some false) = ok .lt :=
  rfl
example : core.option.Option.Insts.CoreCmpOrd.cmp stdModel.boolOrd (some true) (some false) =
    ok .gt := rfl
example : core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
    stdModel.boolOrd.partialOrdInst (some false) none = ok (some .gt) := rfl
example : core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
    stdModel.boolOrd.partialOrdInst (some false) (some false) = ok (some .eq) := rfl

-- `[T] != [U; N]`, `str` order
example : Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqBool
    (Slice.from [true, false] (by simp; scalar_tac)) (Array.make 2#usize [true, false]) =
    ok false := by
  unfold Slice.Insts.CoreCmpPartialEqArray.ne
  rw [if_pos (by decide +kernel)]
  show (do let e ← listEq core.cmp.PartialEqBool [true, false] [true, false]; ok (!e)) = ok false
  simp [listEq, core.cmp.PartialEqBool, core.cmp.impls.PartialEqBool.eq]
example : Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqBool
    (Slice.from [true] (by simp; scalar_tac)) (Array.make 2#usize [true, false]) = ok true := rfl
example : Str.Insts.CoreCmpPartialOrdStr.partial_cmp (asciiStr "ab") (asciiStr "abc") =
    ok (some .lt) := rfl
example : Str.Insts.CoreCmpPartialOrdStr.partial_cmp (asciiStr "b") (asciiStr "abc") =
    ok (some .gt) := rfl

-- `SocketAddrV4`, `BTreeSet`
example : core.net.socket_addr.SocketAddrV4.Insts.CoreCmpPartialEqSocketAddrV4.eq
    ⟨ipv4Of (1, 2, 3, 4), 80#u16⟩ ⟨ipv4Of (1, 2, 3, 4), 80#u16⟩ = ok true := by
  simp [core.net.socket_addr.SocketAddrV4.Insts.CoreCmpPartialEqSocketAddrV4.eq]
example : core.net.socket_addr.SocketAddrV4.Insts.CoreCmpPartialEqSocketAddrV4.eq
    ⟨ipv4Of (1, 2, 3, 4), 80#u16⟩ ⟨ipv4Of (1, 2, 3, 4), 81#u16⟩ = ok false := by
  simp [core.net.socket_addr.SocketAddrV4.Insts.CoreCmpPartialEqSocketAddrV4.eq]
example : core.net.socket_addr.SocketAddrV4.Insts.CoreCloneClone.clone
    ⟨ipv4Of (1, 2, 3, 4), 80#u16⟩ = ok ⟨ipv4Of (1, 2, 3, 4), 80#u16⟩ := rfl
example : alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default Bool =
    ok ⟨[]⟩ := rfl

-- integers
example : U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "+255") =
    ok (.Ok 255#u8) := rfl
example : U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "256") =
    ok (.Err ⟨.PosOverflow⟩) := rfl
example : U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "") =
    ok (.Err ⟨.Empty⟩) := rfl
example : U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "+") =
    ok (.Err ⟨.InvalidDigit⟩) := rfl
example : U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "-0") =
    ok (.Err ⟨.InvalidDigit⟩) := rfl
example : U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "2x9") =
    ok (.Err ⟨.InvalidDigit⟩) := rfl
example : U8.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "999x") =
    ok (.Err ⟨.PosOverflow⟩) := rfl
example : U16.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "65535") =
    ok (.Ok 65535#u16) := rfl
example : U16.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "65536") =
    ok (.Err ⟨.PosOverflow⟩) := rfl
example : U32.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "0004294967295") =
    ok (.Ok 4294967295#u32) := rfl
example : U32.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "4294967296") =
    ok (.Err ⟨.PosOverflow⟩) := rfl
example : U64.Insts.CoreStrTraitsFromStrParseIntError.from_str
    (asciiStr "18446744073709551615") = ok (.Ok 18446744073709551615#u64) := rfl
example : U64.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr " 1") =
    ok (.Err ⟨.InvalidDigit⟩) := rfl
example : I32.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "-2147483648") =
    ok (.Ok ⟨BitVec.ofInt 32 (-2147483648)⟩) := rfl
example : I32.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "+2147483647") =
    ok (.Ok 2147483647#i32) := rfl
example : I32.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "-2147483649") =
    ok (.Err ⟨.NegOverflow⟩) := rfl
example : I32.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "2147483648") =
    ok (.Err ⟨.PosOverflow⟩) := rfl
example : I32.Insts.CoreStrTraitsFromStrParseIntError.from_str (asciiStr "-") =
    ok (.Err ⟨.InvalidDigit⟩) := rfl

-- addresses
example : core.net.ip_addr.Ipv4Addr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "192.168.0.1") = ok (.Ok (ipv4Of (192, 168, 0, 1))) := rfl
example : core.net.ip_addr.Ipv4Addr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "192.168.0.01") = ok (.Err ⟨.Ipv4⟩) := rfl
example : core.net.ip_addr.Ipv4Addr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "1.2.3.256") = ok (.Err ⟨.Ipv4⟩) := rfl
example : core.net.ip_addr.Ipv4Addr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "1.2.3") = ok (.Err ⟨.Ipv4⟩) := rfl
example : core.net.ip_addr.Ipv4Addr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "1.2.3.4:5") = ok (.Err ⟨.Ipv4⟩) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "0.0.0.0") = ok (.Ok (.V4 (ipv4Of (0, 0, 0, 0)))) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "::1") = ok (.Ok (.V6 (ipv6Of [0, 0, 0, 0, 0, 0, 0, 1]))) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "2001:DB8::ff:0") =
    ok (.Ok (.V6 (ipv6Of [0x2001, 0xdb8, 0, 0, 0, 0, 0xff, 0]))) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "::ffff:1.2.3.4") =
    ok (.Ok (.V6 (ipv6Of [0, 0, 0, 0, 0, 0xffff, 0x102, 0x304]))) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "1:2:3:4:5:6:7:8") = ok (.Ok (.V6 (ipv6Of [1, 2, 3, 4, 5, 6, 7, 8]))) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "1:2:3:4:5:6:7:8:9") = ok (.Err ⟨.Ip⟩) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "1::2::3") = ok (.Err ⟨.Ip⟩) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "1.2.3.4::") = ok (.Err ⟨.Ip⟩) := rfl
example : core.net.ip_addr.IpAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "12345::") = ok (.Err ⟨.Ip⟩) := rfl
example : core.net.socket_addr.SocketAddrV4.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "10.0.0.1:0080") = ok (.Ok ⟨ipv4Of (10, 0, 0, 1), 80#u16⟩) := rfl
example : core.net.socket_addr.SocketAddrV4.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "10.0.0.1:65536") = ok (.Err ⟨.SocketV4⟩) := rfl
example : core.net.socket_addr.SocketAddrV4.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "10.0.0.1") = ok (.Err ⟨.SocketV4⟩) := rfl
example : core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "10.0.0.1:9050") = ok (.Ok (.V4 ⟨ipv4Of (10, 0, 0, 1), 9050#u16⟩)) := rfl
example : core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "[::1%7]:443") =
    ok (.Ok (.V6 ⟨ipv6Of [0, 0, 0, 0, 0, 0, 0, 1], 443#u16, 0#u32, 7#u32⟩)) := rfl
example : core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "[::1]:443") =
    ok (.Ok (.V6 ⟨ipv6Of [0, 0, 0, 0, 0, 0, 0, 1], 443#u16, 0#u32, 0#u32⟩)) := rfl
example : core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "[::1]") = ok (.Err ⟨.Socket⟩) := rfl
example : core.net.socket_addr.SocketAddr.Insts.CoreStrTraitsFromStrAddrParseError.from_str
    (asciiStr "::1:443") = ok (.Err ⟨.Socket⟩) := rfl

-- `str` slicing
example : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 1#usize, «end» := 3#usize } stdModel.aAcute = ok (some stdModel.acute) := rfl
example : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 0#usize, «end» := 2#usize } stdModel.aAcute = ok none := rfl
example : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 2#usize, «end» := 1#usize } (asciiStr "abc") = ok none := rfl
example : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    { start := 1#usize, «end» := 3#usize } (asciiStr "abcd") = ok (asciiStr "bc") := rfl
example : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    { start := 1#usize, «end» := 5#usize } (asciiStr "abcd") = fail .panic := rfl
example : ∃ o back, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    { start := 1#usize, «end» := 3#usize } (asciiStr "abcd") = ok (o, back) ∧
    back (some (asciiStr "XY")) = (asciiStr "aXYd") :=
  ⟨_, _, rfl, rfl⟩
example : ∃ o back, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    { start := 1#usize, «end» := 3#usize } (asciiStr "abcd") = ok (o, back) ∧
    back (asciiStr "XY") = (asciiStr "aXYd") :=
  ⟨_, _, rfl, rfl⟩
example : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    { start := 0#usize, «end» := 2#usize } stdModel.aAcute = fail .panic := rfl
example : core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 1#usize } stdModel.aAcute = ok (some stdModel.acute) := rfl
example : core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 2#usize } stdModel.aAcute = ok none := rfl
example : core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 3#usize } stdModel.aAcute = ok (some (asciiStr "")) := rfl
example : core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    { start := 4#usize } stdModel.aAcute = fail .panic := rfl
example : ∃ o back, core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    { start := 2#usize } (asciiStr "abcd") = ok (o, back) ∧
    back (some (asciiStr "XY")) = (asciiStr "abXY") :=
  ⟨_, _, rfl, rfl⟩
example : core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    { start := 2#usize } stdModel.aAcute = fail .panic := rfl
example : core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 1#usize, «end» := 2#usize, exhausted := false } stdModel.aAcute =
    ok (some stdModel.acute) := rfl
example : core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 0#usize, «end» := 1#usize, exhausted := false } stdModel.aAcute = ok none := rfl
example : core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    { start := 0#usize, «end» := 1#usize, exhausted := true } (asciiStr "abc") =
    ok (some (asciiStr "")) := rfl
example : core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    { start := 0#usize, «end» := 3#usize, exhausted := false } (asciiStr "abc") = fail .panic :=
  rfl
example : ∃ o back,
    core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
      { start := 1#usize, «end» := 2#usize, exhausted := false } (asciiStr "abcd") =
      ok (o, back) ∧
    back (asciiStr "XY") = (asciiStr "aXYd") :=
  ⟨_, _, rfl, rfl⟩
example : core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    { start := 0#usize, «end» := 1#usize, exhausted := false } stdModel.aAcute =
    ok (none, fun _ => stdModel.aAcute) := rfl

-- `Iterator::rposition`
/-- The predicate `== 2` on `u8`s. -/
def stdModel.isTwo : core.ops.function.FnMut Unit Std.U8 Bool where
  FnOnceInst := ⟨fun _ x => ok (decide (x.val = 2))⟩
  call_mut := fun p x => ok (decide (x.val = 2), p)

/-- A list as an iterator: `next` takes the front item. -/
def stdModel.listIter : core.iter.traits.iterator.Iterator (List Std.U8) Std.U8 where
  next := fun l => match l with
    | [] => ok (none, [])
    | x :: r => ok (some x, r)

/-- A list as a double-ended iterator: `next_back` takes the last item. -/
def stdModel.listBack : core.iter.traits.double_ended.DoubleEndedIterator (List Std.U8) Std.U8 where
  iteratorInst := stdModel.listIter
  next_back := fun l => match l.getLast? with
    | none => ok (none, l)
    | some x => ok (some x, l.dropLast)

example : core.iter.traits.iterator.Iterator.rposition.default stdModel.listIter stdModel.isTwo
    { iteratorInst := stdModel.listIter } stdModel.listBack [1#u8, 2#u8, 3#u8, 2#u8, 5#u8] () =
    ok (some 3#usize, [1#u8, 2#u8, 3#u8]) := by
  simp only [core.iter.traits.iterator.Iterator.rposition.default, stdModel.iterItems]
  repeat (rw [loop]; simp [stdModel.listIter])
  have : 3 ≤ Usize.max := by scalar_tac
  simp [stdModel.rpositionFrom, stdModel.isTwo, stdModel.nextBackN, stdModel.listBack, this]
  rfl

example : core.iter.traits.iterator.Iterator.rposition.default stdModel.listIter stdModel.isTwo
    { iteratorInst := stdModel.listIter } stdModel.listBack [1#u8, 3#u8] () = ok (none, []) := by
  simp only [core.iter.traits.iterator.Iterator.rposition.default, stdModel.iterItems]
  repeat (rw [loop]; simp [stdModel.listIter])
  simp [stdModel.rpositionFrom, stdModel.isTwo, stdModel.nextBackN, stdModel.listBack]

-- raw-pointer methods
example : core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    { start := 0#usize, «end» := 0#usize } p = fail .undef := rfl
example : core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut
    { start := 0#usize } q = fail .undef := rfl
example : core.ops.range.RangeInclusiveUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked
    { start := 0#usize, «end» := 0#usize, exhausted := false } p = fail .undef := rfl

end checks

/-- [anon_rpc_tor::onion::ntor::hs_mac]:
    Source: 'crates/anon-rpc-tor/src/onion/ntor.rs', lines 55:0-62:1
    Visibility: public -/
opaque onion.ntor.hs_mac
  : Slice Std.U8 → Slice (Slice Std.U8) → Result (Array Std.U8 32#usize)

/-- `Wipe` for a `Plain` type writes the type's default, as x25519's and aes-gcm's extractions
model it. -/
@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_x : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

/-- sha2-hmac's SHA-256 block and output lengths, which its extraction gives as values and this one
calls as constants. -/
@[rust_const
  "sha2_hmac::hash::{sha2_hmac::hash::HashFunction<sha2_hmac::sha256::Sha256, [u8; 32], [u32; 8]>}::BLOCK_LEN"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN :
    Result Std.Usize :=
  ok _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.BLOCK_LEN

@[rust_const
  "sha2_hmac::hash::{sha2_hmac::hash::HashFunction<sha2_hmac::sha256::Sha256, [u8; 32], [u32; 8]>}::OUTPUT_LEN"]
def sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN :
    Result Std.Usize :=
  ok _root_.sha2_hmac.sha256.Sha256.Insts.Sha2_hmacHashHashFunctionArrayU832ArrayU328.OUTPUT_LEN

end anon_rpc_tor
