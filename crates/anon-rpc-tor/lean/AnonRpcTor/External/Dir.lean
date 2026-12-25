/-
The external functions the dir group's functions reach, each a definition from the Rust
documentation or a binding to the proved crate's own extraction:
- `dir::args::base64_standard` and `base64_unpadded` are ct-base64's proved `decode`
  (`CtBase64.Funs`) with the `Standard` and `StandardUnpadded` alphabets, `Ok` taken to `Some`,
  so `CtBase64.Proofs.Decoding`'s `decode_spec` applies. `decode_padding_optional`, `sha1`,
  `sha256`, `rsa_verify`, `str::as_bytes` and `<[T]>::last` come from the proved libraries the
  hubs import.
- `str`'s `==` compares the bytes; `str::cmp` orders them lexicographically, a proper prefix first.
  `[T; N] >= [T; N]` is the lexicographic `partial_cmp` of the items giving `Greater` or `Equal`.
- `i64::from` of a `u8` or `u32` is the same value; `i64::try_from(u64)` is `Ok` up to `i64::MAX`.
  `i64::div_euclid` and `rem_euclid` are the Euclidean quotient and remainder (the remainder is
  never negative) and panic on a zero divisor or on `i64::MIN` by `-1`. `u32::saturating_mul`
  is the product, or `u32::MAX` when it doesn't fit. `&u8 & u8` is the bitwise and.
- `Default` gives an empty `&str`, an empty `Vec` and `None`; `Option::clone` clones the value.
  `Vec::remove(i)` returns item `i` and shifts the rest down, and panics when `i` is not below
  the length. `str::parse` is the target type's `FromStr::from_str`.
- `BTreeSet` follows `DirTypes.lean`: `new` is empty, `len` counts the values, and `insert` puts a
  value in its place under `Ord::cmp` and returns `true`, or returns `false` and leaves the set as
  it is when an equal value is in it.
- `dir::lex::newline_from(text, from)` is the index of the first `\n` at or after `from`, or the
  length when there is none or `from` is past the end or inside a character.
- `dir::consensus::has_whitespace` is whether the text holds a Unicode `White_Space` character,
  and `trim_whitespace_start` drops the ones it starts with (`char::is_whitespace`,
  `str::trim_start`). A `str` is valid UTF-8, so a character is where its encoding's octets are:
  U+0009 to U+000D, U+0020, U+0085, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F,
  U+205F and U+3000.
- `dir::consensus::router_lines` is 1 when the text starts with `r `, plus the matches of `\nr `
  (which can't overlap), at most `RELAYS_MAX` in all.
- `dir::authority::v3idents` is the v3ident of each of the nine `AUTHORITIES`, in order
  (`src/dir/fallback.rs`).
- `target::is_hostname` is a nonempty name of at most 253 octets, each an ASCII letter or digit,
  `-` or `.`, whose `.`-separated labels are nonempty, at most 63 octets, and neither start nor
  end with `-`.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import Ct.Funs
public import CtBase64.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor
set_option linter.dupNamespace false

/-- The `usize` of a count that fits in one. -/
def usizeOf (n : Nat) (h : n ≤ Usize.max) : Std.Usize := Usize.ofNatCore n (by scalar_tac)

/-- Lexicographic `partial_cmp` of two lists: the first pair that isn't `Equal` decides, and a
proper prefix is `Less`. -/
def lexPartialCmp {T : Type _} (cmp : T → T → Result (Option Ordering)) :
    List T → List T → Result (Option Ordering)
  | [], [] => ok (some .eq)
  | [], _ :: _ => ok (some .lt)
  | _ :: _, [] => ok (some .gt)
  | x :: xs, y :: ys => do
    let o ← cmp x y
    match o with
    | some .eq => lexPartialCmp cmp xs ys
    | o => ok o

/-- [core::array::{impl core::cmp::PartialOrd<[T; N]> for [T; N]}::ge] -/
@[rust_fun "core::array::{core::cmp::PartialOrd<[@T; @N], [@T; @N]>}::ge"]
def Array.Insts.CoreCmpPartialOrdArray.ge
    {T : Type _} {N : Std.Usize} (cmpPartialOrdInst : core.cmp.PartialOrd T T)
    (a b : Array T N) : Result Bool := do
  let o ← lexPartialCmp cmpPartialOrdInst.partial_cmp a.val b.val
  ok (o == some .gt || o == some .eq)

/-- [core::convert::num::{impl core::convert::From<u32> for i64}::from] -/
@[rust_fun "core::convert::num::{core::convert::From<i64, u32>}::from"]
def I64.Insts.CoreConvertFromU32.from (x : Std.U32) : Result Std.I64 :=
  ok (UScalar.hcast .I64 x)

/-- [core::convert::num::{impl core::convert::From<u8> for i64}::from] -/
@[rust_fun "core::convert::num::{core::convert::From<i64, u8>}::from"]
def I64.Insts.CoreConvertFromU8.from (x : Std.U8) : Result Std.I64 :=
  ok (UScalar.hcast .I64 x)

/-- [core::convert::num::{impl core::convert::TryFrom<u64> for i64}::try_from] -/
@[rust_fun
  "core::convert::num::{core::convert::TryFrom<i64, u64, core::num::error::TryFromIntError>}::try_from"]
def I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.I64 core.num.error.TryFromIntError) :=
  if x.val ≤ I64.max then ok (.Ok (UScalar.hcast .I64 x)) else ok (.Err ())

/-- [core::str::{impl core::default::Default for &'_0 str}::default] -/
@[rust_fun "core::str::{core::default::Default<&'0 str>}::default"]
def Shared0Str.Insts.CoreDefaultDefault.default : Result Str := ok (Slice.new Std.U8)

/-- [core::ops::bit::{impl core::ops::bit::BitAnd<u8> for &'_0 u8}::bitand] -/
@[rust_fun "core::ops::bit::{core::ops::bit::BitAnd<&'0 u8, u8, u8>}::bitand"]
def Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand (a b : Std.U8) : Result Std.U8 :=
  ok ⟨a.bv &&& b.bv⟩

/-- Lexicographic order of two byte strings, a proper prefix first. -/
def bytesCmp : List Std.U8 → List Std.U8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x.val < y.val then .lt else if y.val < x.val then .gt else bytesCmp xs ys

/-- [core::str::traits::{impl core::cmp::Ord for str}::cmp] -/
@[rust_fun "core::str::traits::{core::cmp::Ord<str>}::cmp"]
def Str.Insts.CoreCmpOrd.cmp (a b : Str) : Result Ordering := ok (bytesCmp a.val b.val)

/-- [core::str::traits::{impl core::cmp::PartialEq<str> for str}::eq] -/
@[rust_fun "core::str::traits::{core::cmp::PartialEq<str, str>}::eq"]
def Str.Insts.CoreCmpPartialEqStr.eq (a b : Str) : Result Bool := ok (decide (a.val = b.val))

/-- `insert` on the ascending list of a set's values: the value goes before the first greater one,
and an equal one already there keeps its place and the list. -/
def setInsert {T : Type _} (cmp : T → T → Result Ordering) : List T → T → Result (Bool × List T)
  | [], x => ok (true, [x])
  | y :: ys, x => do
    let o ← cmp x y
    match o with
    | .lt => ok (true, x :: y :: ys)
    | .eq => ok (false, y :: ys)
    | .gt => do
      let (fresh, rest) ← setInsert cmp ys x
      ok (fresh, y :: rest)

/-- [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<T, A>}::insert] -/
@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::insert"]
def alloc.collections.btree.set.BTreeSet.insert
    {T : Type _} {A : Type _} (_ : core.alloc.AllocatorClone A) (corecmpOrdInst : core.cmp.Ord T)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : T) :
    Result (Bool × (alloc.collections.btree.set.BTreeSet T A)) := do
  let (fresh, elems) ← setInsert corecmpOrdInst.cmp s.elems x
  ok (fresh, { elems })

/-- [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<T, A>}::len] -/
@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, @A>}::len"]
def alloc.collections.btree.set.BTreeSet.len
    {T : Type _} {A : Type _} (_ : core.alloc.AllocatorClone A)
    (s : alloc.collections.btree.set.BTreeSet T A) : Result Std.Usize :=
  if h : s.elems.length ≤ Usize.max then ok (usizeOf s.elems.length h)
  else fail .integerOverflow

/-- [alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<T, Global>}::new] -/
@[rust_fun
  "alloc::collections::btree::set::{alloc::collections::btree::set::BTreeSet<@T, alloc::alloc::Global>}::new"]
def alloc.collections.btree.set.BTreeSetTGlobal.new (T : Type _) :
    Result (alloc.collections.btree.set.BTreeSet T alloc.alloc.Global) :=
  ok { elems := [] }

/-- [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}::default] -/
@[rust_fun "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type _) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- [alloc::vec::{alloc::vec::Vec<T>}::remove] -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::remove"]
def alloc.vec.Vec.remove {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) (i : Std.Usize) :
    Result (T × (alloc.vec.Vec T)) :=
  match h : v.val[i.val]? with
  | some x => ok (x, alloc.vec.Vec.from (v.val.eraseIdx i.val)
      (by have := v.property; simp only [List.length_eraseIdx]; split <;> omega))
  | none => fail .panic

/-- [core::num::{i64}::div_euclid] -/
@[rust_fun "core::num::{i64}::div_euclid"]
def core.num.I64.div_euclid (x y : Std.I64) : Result Std.I64 :=
  if y.val = 0 ∨ (x.val = I64.min ∧ y.val = -1) then fail .panic
  else ok ⟨BitVec.ofInt _ (Int.ediv x.val y.val)⟩

/-- [core::num::{i64}::rem_euclid] -/
@[rust_fun "core::num::{i64}::rem_euclid"]
def core.num.I64.rem_euclid (x y : Std.I64) : Result Std.I64 :=
  if y.val = 0 ∨ (x.val = I64.min ∧ y.val = -1) then fail .panic
  else ok ⟨BitVec.ofInt _ (Int.emod x.val y.val)⟩

/-- [core::num::{u32}::saturating_mul] -/
@[rust_fun "core::num::{u32}::saturating_mul"]
def core.num.U32.saturating_mul (x y : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat _ (Min.min U32.max (x.val * y.val))⟩

/-- [core::option::{impl core::clone::Clone for core::option::Option<T>}::clone] -/
@[rust_fun "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone
    {T : Type _} (cloneCloneInst : core.clone.Clone T) : Option T → Result (Option T)
  | none => ok none
  | some x => do
    let y ← cloneCloneInst.clone x
    ok (some y)

/-- [core::option::{impl core::default::Default for core::option::Option<T>}::default] -/
@[rust_fun "core::option::{core::default::Default<core::option::Option<@T>>}::default"]
def core.option.Option.Insts.CoreDefaultDefault.default (T : Type _) : Result (Option T) :=
  ok none

/-- [core::str::{str}::parse] -/
@[rust_fun "core::str::{str}::parse"]
def core.str.Str.parse
    {F : Type _} {Clause0_Err : Type _} (traitsFromStrInst : core.str.traits.FromStr F Clause0_Err)
    (s : Str) : Result (core.result.Result F Clause0_Err) :=
  traitsFromStrInst.from_str s

/-- `Ok` of a decode taken to `Some`, as `Result::ok` does. -/
def decodedOk (r : core.result.Result (alloc.vec.Vec Std.U8) ct_base64.Error) :
    Option (alloc.vec.Vec Std.U8) :=
  match r with
  | .Ok v => some v
  | .Err _ => none

/-- [anon_rpc_tor::dir::args::base64_standard]: `ct_base64::decode(text, Standard).ok()`. -/
def dir.args.base64_standard (text : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let r ← ct_base64.decode text .Standard
  ok (decodedOk r)

/-- [anon_rpc_tor::dir::args::base64_unpadded]: `ct_base64::decode(text, StandardUnpadded).ok()`. -/
def dir.args.base64_unpadded (text : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let r ← ct_base64.decode text .StandardUnpadded
  ok (decodedOk r)

/-- [anon_rpc_tor::dir::authority::v3idents]: the v3idents of `AUTHORITIES`, in order. -/
def dir.authority.v3idents : Result (Array (Array Std.U8 20#usize) 9#usize) :=
  ok (Std.Array.make 9#usize [
    Std.Array.make 20#usize [2#u8, 50#u8, 175#u8, 144#u8, 28#u8, 49#u8, 160#u8, 78#u8, 233#u8, 132#u8, 133#u8, 149#u8, 175#u8, 155#u8, 183#u8, 98#u8, 13#u8, 76#u8, 91#u8, 46#u8],
    Std.Array.make 20#usize [232#u8, 169#u8, 196#u8, 94#u8, 222#u8, 109#u8, 113#u8, 18#u8, 148#u8, 250#u8, 223#u8, 142#u8, 121#u8, 81#u8, 244#u8, 222#u8, 108#u8, 165#u8, 107#u8, 88#u8],
    Std.Array.make 20#usize [112#u8, 132#u8, 155#u8, 134#u8, 141#u8, 96#u8, 107#u8, 174#u8, 207#u8, 182#u8, 18#u8, 140#u8, 94#u8, 61#u8, 120#u8, 32#u8, 41#u8, 170#u8, 57#u8, 79#u8],
    Std.Array.make 20#usize [237#u8, 3#u8, 187#u8, 97#u8, 110#u8, 178#u8, 246#u8, 11#u8, 236#u8, 128#u8, 21#u8, 17#u8, 20#u8, 187#u8, 37#u8, 206#u8, 245#u8, 21#u8, 178#u8, 38#u8],
    Std.Array.make 20#usize [35#u8, 209#u8, 93#u8, 150#u8, 91#u8, 195#u8, 81#u8, 20#u8, 70#u8, 115#u8, 99#u8, 193#u8, 101#u8, 196#u8, 247#u8, 36#u8, 182#u8, 75#u8, 79#u8, 102#u8],
    Std.Array.make 20#usize [73#u8, 1#u8, 95#u8, 120#u8, 116#u8, 51#u8, 16#u8, 53#u8, 128#u8, 227#u8, 182#u8, 106#u8, 23#u8, 7#u8, 160#u8, 14#u8, 96#u8, 242#u8, 209#u8, 91#u8],
    Std.Array.make 20#usize [245#u8, 51#u8, 200#u8, 28#u8, 239#u8, 11#u8, 192#u8, 38#u8, 120#u8, 87#u8, 201#u8, 155#u8, 47#u8, 71#u8, 26#u8, 223#u8, 36#u8, 159#u8, 162#u8, 50#u8],
    Std.Array.make 20#usize [227#u8, 12#u8, 247#u8, 179#u8, 223#u8, 166#u8, 63#u8, 189#u8, 197#u8, 252#u8, 158#u8, 70#u8, 236#u8, 117#u8, 197#u8, 67#u8, 171#u8, 109#u8, 116#u8, 3#u8],
    Std.Array.make 20#usize [47#u8, 61#u8, 249#u8, 202#u8, 14#u8, 93#u8, 54#u8, 242#u8, 104#u8, 90#u8, 45#u8, 166#u8, 113#u8, 132#u8, 235#u8, 141#u8, 203#u8, 140#u8, 186#u8, 140#u8]])

/-- The UTF-8 encodings of the Unicode `White_Space` characters. -/
def whitespaceEncodings : List (List Nat) :=
  [[0x09], [0x0A], [0x0B], [0x0C], [0x0D], [0x20], [0xC2, 0x85], [0xC2, 0xA0],
    [0xE1, 0x9A, 0x80], [0xE2, 0x80, 0x80], [0xE2, 0x80, 0x81], [0xE2, 0x80, 0x82],
    [0xE2, 0x80, 0x83], [0xE2, 0x80, 0x84], [0xE2, 0x80, 0x85], [0xE2, 0x80, 0x86],
    [0xE2, 0x80, 0x87], [0xE2, 0x80, 0x88], [0xE2, 0x80, 0x89], [0xE2, 0x80, 0x8A],
    [0xE2, 0x80, 0xA8], [0xE2, 0x80, 0xA9], [0xE2, 0x80, 0xAF], [0xE2, 0x81, 0x9F],
    [0xE3, 0x80, 0x80]]

/-- The length of the `White_Space` character the octets start with, if they start with one. -/
def whitespaceLead (l : List Std.U8) : Option Nat :=
  (whitespaceEncodings.find? fun e => e.isPrefixOf (l.map (·.val))).map List.length

/-- Whether the octets hold a `White_Space` character's encoding. -/
def holdsWhitespace : List Std.U8 → Bool
  | [] => false
  | x :: xs => (whitespaceLead (x :: xs)).isSome || holdsWhitespace xs

/-- The octets without the `White_Space` characters they start with: each pass drops one, so the
length is enough passes. -/
def trimWhitespaceFuel : Nat → List Std.U8 → List Std.U8
  | 0, l => l
  | fuel + 1, l =>
    match whitespaceLead l with
    | some n => trimWhitespaceFuel fuel (l.drop n)
    | none => l

/-- [anon_rpc_tor::dir::consensus::has_whitespace]: `text.chars().any(char::is_whitespace)`. -/
def dir.consensus.has_whitespace (text : Str) : Result Bool := ok (holdsWhitespace text.val)

/-- [anon_rpc_tor::dir::consensus::trim_whitespace_start]: `text.trim_start()`. -/
def dir.consensus.trim_whitespace_start (text : Str) : Result Str :=
  ok (Slice.from (trimWhitespaceFuel text.val.length text.val) (by
    have hle : ∀ fuel (l : List Std.U8), (trimWhitespaceFuel fuel l).length ≤ l.length := by
      intro fuel
      induction fuel with
      | zero => intro l; simp [trimWhitespaceFuel]
      | succ fuel ih =>
        intro l
        simp only [trimWhitespaceFuel]
        split
        · exact Nat.le_trans (ih _) (by simp)
        · exact Nat.le_refl _
    exact Nat.le_trans (hle _ _) text.property))

/-- The positions where `pat` starts in the octets. -/
def matchCount (pat : List Nat) : List Std.U8 → Nat
  | [] => 0
  | x :: xs => (if pat.isPrefixOf ((x :: xs).map (·.val)) then 1 else 0) + matchCount pat xs

/-- [anon_rpc_tor::dir::consensus::router_lines]: the `r ` lines, at most `RELAYS_MAX`. -/
def dir.consensus.router_lines (rest : Str) : Result Std.Usize :=
  let first := if [0x72, 0x20].isPrefixOf (rest.val.map (·.val)) then 1 else 0
  let lines := Min.min (first + matchCount [0x0A, 0x72, 0x20] rest.val) 65536
  ok (usizeOf lines (by
    have : lines ≤ 65536 := Nat.min_le_right _ _
    have : 65536 ≤ Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
    omega))

/-- `str::is_char_boundary`: 0, the length, or an index whose octet starts a UTF-8 sequence. -/
def strBoundary (s : Str) (n : Nat) : Bool :=
  n == 0 || n == s.length || (match s.val[n]? with
    | some b => b.val < 0x80 || 0xC0 ≤ b.val
    | none => false)

/-- [anon_rpc_tor::dir::lex::newline_from]: the first `\n` from `from` on, else the length. -/
def dir.lex.newline_from (text : Str) (from' : Std.Usize) : Result Std.Usize :=
  if strBoundary text from'.val then
    match h : (text.val.drop from'.val).findIdx? (fun b => b.val == 0x0A) with
    | some k => ok (usizeOf (from'.val + k) (by
        have hk := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
        simp only [List.length_drop] at hk
        have := text.property
        omega))
    | none => ok (Slice.len text)
  else ok (Slice.len text)

/-- An octet of a hostname: an ASCII letter or digit, `-` or `.`. -/
def hostnameOctet (b : Nat) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 45 || b == 46

/-- A hostname label: nonempty, at most 63 octets, neither starting nor ending with `-`. -/
def hostnameLabel (l : List Nat) : Bool :=
  !l.isEmpty && decide (l.length ≤ 63) && l.head? != some 45 && l.getLast? != some 45

/-- [anon_rpc_tor::target::is_hostname] -/
def target.is_hostname (host : Str) : Result Bool :=
  let l := host.val.map (·.val)
  ok (!l.isEmpty && decide (l.length ≤ 253) && l.all hostnameOctet &&
    (l.splitOn 46).all hostnameLabel)

/-- `Vec::insert` as std documents it: the value goes in at `index` and the later elements move
up one, so `index == len` appends; `index > len` panics, as does a length past `usize::MAX`.
check.sh keeps `insert_at` opaque because the pinned Aeneas library's `Vec.insert` fails at
`index == len`. -/
@[rust_fun "anon_rpc_tor::dir::args::insert_at"]
def dir.args.insert_at {T : Type _} (v : alloc.vec.Vec T) (index : Std.Usize) (value : T) :
    Result (alloc.vec.Vec T) :=
  if hi : index.val ≤ v.length then
    if h : v.length + 1 ≤ Usize.max then
      ok (alloc.vec.Vec.from (v.val.insertIdx index.val value)
        (by rw [List.length_insertIdx_of_le_length hi]; exact h))
    else fail .panic
  else fail .panic

/-- The model on an append, a middle insert and an index past the length (`Usize.max` depends
on the target, so `scalar_tac` proves the length bound and `decide` the index tests). -/
example : ∃ w, dir.args.insert_at (alloc.vec.Vec.from [1#u8, 2#u8] (by simp; scalar_tac)) 2#usize
    3#u8 = ok w ∧ w.val = [1#u8, 2#u8, 3#u8] := by
  unfold dir.args.insert_at
  split
  · split
    · exact ⟨_, rfl, rfl⟩
    · rename_i h; exact absurd (show 2 + 1 ≤ Usize.max by scalar_tac) h
  · rename_i h; exact absurd (by decide) h

example : ∃ w, dir.args.insert_at (alloc.vec.Vec.from [1#u8, 3#u8] (by simp; scalar_tac)) 1#usize
    2#u8 = ok w ∧ w.val = [1#u8, 2#u8, 3#u8] := by
  unfold dir.args.insert_at
  split
  · split
    · exact ⟨_, rfl, rfl⟩
    · rename_i h; exact absurd (show 2 + 1 ≤ Usize.max by scalar_tac) h
  · rename_i h; exact absurd (by decide) h

example : dir.args.insert_at (alloc.vec.Vec.from [1#u8] (by simp; scalar_tac)) 2#usize 2#u8 =
    fail .panic := by
  unfold dir.args.insert_at
  split
  · rename_i h; exact absurd h (by decide)
  · rfl

end anon_rpc_tor
