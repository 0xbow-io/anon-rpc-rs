module
public import Aeneas
public import Json.Types
public import Json.LoopMono
@[expose] public section
open Aeneas Aeneas.Std Result

/-- `Vec::pop` removes the last element and returns it, or returns `None` and leaves an empty
vector as it is. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
def alloc.vec.Vec.pop {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result ((Option T) × (alloc.vec.Vec T)) :=
  ok (v.val.getLast?, .from v.val.dropLast (by have := v.property; simp; omega))

/-- `u8::is_ascii_digit` holds of the octets 0x30 to 0x39. -/
@[rust_fun "core::num::{u8}::is_ascii_digit"]
def core.num.U8.is_ascii_digit (x : Std.U8) : Result Bool :=
  ok (decide (48 ≤ x.val ∧ x.val ≤ 57))

/-- `ct_hex::nibble` gives the value of a hexadecimal digit of either case. Kani proves this of the
Rust code on every byte (`src/scan/proofs.rs`). It is declared in `json`'s namespace, where the
extraction finds it, so that ct-hex's own extraction can be imported beside this one. -/
@[rust_fun "ct_hex::nibble"]
def json.ct_hex.nibble (x : Std.U8) : Result (Option Std.U8) :=
  ok (if 0x30 ≤ x.val ∧ x.val ≤ 0x39 then some (.ofNatCore (x.val - 0x30) (by scalar_tac))
    else if 0x61 ≤ x.val ∧ x.val ≤ 0x66 then some (.ofNatCore (x.val - 0x61 + 10) (by scalar_tac))
    else if 0x41 ≤ x.val ∧ x.val ≤ 0x46 then some (.ofNatCore (x.val - 0x41 + 10) (by scalar_tac))
    else none)

/-- An octet that a JSON string can't hold as it is (RFC 8259, section 7): a control character, the
quotation mark or the reverse solidus. -/
def json.scan.Stops (b : Std.U8) : Bool :=
  decide (b.val < 32 ∨ b.val = 34 ∨ b.val = 92)

/-- `scan::first_escape` answers the index of the word's first octet that stops a string, if any.
Kani proves this of the Rust code on every word (`src/scan/proofs.rs`). -/
def json.scan.first_escape (word : Array Std.U8 8#usize) : Result (Option Std.Usize) :=
  ok (match h : word.val.findIdx? json.scan.Stops with
    | some i => some (.ofNatCore i (by
        have := (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1
        have hl : word.val.length = 8 := by simp
        have := Usize.cMax_bound
        scalar_tac))
    | none => none)

/-! ## The text parser's externals

The text parser (`src/read.rs`, `src/de.rs`, `src/impls.rs`) leaves what is below external.

A `str`'s bytes are UTF-8, and a range of one is cut only where both ends start a character or end
the text, as `str::is_char_boundary` reads UTF-8. `from_utf8` gives the bytes when they are UTF-8,
else the length of the longest prefix that is. A `String` holds what its `str` reads as. Its
capacity, which Aeneas doesn't model, is its length: the parser reads it only to ask whether a
scratch it took is empty. `size_of` only sizes a first reservation, which changes no item, so it
is zero here, and `vec_up_to` gives the empty vector, as `src/bounded.rs` documents.

A parser that `Parser::new` makes reads its text: its store is the text store, and it is never
`content` or `strict`, which only the tagged and untagged enum decoders set. So the walks of a
`Value` (`struct_from_value`, `value_elements`, `unsigned_value`), the tree's reads and
`check_value` never run on its path, and here they fail: a theorem whose result is `ok` shows they
weren't reached. An error is its category with an empty message and no position, as every message is empty here: no
theorem reads one. -/

namespace json

/-- The UTF-8 bytes of a `String`. -/
def utf8 (s : String) : List Std.U8 :=
  s.toByteArray.data.toList.map fun x => ⟨x.toBitVec⟩

/-- Whether `i` starts a character of the UTF-8 bytes `s` or ends them, as
`str::is_char_boundary` reads it: the octet there is not a continuation octet. -/
def charBoundary (s : List Std.U8) (i : Nat) : Bool :=
  i == 0 || i == s.length || (match s[i]? with
    | some b => decide (b.val < 0x80 ∨ 0xC0 ≤ b.val)
    | none => false)

/-- The bytes `l` as Lean's byte array. -/
def bytesOf (l : List Std.U8) : ByteArray := ⟨(l.map fun b => UInt8.ofBitVec b.bv).toArray⟩

/-- The `String` the UTF-8 bytes `t` hold, when they are UTF-8. -/
def stringOf (t : Str) : Option String := String.fromUTF8? (bytesOf t.val)

/-- The bytes `r` cuts out of `s`, when `r` is in order, inside `s` and on characters. -/
def strRange (r : core.ops.range.Range Std.Usize) (s : Str) : Option Str :=
  if r.start.val ≤ r.end.val ∧ r.end.val ≤ s.val.length ∧ charBoundary s.val r.start.val ∧
      charBoundary s.val r.end.val then
    some (.from ((s.val.drop r.start.val).take (r.end.val - r.start.val))
      (by have := s.property; simp only [List.length_take, List.length_drop]; omega))
  else none

/-- The length of the longest prefix of `l` that is UTF-8. -/
def validPrefix (l : List Std.U8) : Nat :=
  ((List.range (l.length + 1)).reverse.find? fun k => String.validateUTF8 (bytesOf (l.take k))).getD 0

/-- An error of `category`, with an empty message and no position. -/
def error.Error.blank (category : error.Category) : error.Error :=
  ⟨⟨.Static (.from [] (by simp)), category, none, 0#usize, 0#usize, none, none⟩⟩

@[rust_fun "alloc::vec::{core::convert::TryFrom<[@T; @N], alloc::vec::Vec<@T>, alloc::vec::Vec<@T>>}::try_from"]
def Array.Insts.CoreConvertTryFromVecVec.try_from {T : Type _} (_A : Type _) (N : Std.Usize)
    (v : alloc.vec.Vec T) : Result (core.result.Result (Array T N) (alloc.vec.Vec T)) :=
  if h : v.val.length = N.val then ok (.Ok (Array.make N v.val h)) else ok (.Err v)

@[rust_fun "core::char::convert::{core::convert::From<char, u8>}::from"]
def Char.Insts.CoreConvertFromU8.from (b : Std.U8) : Result Char := ok (Char.ofNat b.val)

@[rust_fun "core::str::{core::default::Default<&'0 str>}::default"]
def Shared0Str.Insts.CoreDefaultDefault.default : Result Str := ok (.from [] (by simp))

/-- A `&str`'s `Display`, of a message. -/
@[rust_fun "core::fmt::{core::fmt::Display<&'0 @T>}::fmt"]
def Shared0T.Insts.CoreFmtDisplay.fmt {T : Type} (inst : core.fmt.Display T) :
    T → core.fmt.Formatter → Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  inst.fmt

@[rust_fun "core::ops::bit::{core::ops::bit::BitOr<&'0 u8, u8, u8>}::bitor"]
def Shared0U8.Insts.CoreOpsBitBitOrU8U8.bitor (x y : Std.U8) : Result Std.U8 := ok (x ||| y)

@[rust_fun "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter {T : Type _}
    (_A : Type _) (v : alloc.vec.Vec T) : Result (core.slice.iter.Iter T) :=
  ok ⟨.from v.val (by scalar_tac), 0⟩

/-- `str::to_owned`: the `String` of the UTF-8 bytes of the `str`, as every `str`'s bytes are. -/
@[rust_fun "alloc::str::{alloc::borrow::ToOwned<str, alloc::string::String>}::to_owned"]
def Str.Insts.AllocBorrowToOwnedString.to_owned (t : Str) : Result String :=
  match stringOf t with
  | some s => ok s
  | none => fail .panic

@[rust_fun "core::str::traits::{core::cmp::PartialEq<str, str>}::eq"]
def Str.Insts.CoreCmpPartialEqStr.eq (s t : Str) : Result Bool := ok (decide (s = t))

/-- `str`'s `Display`, of a message. -/
@[rust_fun "core::fmt::{core::fmt::Display<str>}::fmt"]
def Str.Insts.CoreFmtDisplay.fmt (_ : Str) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) :=
  ok (.Ok (), f)

/-- `u64::try_from(i64)`: `Ok` where the value isn't negative. -/
@[rust_fun "core::convert::num::{core::convert::TryFrom<u64, i64, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from (x : Std.I64) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  if h : 0 ≤ x.val then ok (.Ok (.ofNatCore x.val.toNat (by have := x.hmax; scalar_tac)))
  else ok (.Err ())

/-- `i32::from(u8)`: the same value. -/
@[rust_fun "core::convert::num::{core::convert::From<i32, u8>}::from"]
def I32.Insts.CoreConvertFromU8.from (x : Std.U8) : Result Std.I32 :=
  ok (UScalar.hcast .I32 x)

/-- `u8::try_from(u32)`: `Ok` where the value fits. -/
@[rust_fun "core::convert::num::{core::convert::TryFrom<u8, u32, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 x

@[rust_fun "alloc::borrow::{core::ops::deref::Deref<alloc::borrow::Cow<'0, @B, @Clause0_Owned>, @B>}::deref"]
def alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref {B : Type _} {O : Type _}
    (inst : alloc.borrow.ToOwned B O) : alloc.borrow.Cow B O → Result B
  | .Borrowed b => ok b
  | .Owned o => inst.coreborrowBorrowInst.borrow o

@[rust_fun "alloc::borrow::{alloc::borrow::Cow<'0, @B, @Clause0_Owned>}::into_owned"]
def alloc.borrow.Cow.into_owned {B : Type _} {O : Type _} (inst : alloc.borrow.ToOwned B O) :
    alloc.borrow.Cow B O → Result O
  | .Borrowed b => inst.to_owned b
  | .Owned o => ok o

/-- `format!`: a message, which no proof reads. -/
@[rust_fun "alloc::fmt::format"]
def alloc.fmt.format (_ : core.fmt.Arguments) : Result String := ok ""

/-- `String::deref`: its bytes. Rust holds no string longer than `isize::MAX`, so nothing is cut. -/
@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  ok (.from ((utf8 s).take Usize.max) (by simp only [List.length_take]; omega))

@[rust_fun "alloc::string::{alloc::string::String}::len"]
def alloc.string.String.len (s : String) : Result Std.Usize := do
  let t ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
  ok (Slice.len t)

@[rust_fun "alloc::str::{core::borrow::Borrow<alloc::string::String, str>}::borrow"]
def alloc.string.String.Insts.CoreBorrowBorrowStr.borrow (s : String) : Result Str :=
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s

@[rust_fun "alloc::string::{core::default::Default<alloc::string::String>}::default"]
def alloc.string.String.Insts.CoreDefaultDefault.default : Result String := ok ""

/-- `String`'s wipe: the empty string. -/
@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<alloc::string::String>}::wipe"]
def alloc.string.String.Insts.Ct_wipeWipeWipe.wipe (_ : String) : Result String := ok ""

@[rust_fun "alloc::string::{alloc::string::String}::as_str"]
def alloc.string.String.as_str (s : String) : Result Str :=
  alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s

/-- `String::capacity`: its length, the least capacity it can have. -/
@[rust_fun "alloc::string::{alloc::string::String}::capacity"]
def alloc.string.String.capacity (s : String) : Result Std.Usize := alloc.string.String.len s

@[rust_fun "alloc::string::{alloc::string::String}::clear"]
def alloc.string.String.clear (_ : String) : Result String := ok ""

@[rust_fun "alloc::string::{alloc::string::String}::new"]
def alloc.string.String.new : Result String := ok ""

@[rust_fun "alloc::string::{alloc::string::String}::push"]
def alloc.string.String.push (s : String) (c : Char) : Result String := ok (s.push c)

/-- `String::push_str`: the string and the text of `t`, whose bytes are UTF-8 as every `str`'s. -/
@[rust_fun "alloc::string::{alloc::string::String}::push_str"]
def alloc.string.String.push_str (s : String) (t : Str) : Result String :=
  match stringOf t with
  | some u => ok (s ++ u)
  | none => fail .panic

@[rust_fun "alloc::string::{alloc::string::String}::shrink_to_fit"]
def alloc.string.String.shrink_to_fit (s : String) : Result String := ok s

/-- `ToString::to_string`, of a message. -/
@[rust_fun "alloc::string::{alloc::string::ToString<@T>}::to_string"]
def alloc.string.ToString.Blanket.to_string {T : Type} (_ : core.fmt.Display T) (_ : T) :
    Result String :=
  ok ""

/-- `vec_up_to`: the empty vector. -/
@[rust_fun "json::bounded::vec_up_to"]
def bounded.vec_up_to (T : Type _) (_requested _max : Std.Usize) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- `insert_at` is `Vec::insert`: the value placed at `index`, the later elements shifted up, for an
index up to the length; past it, a panic, and a vector that would outgrow `usize` fails. Aeneas's
own model of `Vec::insert` refuses an index equal to the length, where std appends; the wrapper is
there so that this model, std's, is the one the extraction reads. -/
@[rust_fun "json::bounded::insert_at"]
def bounded.insert_at {T : Type _} (entries : alloc.vec.Vec T) (index : Std.Usize) (value : T) :
    Result (alloc.vec.Vec T) :=
  if index.val ≤ entries.val.length then
    if h : entries.val.length < Usize.max then
      ok (.from (entries.val.insertIdx index.val value)
        (List.length_insertIdx_le_succ.trans (Nat.succ_le_of_lt h)))
    else fail .maximumSizeExceeded
  else fail .panic

@[rust_const "core::char::methods::{char}::REPLACEMENT_CHARACTER"]
def core.char.methods.Char.REPLACEMENT_CHARACTER : Result Char := ok '�'

/-- `char::from_u32`: the character, where the value is a Unicode scalar value. -/
@[rust_fun "core::char::methods::{char}::from_u32"]
def core.char.methods.Char.from_u32 (x : Std.U32) : Result (Option Char) :=
  ok (if x.val.isValidChar then some (Char.ofNat x.val) else none)

@[rust_fun "core::convert::{core::convert::TryFrom<@T, @U, !>}::try_from"]
def core.convert.TryFromTUNever.Blanket.try_from {T : Type _} {U : Type _}
    (inst : core.convert.Into U T) (x : U) : Result (core.result.Result T Never) := do
  let y ← inst.into x
  ok (.Ok y)

/-- `must_use`: the value. -/
@[rust_fun "core::hint::must_use"]
def core.hint.must_use {T : Type} (x : T) : Result T := ok x

/-- `size_of`: zero, as it only sizes a first reservation. -/
@[rust_fun "core::mem::size_of"]
def core.mem.size_of (_ : Type _) : Result Std.Usize := ok 0#usize

@[rust_fun "core::mem::take"]
def core.mem.take {T : Type _} (inst : core.default.Default T) (x : T) : Result (T × T) := do
  let d ← inst.default
  ok (x, d)

@[rust_fun "core::num::{u8}::is_ascii"]
def core.num.U8.is_ascii (x : Std.U8) : Result Bool := ok (decide (x.val < 128))

@[rust_fun "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (r : core.ops.range.Range Std.Usize) (s : Str) : Result (Option Str) :=
  ok (strRange r s)

@[rust_fun "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (r : core.ops.range.Range Std.Usize) (s : Str) : Result (Option Str × (Option Str → Str)) := do
  let (o, back) ← core.slice.index.SliceIndexRangeUsizeSlice.get_mut r s
  ok (strRange r s, fun t => if (strRange r s).isSome then back t else s)

@[rust_fun "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked :
    core.ops.range.Range Std.Usize → ConstRawPtr Str → Result (ConstRawPtr Str) :=
  fun _ _ => fail .undef

@[rust_fun "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut :
    core.ops.range.Range Std.Usize → MutRawPtr Str → Result (MutRawPtr Str) :=
  fun _ _ => fail .undef

/-- `&s[r]`: the bytes `r` cuts, which panics off a character or outside the text. -/
@[rust_fun "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (r : core.ops.range.Range Std.Usize) (s : Str) : Result Str :=
  match strRange r s with
  | some t => ok t
  | none => fail .panic

@[rust_fun "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::Range<usize>, str, str>}::index_mut"]
def core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (r : core.ops.range.Range Std.Usize) (s : Str) : Result (Str × (Str → Str)) :=
  match strRange r s with
  | some _ => core.slice.index.SliceIndexRangeUsizeSlice.index_mut r s
  | none => fail .panic

@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (inst : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | none, none => ok true
  | some x, some y => inst.eq x y
  | _, _ => ok false

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _)
    (_ : Option Never) : Result (Option T) :=
  ok none

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U)) (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => inst.call_once f x

@[rust_fun "core::option::{core::option::Option<@T>}::as_mut"]
def core.option.Option.as_mut {T : Type _} (o : Option T) :
    Result (Option T × (Option T → Option T)) :=
  ok (o, fun o' => match o with | some _ => o' | none => none)

@[rust_fun "core::option::{core::option::Option<@T>}::map_or"]
def core.option.Option.map_or {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T U) (o : Option T) (d : U) (f : F) : Result U :=
  match o with
  | some x => inst.call_once f x
  | none => ok d

/-- `Option::unwrap_or_default`: the value, or the default. -/
@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type} (inst : core.default.Default T) :
    Option T → Result T
  | some x => ok x
  | none => inst.default

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  ok o

/-- `Result::ok`: the value, or nothing for an error. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T E : Type} : core.result.Result T E → Result (Option T)
  | .Ok x => .ok (some x)
  | .Err _ => .ok none

@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (s : Str) : Result (Slice Std.U8) := ok s

@[rust_fun "core::str::{str}::get"]
def core.str.Str.get {I : Type _} {O : Type _} (inst : core.slice.index.SliceIndex I Str O)
    (s : Str) (i : I) : Result (Option O) :=
  inst.get i s

@[rust_fun "core::str::{str}::len"]
def core.str.Str.len (s : Str) : Result Std.Usize := ok (Slice.len s)

@[rust_fun "core::str::converts::from_utf8"]
def core.str.converts.from_utf8 (b : Slice Std.U8) :
    Result (core.result.Result Str core.str.error.Utf8Error) :=
  if String.validateUTF8 (bytesOf b.val) then ok (.Ok b)
  else ok (.Err (.ofNatCore (validPrefix b.val) (by
    have := b.property
    have : validPrefix b.val ≤ b.val.length := by
      unfold validPrefix
      cases h : (List.range (b.val.length + 1)).reverse.find? _ with
      | none => simp
      | some k =>
        have := List.mem_of_find?_eq_some h
        simp only [List.mem_reverse, List.mem_range] at this
        simp only [Option.getD_some]; omega
    have := Usize.cMax_bound
    scalar_tac)))

@[rust_fun "core::str::error::{core::str::error::Utf8Error}::valid_up_to"]
def core.str.error.Utf8Error.valid_up_to (e : core.str.error.Utf8Error) : Result Std.Usize := ok e

@[rust_fun "json::de::struct_from_value"]
def de.struct_from_value {F : Type _} (_ : de.Fields F) :
    read.Parser → F → Result ((core.result.Result Unit error.Error) × read.Parser × F) :=
  fun _ _ => fail .panic

@[rust_fun "json::de::unsigned_value"]
def de.unsigned_value : read.Parser → Std.U64 → Str →
    Result ((core.result.Result Std.U64 error.Error) × read.Parser) :=
  fun _ _ _ => fail .panic

@[rust_fun "json::de::value_elements"]
def de.value_elements {E : Type _} (_ : de.Elements E) :
    read.Parser → E → Result ((core.result.Result Unit error.Error) × read.Parser × E) :=
  fun _ _ => fail .panic

@[rust_fun "json::error::{json::error::Error}::at"]
def error.Error.at (e : error.Error) (_ : Std.Usize) : Result error.Error := ok e

@[rust_fun "json::error::{json::error::Error}::custom"]
def error.Error.custom {T0 : Type _} (_ : core.fmt.Display T0) (_ : T0) :
    Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::error::{json::error::Error}::duplicate_field"]
def error.Error.duplicate_field (_ : Str) : Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::error::{json::error::Error}::invalid_length"]
def error.Error.invalid_length (_ : Std.Usize) (_ : Str) : Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::error::{json::error::Error}::invalid_type"]
def error.Error.invalid_type (_ : error.Unexpected) (_ : Str) : Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::error::{json::error::Error}::invalid_value"]
def error.Error.invalid_value (_ : error.Unexpected) (_ : Str) :
    Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::error::{json::error::Error}::locate"]
def error.Error.locate (e : error.Error) (_ : Slice Std.U8) : Result error.Error :=
  ok e

@[rust_fun "json::error::{json::error::Error}::missing_field"]
def error.Error.missing_field (_ : Str) : Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::error::{json::error::Syntax}::message"]
def error.Syntax.message (_ : error.Syntax) : Result Str := ok (.from [] (by simp))

@[rust_fun "json::read::{json::read::Parser<'a>}::check_value"]
def read.Parser.check_value :
    read.Parser → Result ((core.result.Result Unit error.Error) × read.Parser) :=
  fun _ => fail .panic

/-! ## Floats

`number::f64_from_parts` is the one float computation the text parser makes, and Aeneas has no
floats, so it is stated here in Lean's `Float` as the Rust writes it. The model assumes that
`Float` is IEEE 754 binary64 and that `UInt64.toFloat`, `*`, `/`, `==`, `isInf` and negation are
binary64's conversion and operations, rounding to nearest with ties to even, as Rust's `as f64`
and `f64` operations are. Lean compiles them to the C operations on `double`, and the kernel sees
none of their values, so no theorem here rests on what they compute: the theorems name the
significand and exponent a read passes, and the float is this function of them. -/

/-- serde_json's power-of-ten table, `POW10` in `src/number.rs`: binary64's nearest float to each
power of ten from 1e0 to 1e308, which Rust's literals are, by its bits. -/
def number.pow10Bits : List UInt64 := [
  0x3FF0000000000000, 0x4024000000000000, 0x4059000000000000, 0x408F400000000000,
  0x40C3880000000000, 0x40F86A0000000000, 0x412E848000000000, 0x416312D000000000,
  0x4197D78400000000, 0x41CDCD6500000000, 0x4202A05F20000000, 0x42374876E8000000,
  0x426D1A94A2000000, 0x42A2309CE5400000, 0x42D6BCC41E900000, 0x430C6BF526340000,
  0x4341C37937E08000, 0x4376345785D8A000, 0x43ABC16D674EC800, 0x43E158E460913D00,
  0x4415AF1D78B58C40, 0x444B1AE4D6E2EF50, 0x4480F0CF064DD592, 0x44B52D02C7E14AF6,
  0x44EA784379D99DB4, 0x45208B2A2C280291, 0x4554ADF4B7320335, 0x4589D971E4FE8402,
  0x45C027E72F1F1281, 0x45F431E0FAE6D721, 0x46293E5939A08CEA, 0x465F8DEF8808B024,
  0x4693B8B5B5056E17, 0x46C8A6E32246C99C, 0x46FED09BEAD87C03, 0x4733426172C74D82,
  0x476812F9CF7920E3, 0x479E17B84357691B, 0x47D2CED32A16A1B1, 0x48078287F49C4A1D,
  0x483D6329F1C35CA5, 0x48725DFA371A19E7, 0x48A6F578C4E0A061, 0x48DCB2D6F618C879,
  0x4911EFC659CF7D4C, 0x49466BB7F0435C9E, 0x497C06A5EC5433C6, 0x49B18427B3B4A05C,
  0x49E5E531A0A1C873, 0x4A1B5E7E08CA3A8F, 0x4A511B0EC57E649A, 0x4A8561D276DDFDC0,
  0x4ABABA4714957D30, 0x4AF0B46C6CDD6E3E, 0x4B24E1878814C9CE, 0x4B5A19E96A19FC41,
  0x4B905031E2503DA9, 0x4BC4643E5AE44D13, 0x4BF97D4DF19D6057, 0x4C2FDCA16E04B86D,
  0x4C63E9E4E4C2F344, 0x4C98E45E1DF3B015, 0x4CCF1D75A5709C1B, 0x4D03726987666191,
  0x4D384F03E93FF9F5, 0x4D6E62C4E38FF872, 0x4DA2FDBB0E39FB47, 0x4DD7BD29D1C87A19,
  0x4E0DAC74463A989F, 0x4E428BC8ABE49F64, 0x4E772EBAD6DDC73D, 0x4EACFA698C95390C,
  0x4EE21C81F7DD43A7, 0x4F16A3A275D49491, 0x4F4C4C8B1349B9B5, 0x4F81AFD6EC0E1411,
  0x4FB61BCCA7119916, 0x4FEBA2BFD0D5FF5B, 0x502145B7E285BF99, 0x50559725DB272F7F,
  0x508AFCEF51F0FB5F, 0x50C0DE1593369D1B, 0x50F5159AF8044462, 0x512A5B01B605557B,
  0x516078E111C3556D, 0x5194971956342AC8, 0x51C9BCDFABC1357A, 0x5200160BCB58C16C,
  0x52341B8EBE2EF1C7, 0x526922726DBAAE39, 0x529F6B0F092959C7, 0x52D3A2E965B9D81D,
  0x53088BA3BF284E24, 0x533EAE8CAEF261AD, 0x53732D17ED577D0C, 0x53A7F85DE8AD5C4F,
  0x53DDF67562D8B363, 0x5412BA095DC7701E, 0x5447688BB5394C25, 0x547D42AEA2879F2E,
  0x54B249AD2594C37D, 0x54E6DC186EF9F45C, 0x551C931E8AB87173, 0x5551DBF316B346E8,
  0x558652EFDC6018A2, 0x55BBE7ABD3781ECA, 0x55F170CB642B133F, 0x5625CCFE3D35D80E,
  0x565B403DCC834E12, 0x569108269FD210CB, 0x56C54A3047C694FE, 0x56FA9CBC59B83A3D,
  0x5730A1F5B8132466, 0x5764CA732617ED80, 0x5799FD0FEF9DE8E0, 0x57D03E29F5C2B18C,
  0x58044DB473335DEF, 0x583961219000356B, 0x586FB969F40042C5, 0x58A3D3E2388029BB,
  0x58D8C8DAC6A0342A, 0x590EFB1178484135, 0x59435CEAEB2D28C1, 0x59783425A5F872F1,
  0x59AE412F0F768FAD, 0x59E2E8BD69AA19CC, 0x5A17A2ECC414A03F, 0x5A4D8BA7F519C84F,
  0x5A827748F9301D32, 0x5AB7151B377C247E, 0x5AECDA62055B2D9E, 0x5B22087D4358FC82,
  0x5B568A9C942F3BA3, 0x5B8C2D43B93B0A8C, 0x5BC19C4A53C4E697, 0x5BF6035CE8B6203D,
  0x5C2B843422E3A84D, 0x5C6132A095CE4930, 0x5C957F48BB41DB7C, 0x5CCADF1AEA12525B,
  0x5D00CB70D24B7379, 0x5D34FE4D06DE5057, 0x5D6A3DE04895E46D, 0x5DA066AC2D5DAEC4,
  0x5DD4805738B51A75, 0x5E09A06D06E26112, 0x5E400444244D7CAB, 0x5E7405552D60DBD6,
  0x5EA906AA78B912CC, 0x5EDF485516E7577F, 0x5F138D352E5096AF, 0x5F48708279E4BC5B,
  0x5F7E8CA3185DEB72, 0x5FB317E5EF3AB327, 0x5FE7DDDF6B095FF1, 0x601DD55745CBB7ED,
  0x6052A5568B9F52F4, 0x60874EAC2E8727B1, 0x60BD22573A28F19D, 0x60F2357684599702,
  0x6126C2D4256FFCC3, 0x615C73892ECBFBF4, 0x6191C835BD3F7D78, 0x61C63A432C8F5CD6,
  0x61FBC8D3F7B3340C, 0x62315D847AD00087, 0x6265B4E5998400A9, 0x629B221EFFE500D4,
  0x62D0F5535FEF2084, 0x630532A837EAE8A5, 0x633A7F5245E5A2CF, 0x63708F936BAF85C1,
  0x63A4B378469B6732, 0x63D9E056584240FE, 0x64102C35F729689F, 0x6444374374F3C2C6,
  0x647945145230B378, 0x64AF965966BCE056, 0x64E3BDF7E0360C36, 0x6518AD75D8438F43,
  0x654ED8D34E547314, 0x6583478410F4C7EC, 0x65B819651531F9E8, 0x65EE1FBE5A7E7861,
  0x6622D3D6F88F0B3D, 0x665788CCB6B2CE0C, 0x668D6AFFE45F818F, 0x66C262DFEEBBB0F9,
  0x66F6FB97EA6A9D38, 0x672CBA7DE5054486, 0x6761F48EAF234AD4, 0x679671B25AEC1D89,
  0x67CC0E1EF1A724EB, 0x680188D357087713, 0x6835EB082CCA94D7, 0x686B65CA37FD3A0D,
  0x68A11F9E62FE4448, 0x68D56785FBBDD55A, 0x690AC1677AAD4AB1, 0x6940B8E0ACAC4EAF,
  0x6974E718D7D7625A, 0x69AA20DF0DCD3AF1, 0x69E0548B68A044D6, 0x6A1469AE42C8560C,
  0x6A498419D37A6B8F, 0x6A7FE52048590673, 0x6AB3EF342D37A408, 0x6AE8EB0138858D0A,
  0x6B1F25C186A6F04C, 0x6B537798F4285630, 0x6B88557F31326BBB, 0x6BBE6ADEFD7F06AA,
  0x6BF302CB5E6F642A, 0x6C27C37E360B3D35, 0x6C5DB45DC38E0C82, 0x6C9290BA9A38C7D1,
  0x6CC734E940C6F9C6, 0x6CFD022390F8B837, 0x6D3221563A9B7323, 0x6D66A9ABC9424FEB,
  0x6D9C5416BB92E3E6, 0x6DD1B48E353BCE70, 0x6E0621B1C28AC20C, 0x6E3BAA1E332D728F,
  0x6E714A52DFFC6799, 0x6EA59CE797FB817F, 0x6EDB04217DFA61DF, 0x6F10E294EEBC7D2C,
  0x6F451B3A2A6B9C76, 0x6F7A6208B5068394, 0x6FB07D457124123D, 0x6FE49C96CD6D16CC,
  0x7019C3BC80C85C7F, 0x70501A55D07D39CF, 0x708420EB449C8843, 0x70B9292615C3AA54,
  0x70EF736F9B3494E9, 0x7123A825C100DD11, 0x7158922F31411456, 0x718EB6BAFD91596B,
  0x71C33234DE7AD7E3, 0x71F7FEC216198DDC, 0x722DFE729B9FF153, 0x7262BF07A143F6D4,
  0x72976EC98994F489, 0x72CD4A7BEBFA31AB, 0x73024E8D737C5F0B, 0x7336E230D05B76CD,
  0x736C9ABD04725481, 0x73A1E0B622C774D0, 0x73D658E3AB795204, 0x740BEF1C9657A686,
  0x74417571DDF6C814, 0x7475D2CE55747A18, 0x74AB4781EAD1989E, 0x74E10CB132C2FF63,
  0x75154FDD7F73BF3C, 0x754AA3D4DF50AF0B, 0x7580A6650B926D67, 0x75B4CFFE4E7708C0,
  0x75EA03FDE214CAF1, 0x7620427EAD4CFED6, 0x7654531E58A03E8C, 0x768967E5EEC84E2F,
  0x76BFC1DF6A7A61BB, 0x76F3D92BA28C7D15, 0x7728CF768B2F9C5A, 0x775F03542DFB8370,
  0x779362149CBD3226, 0x77C83A99C3EC7EB0, 0x77FE494034E79E5C, 0x7832EDC82110C2F9,
  0x7867A93A2954F3B8, 0x789D9388B3AA30A5, 0x78D27C35704A5E67, 0x79071B42CC5CF601,
  0x793CE2137F743382, 0x79720D4C2FA8A031, 0x79A6909F3B92C83D, 0x79DC34C70A777A4D,
  0x7A11A0FC668AAC70, 0x7A46093B802D578C, 0x7A7B8B8A6038AD6F, 0x7AB137367C236C65,
  0x7AE585041B2C477F, 0x7B1AE64521F7595E, 0x7B50CFEB353A97DB, 0x7B8503E602893DD2,
  0x7BBA44DF832B8D46, 0x7BF06B0BB1FB384C, 0x7C2485CE9E7A065F, 0x7C59A742461887F6,
  0x7C9008896BCF54FA, 0x7CC40AABC6C32A38, 0x7CF90D56B873F4C7, 0x7D2F50AC6690F1F8,
  0x7D63926BC01A973B, 0x7D987706B0213D0A, 0x7DCE94C85C298C4C, 0x7E031CFD3999F7B0,
  0x7E37E43C8800759C, 0x7E6DDD4BAA009303, 0x7EA2AA4F4A405BE2, 0x7ED754E31CD072DA,
  0x7F0D2A1BE4048F90, 0x7F423A516E82D9BA, 0x7F76C8E5CA239029, 0x7FAC7B1F3CAC7433,
  0x7FE1CCF385EBC8A0
]

/-- `POW10.get(k)`. -/
def number.pow10 (k : Nat) : Option Float := (number.pow10Bits[k]?).map Float.ofBits

/-- `f64_from_parts`'s loop from `value` and `exponent`, given `fuel` passes. Below the table each
pass divides by 1e308 and adds 308 to a negative exponent, so `|exponent| / 308 + 1` passes reach
the table or zero. -/
def number.scaled (value : Float) (exponent : Int) : Nat → Option Float
  | 0 => none
  | fuel + 1 =>
    match number.pow10 exponent.natAbs with
    | some pow =>
      if 0 ≤ exponent then
        let scaled := value * pow
        if scaled.isInf then none else some scaled
      else some (value / pow)
    | none =>
      if value == 0 then some value
      else if 0 ≤ exponent then none
      else number.scaled (value / Float.ofBits 0x7FE1CCF385EBC8A0) (exponent + 308) fuel

/-- `f64_from_parts`: `significand × 10^exponent` as serde_json values it without its
`float_roundtrip` feature, negated where `positive` is false, or `None` past the largest float. -/
@[rust_fun "json::number::f64_from_parts"]
def number.f64_from_parts (positive : Bool) (significand : Std.U64) (exponent : Std.I32) :
    Result (Option F64) :=
  ok ((number.scaled (UInt64.ofBitVec significand.bv).toFloat exponent.val
    (exponent.val.natAbs / 308 + 1)).map fun value => if positive then value else -value)

/-- `release` ends the parser, which frees or forgets what it holds. -/
@[rust_fun "json::read::{json::read::Parser<'a>}::release"]
def read.Parser.release (_ : read.Parser) : Result Unit := ok ()

/-- The value of eight decimal digits, the first the most significant. -/
def eightValue (ds : List Nat) : Nat := ds.foldl (fun v d => v * 10 + (d - 0x30)) 0

/-- The eight octets of `word`, little-endian: the first in its lowest octet. -/
def wordOctets (word : Nat) : List Nat := (List.range 8).map fun i => word / 256 ^ i % 256

/-- `eight_digits` gives the value of the word's eight octets read as decimal digits, the first in
its lowest octet, or `None` where one isn't a digit. Kani proves this of the Rust code on every
word (`src/read/proofs.rs`, `the_value_of_every_eight_digits`). -/
@[rust_fun "json::read::eight_digits"]
def read.eight_digits (word : Std.U64) : Result (Option Std.U64) :=
  ok (if (wordOctets word.val).all (fun b => 0x30 ≤ b ∧ b ≤ 0x39)
    then some ⟨BitVec.ofNat 64 (eightValue (wordOctets word.val))⟩ else none)

/-- What `word_hit` answers of a key's text at `start`: a length `q` of 1 to 16, and for `q` up to
8 the text's first `q` octets, a missing one read as zero, against the first word's, whose other
octets are zero; past 8, the text's 8 octets at `start` against the first word and its 8 ending
`q` octets in against the second. -/
def wordHit (src : List Std.U8) (start q : Nat) (first last : List Std.U8) : Prop :=
  1 ≤ q ∧ q ≤ 16 ∧ start < src.length ∧
    if q ≤ 8 then
      ∀ i < 8, if i < q then src.getD (start + i) 0#u8 = first.getD i 0#u8
        else first.getD i 0#u8 = 0#u8
    else
      start + q ≤ src.length ∧ ∀ i < 8, src.getD (start + i) 0#u8 = first.getD i 0#u8 ∧
        src.getD (start + q - 8 + i) 0#u8 = last.getD i 0#u8

instance (src : List Std.U8) (start q : Nat) (first last : List Std.U8) :
    Decidable (wordHit src start q first last) := by
  unfold wordHit; infer_instance

/-- `word_hit` compares a key's text with a predicted name's words. Kani proves this of the Rust
code on every text of up to 18 octets (`src/read/proofs.rs`, `the_word_compare_is_its_byte_model`):
the compare reads no octet past `start + 16`. -/
@[rust_fun "json::read::word_hit"]
def read.word_hit (src : Slice Std.U8) (start : Std.Usize) (field : de.KeyField) : Result Bool :=
  ok (decide (wordHit src.val start.val field.len.val (field.words.val.getD 0 (Array.repeat 8#usize 0#u8)).val
    (field.words.val.getD 1 (Array.repeat 8#usize 0#u8)).val))

/-- A predicted name, for a duplicate field's error: no theorem reads one. -/
@[rust_fun "json::read::predicted_name"]
def read.predicted_name : de.StructTable → Std.Usize → Result String :=
  fun _ _ => alloc.string.String.new

/-- A struct's members read from a `Value`, which a text parser never walks. -/
@[rust_fun "json::de::members_from_value"]
def de.members_from_value {S : Type _} (_ : de.FieldSlots S) :
    read.Parser → S → de.StructTable → Result ((core.result.Result Unit error.Error) × read.Parser × S) :=
  fun _ _ _ => fail .panic

@[rust_fun "json::de::{json::de::StructTable<'t>}::unknown_field"]
def de.StructTable.unknown_field (_ : de.StructTable) (_ : Str) : Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::de::Fields::unknown_field"]
def de.Fields.unknown_field.default {Self : Type _} (_ : de.Fields Self) (_ : Self) (_ : Str) :
    Result error.Error :=
  ok (error.Error.blank .Data)

@[rust_fun "json::tree::{json::tree::Tree<'a>}::array_len"]
def tree.Tree.array_len : tree.Tree → Result (Option Std.Usize) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::enter"]
def tree.Tree.enter : tree.Tree → Result ((core.result.Result Unit error.Error) × tree.Tree) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::invalid_type"]
def tree.Tree.invalid_type : tree.Tree → Str → Result (error.Error × tree.Tree) :=
  fun _ _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::leave"]
def tree.Tree.leave : tree.Tree → Result tree.Tree :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::next_element"]
def tree.Tree.next_element : tree.Tree → Result (Bool × tree.Tree) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::next_key"]
def tree.Tree.next_key : tree.Tree → Result ((Option String) × tree.Tree) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::peek"]
def tree.Tree.peek : tree.Tree → Result (Option Std.U8) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::take"]
def tree.Tree.take : tree.Tree → Result tree.Tree :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::take_if_null"]
def tree.Tree.take_if_null : tree.Tree → Result (Bool × tree.Tree) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::take_if_string"]
def tree.Tree.take_if_string : tree.Tree → Result ((Option String) × tree.Tree) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::take_if_unsigned"]
def tree.Tree.take_if_unsigned : tree.Tree → Std.U64 → Result ((Option Std.U64) × tree.Tree) :=
  fun _ _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::take_number"]
def tree.Tree.take_number : tree.Tree → Result (number.Num × tree.Tree) :=
  fun _ => fail .panic

@[rust_fun "json::tree::{json::tree::Tree<'a>}::take_string"]
def tree.Tree.take_string : tree.Tree → Result (String × tree.Tree) :=
  fun _ => fail .panic

/-! ## The `Value` decoder's, `Map`'s and the writer's externals

What `src/value/decode.rs`, `src/map.rs` and the writer leave external, each as the standard
library documents it. A `str` or a `String` is ordered by its UTF-8 bytes, lexicographically, as
`Ord for str` compares them. A `BTreeMap` holds its entries in key order, each key once, by the
`Ord` its operations take; an iterator yields what is left in order. `binary_search_by` answers
the first place whose element isn't less, `Ok` where it is equal: on a sorted slice of distinct
keys, the one answer the documentation allows. `Number::as_f64`, `f64::is_finite` and
`From<Num> for Number` are written as `src/number.rs` writes them; `write_finite_f64` writes a
finite float in its shortest round-trip form (Ryu's), which no model here computes, so it stays
opaque and a theorem over a written float takes its text as a premise. `Map`'s iterator yields the
small map's or the `BTreeMap`'s entries, as `src/map.rs`'s macro writes it. `Tree::take_value`,
like the other walks of a tree, isn't reached from text. -/

/-- The lexicographic order of two byte strings. -/
def bytesCmp : List Std.U8 → List Std.U8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys =>
    match compare a.val b.val with
    | .eq => bytesCmp xs ys
    | o => o

@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type _} {N : Std.Usize}
    (a : Array T N) : Result (core.array.iter.IntoIter T N) :=
  ok ⟨a.val⟩

@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type _} {N : Std.Usize}
    (it : core.array.iter.IntoIter T N) : Result (Option T × core.array.iter.IntoIter T N) :=
  match it.rest with
  | [] => ok (none, it)
  | x :: rest => ok (some x, ⟨rest⟩)

@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (b : Bool) (x : T) : Result (Option T) :=
  ok (if b then some x else none)

@[rust_fun "core::cmp::{core::cmp::Ordering}::is_lt"]
def core.cmp.Ordering.is_lt (o : Ordering) : Result Bool := ok (o == .lt)

/-- A pair's `Debug`, of a message: no theorem reads one. -/
@[rust_fun "core::fmt::{core::fmt::Debug<(@U, @T)>}::fmt"]
def Pair.Insts.CoreFmtDebug.fmt {U : Type _} {T : Type _} (_ : core.fmt.Debug U)
    (_ : core.fmt.Debug T) (_ : U × T) (f : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (.Ok (), f)

/-- One step of `Iterator::position`: the next item, and the count `n` of the items before it. -/
def positionStep {Self : Type} {P : Type} {Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item) (p : core.ops.function.FnMut P Item Bool)
    (st : Self × P × Std.Usize) :
    Result (ControlFlow (Self × P × Std.Usize) ((Option Std.Usize) × Self)) := do
  let (s, g, n) := st
  let (o, s) ← it.next s
  match o with
  | none => ok (.done (none, s))
  | some x =>
    let (b, g) ← p.call_mut g x
    if b then ok (.done (some n, s))
    else
      let n1 ← n + 1#usize
      ok (.cont (s, g, n1))

/-- `Iterator::position`: the count of items before the first that `p` holds of, the iterator past it. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::position"]
def core.iter.traits.iterator.Iterator.position.default {Self : Type} {P : Type}
    {Clause0_Item : Type} (it : core.iter.traits.iterator.Iterator Self Clause0_Item)
    (p : core.ops.function.FnMut P Clause0_Item Bool) (self : Self) (f : P) :
    Result ((Option Std.Usize) × Self) :=
  loop (positionStep it p) (self, f, 0#usize)

/-- `Iterator::size_hint`'s default: nothing known. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::size_hint"]
def core.iter.traits.iterator.Iterator.size_hint.default {Self : Type _} {Clause0_Item : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Clause0_Item) (_ : Self) :
    Result (Std.Usize × (Option Std.Usize)) :=
  ok (0#usize, none)

@[rust_fun "core::f64::{f64}::is_finite"]
def core.f64.F64.is_finite (x : F64) : Result Bool := ok (!x.isNaN && !x.isInf)

@[rust_fun "core::num::{i64}::unsigned_abs"]
def core.num.I64.unsigned_abs (x : Std.I64) : Result Std.U64 :=
  ok ⟨BitVec.ofNat 64 x.val.natAbs⟩

@[rust_fun "core::num::{usize}::saturating_mul"]
def core.num.Usize.saturating_mul (x y : Std.Usize) : Result Std.Usize :=
  ok ⟨BitVec.ofNat _ (Min.min (UScalar.max .Usize) (x.val * y.val))⟩

@[rust_fun "core::ops::bit::{core::ops::bit::BitAnd<&'0 u8, u8, u8>}::bitand"]
def Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand (x y : Std.U8) : Result Std.U8 := ok (x &&& y)

@[rust_fun "core::option::{core::option::Option<@T>}::as_deref"]
def core.option.Option.as_deref {T : Type _} {Target : Type _} (inst : core.ops.deref.Deref T Target) :
    Option T → Result (Option Target)
  | none => ok none
  | some x => do
    let y ← inst.deref x
    Std.Result.ok (some y)

@[rust_fun "core::result::{core::result::Result<@T, @E>}::err"]
def core.result.Result.err {T : Type _} {E : Type _} : core.result.Result T E → Result (Option E)
  | .Ok _ => Std.Result.ok none
  | .Err e => Std.Result.ok (some e)

/-- The lexicographic order of two lists by an `Ord`. -/
def listCmp {T : Type _} (inst : core.cmp.Ord T) : List T → List T → Result Ordering
  | [], [] => ok .eq
  | [], _ :: _ => ok .lt
  | _ :: _, [] => ok .gt
  | a :: xs, b :: ys => do
    let o ← inst.cmp a b
    match o with
    | .eq => listCmp inst xs ys
    | o => ok o

@[rust_fun "core::slice::cmp::{core::cmp::Ord<[@T]>}::cmp"]
def Slice.Insts.CoreCmpOrd.cmp {T : Type _} (inst : core.cmp.Ord T) (a b : Slice T) :
    Result Ordering :=
  listCmp inst a.val b.val

/-- The first index of `l` from `n` on whose element `p` holds, and `p` after it. -/
def positionFrom {T : Type _} {P : Type _} (p : core.ops.function.FnMut P T Bool) :
    List T → P → Nat → Result (Option Nat × P)
  | [], g, _ => ok (none, g)
  | x :: rest, g, n => do
    let (b, g) ← p.call_mut g x
    if b then ok (some n, g) else positionFrom p rest g (n + 1)

@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::position"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position {T : Type _}
    {P : Type _} (p : core.ops.function.FnMut P T Bool) (it : core.slice.iter.Iter T) (f : P) :
    Result ((Option Std.Usize) × (core.slice.iter.Iter T)) := do
  let (o, _) ← positionFrom p (it.slice.val.drop it.i) f 0
  match o with
  | none => ok (none, { it with i := it.slice.val.length })
  | some n =>
    if h : n < 2 ^ UScalarTy.Usize.numBits then
      ok (some (Usize.ofNatCore n h), { it with i := it.i + n + 1 })
    else fail .integerOverflow

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) := ok s.val.head?

@[rust_fun "core::slice::{[@T]}::last"]
def core.slice.Slice.last {T : Type _} (s : Slice T) : Result (Option T) := ok s.val.getLast?

@[rust_fun "core::slice::{[@T]}::first_chunk"]
def core.slice.Slice.first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.val.length then
    ok (some (Array.from (s.val.take N.val) (by simp [List.length_take]; omega)))
  else ok none

/-- The first index of `l` from `n` on whose element `f` doesn't order `.lt`, with what it orders. -/
def searchFrom {T : Type _} {F : Type _} (f : core.ops.function.FnMut F T Ordering) :
    List T → F → Nat → Result (Nat × Bool)
  | [], _, n => ok (n, false)
  | x :: rest, g, n => do
    let (o, g) ← f.call_mut g x
    match o with
    | .lt => searchFrom f rest g (n + 1)
    | .eq => ok (n, true)
    | .gt => ok (n, false)

@[rust_fun "core::slice::{[@T]}::binary_search_by"]
def core.slice.Slice.binary_search_by {T : Type _} {F : Type _}
    (f : core.ops.function.FnMut F T Ordering) (s : Slice T) (g : F) :
    Result (core.result.Result Std.Usize Std.Usize) := do
  let (n, found) ← searchFrom f s.val g 0
  if h : n < 2 ^ UScalarTy.Usize.numBits then
    ok (if found then .Ok (Usize.ofNatCore n h) else .Err (Usize.ofNatCore n h))
  else fail .integerOverflow

/-- Whether `f` holds of every two neighbours of `l`. -/
def sortedBy {T : Type _} {F : Type _} (f : core.ops.function.FnMut F (T × T) Bool) :
    List T → F → Result Bool
  | a :: b :: rest, g => do
    let (ok', g) ← f.call_mut g (a, b)
    if ok' then sortedBy f (b :: rest) g else ok false
  | _, _ => ok true

@[rust_fun "core::slice::{[@T]}::is_sorted_by"]
def core.slice.Slice.is_sorted_by {T : Type _} {F : Type _}
    (f : core.ops.function.FnMut F (T × T) Bool) (s : Slice T) (g : F) : Result Bool :=
  sortedBy f s.val g

@[rust_fun "core::slice::{core::default::Default<&'0 [@T]>}::default"]
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (.from [] (by simp))

@[rust_fun "core::str::traits::{core::cmp::PartialOrd<str, str>}::partial_cmp"]
def Str.Insts.CoreCmpPartialOrdStr.partial_cmp (a b : Str) : Result (Option Ordering) :=
  ok (some (bytesCmp a.val b.val))

@[rust_fun "core::str::traits::{core::cmp::Ord<str>}::cmp"]
def Str.Insts.CoreCmpOrd.cmp (a b : Str) : Result Ordering := ok (bytesCmp a.val b.val)

/-- The bytes of `s` from `start` on, when `start` is inside `s` and on a character. -/
def strFrom (start : Std.Usize) (s : Str) : Option Str :=
  if start.val ≤ s.val.length ∧ charBoundary s.val start.val then
    some (.from (s.val.drop start.val) (by have := s.property; simp only [List.length_drop]; omega))
  else none

@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) : Result (Option Str) :=
  ok (strFrom r.start s)

@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_mut
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) :
    Result ((Option Str) × (Option Str → Str)) :=
  match strFrom r.start s with
  | none => ok (none, fun _ => s)
  | some t => ok (some t, fun o => match o with
    | some t' =>
      if h : (s.val.take r.start.val ++ t'.val).length ≤ Usize.max then .from _ h else s
    | none => s)

/-- `get_unchecked` on a raw pointer, which safe code never calls: it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked :
    core.ops.range.RangeFrom Std.Usize → ConstRawPtr Str → Result (ConstRawPtr Str) :=
  fun _ _ => fail .panic

/-- `get_unchecked_mut` on a raw pointer, which safe code never calls: it fails. -/
@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::get_unchecked_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.get_unchecked_mut :
    core.ops.range.RangeFrom Std.Usize → MutRawPtr Str → Result (MutRawPtr Str) :=
  fun _ _ => fail .panic

@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) : Result Str :=
  match strFrom r.start s with
  | some t => ok t
  | none => fail .panic

@[rust_fun
  "core::str::traits::{core::slice::index::SliceIndex<core::ops::range::RangeFrom<usize>, str, str>}::index_mut"]
def core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr.index_mut
    (r : core.ops.range.RangeFrom Std.Usize) (s : Str) : Result (Str × (Str → Str)) :=
  match strFrom r.start s with
  | some t => ok (t, fun t' =>
      if h : (s.val.take r.start.val ++ t'.val).length ≤ Usize.max then .from _ h else s)
  | none => fail .panic

@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def Pair.Insts.CoreCmpPartialEqPair.eq {U : Type _} {T : Type _} (eu : core.cmp.PartialEq U U)
    (et : core.cmp.PartialEq T T) (a b : U × T) : Result Bool := do
  let same ← eu.eq a.1 b.1
  if same then et.eq a.2 b.2 else ok false

/-- The entries of `l` before `key`'s place, the entry of `key` if there is one, and the rest. -/
def btreeSplit {K : Type _} {V : Type _} (inst : core.cmp.Ord K) (key : K) :
    List (K × V) → Result (List (K × V) × Option (K × V) × List (K × V))
  | [] => ok ([], none, [])
  | (k, v) :: rest => do
    let o ← inst.cmp k key
    match o with
    | .lt => do
      let (before, found, after) ← btreeSplit inst key rest
      ok ((k, v) :: before, found, after)
    | .eq => ok ([], some (k, v), rest)
    | .gt => ok ([], none, (k, v) :: rest)

@[rust_fun
  "alloc::collections::btree::map::entry::{alloc::collections::btree::map::entry::Entry<'a, @K, @V, @A>}::or_insert"]
def alloc.collections.btree.map.entry.Entry.or_insert {K : Type _} {V : Type _} {A : Type _}
    (_ : core.cmp.Ord K) (_ : core.alloc.AllocatorClone A) :
    alloc.collections.btree.map.entry.Entry K V A → V →
      Result (V × (V → alloc.collections.btree.map.entry.Entry K V A))
  | .Occupied e, _ => ok (e.value, fun v => .Occupied { e with value := v })
  | .Vacant e, v => ok (v, fun v => .Occupied ⟨e.before, e.key, v, e.after⟩)

/-- The entries an entry leaves its map with. -/
def entryEntries {K : Type _} {V : Type _} {A : Type _} :
    alloc.collections.btree.map.entry.Entry K V A → List (K × V)
  | .Occupied e => e.before ++ (e.key, e.value) :: e.after
  | .Vacant e => e.before ++ e.after

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::entry"]
def alloc.collections.btree.map.BTreeMap.entry {K : Type _} {V : Type _} {A : Type _}
    (_ : core.alloc.AllocatorClone A) (inst : core.cmp.Ord K)
    (m : alloc.collections.btree.map.BTreeMap K V A) (key : K) :
    Result ((alloc.collections.btree.map.entry.Entry K V A) ×
      (alloc.collections.btree.map.entry.Entry K V A → alloc.collections.btree.map.BTreeMap K V A)) := do
  let (before, found, after) ← btreeSplit inst key m.entries
  let e := match found with
    | some (k, v) => .Occupied ⟨before, k, v, after⟩
    | none => .Vacant ⟨before, key, after⟩
  ok (e, fun e => ⟨entryEntries e⟩)

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::contains_key"]
def alloc.collections.btree.map.BTreeMap.contains_key {K : Type _} {V : Type _} {A : Type _}
    {Q : Type _} (_ : core.alloc.AllocatorClone A) (borrow : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (inst : core.cmp.Ord Q) (m : alloc.collections.btree.map.BTreeMap K V A)
    (key : Q) : Result Bool :=
  m.entries.anyM fun (k, _) => do
    let q ← borrow.borrow k
    let o ← inst.cmp q key
    ok (o == Ordering.eq)

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::insert"]
def alloc.collections.btree.map.BTreeMap.insert {K : Type _} {V : Type _} {A : Type _}
    (_ : core.alloc.AllocatorClone A) (inst : core.cmp.Ord K)
    (m : alloc.collections.btree.map.BTreeMap K V A) (key : K) (value : V) :
    Result ((Option V) × (alloc.collections.btree.map.BTreeMap K V A)) := do
  let (before, found, after) ← btreeSplit inst key m.entries
  match found with
  | some (k, old) => ok (some old, ⟨before ++ (k, value) :: after⟩)
  | none => ok (none, ⟨before ++ (key, value) :: after⟩)

/-- `m` with `(key, value)` inserted, a later value for a key taking its place. -/
def btreeInsertAll {K : Type _} {V : Type _} {A : Type _} (inst : core.cmp.Ord K) :
    alloc.collections.btree.map.BTreeMap K V A → List (K × V) →
      Result (alloc.collections.btree.map.BTreeMap K V A)
  | m, [] => ok m
  | m, (k, v) :: rest => do
    let (before, found, after) ← btreeSplit inst k m.entries
    let k' := match found with | some (k', _) => k' | none => k
    btreeInsertAll inst ⟨before ++ (k', v) :: after⟩ rest

/-- The items an iterator yields, at most `fuel` of them, and whether it ran out first. -/
def drain {I : Type _} {T : Type _} (it : core.iter.traits.iterator.Iterator I T) :
    Nat → I → Result (List T × Bool)
  | 0, _ => ok ([], false)
  | fuel + 1, s => do
    let (o, s) ← it.next s
    match o with
    | none => ok ([], true)
    | some x => do
      let (xs, done) ← drain it fuel s
      ok (x :: xs, done)

/-- `BTreeMap::from_iter`: the map of the items, the last value of a key kept, as `insert` keeps
it. An iterator yields at most `usize::MAX` items here, since the one this crate collects is a
`Vec`'s. -/
@[rust_fun
  "alloc::collections::btree::map::{core::iter::traits::collect::FromIterator<alloc::collections::btree::map::BTreeMap<@K, @V, alloc::alloc::Global>, (@K, @V)>}::from_iter"]
def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreIterTraitsCollectFromIteratorPair.from_iter
    {K : Type _} {V : Type _} {I : Type _} {IntoIter : Type _} (inst : core.cmp.Ord K)
    (into : core.iter.traits.collect.IntoIterator I (K × V) IntoIter) (items : I) :
    Result (alloc.collections.btree.map.BTreeMap K V alloc.alloc.Global) := do
  let it ← into.into_iter items
  let (xs, done) ← drain into.iteratorInst (Usize.max + 1) it
  if done then btreeInsertAll inst ⟨[]⟩ xs else fail .panic

@[rust_fun
  "alloc::collections::btree::map::{alloc::collections::btree::map::BTreeMap<@K, @V, @A>}::iter"]
def alloc.collections.btree.map.BTreeMap.iter {K : Type _} {V : Type _} {A : Type _}
    (_ : core.alloc.AllocatorClone A) (m : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.Iter K V) :=
  ok ⟨m.entries⟩

@[rust_fun
  "alloc::string::{core::cmp::PartialEq<alloc::string::String, alloc::string::String>}::eq"]
def alloc.string.String.Insts.CoreCmpPartialEqString.eq (a b : String) : Result Bool :=
  ok (decide (a = b))

@[rust_fun
  "alloc::string::{core::cmp::PartialOrd<alloc::string::String, alloc::string::String>}::partial_cmp"]
def alloc.string.String.Insts.CoreCmpPartialOrdString.partial_cmp (a b : String) :
    Result (Option Ordering) :=
  ok (some (bytesCmp (utf8 a) (utf8 b)))

@[rust_fun "alloc::string::{core::cmp::Ord<alloc::string::String>}::cmp"]
def alloc.string.String.Insts.CoreCmpOrd.cmp (a b : String) : Result Ordering :=
  ok (bytesCmp (utf8 a) (utf8 b))

/-- `String::with_capacity`: an empty string, its capacity not modelled. -/
@[rust_fun "alloc::string::{alloc::string::String}::with_capacity"]
def alloc.string.String.with_capacity (_ : Std.Usize) : Result String := ok ""

/-- `String::reserve` changes the capacity only, which isn't modelled. -/
@[rust_fun "alloc::string::{alloc::string::String}::reserve"]
def alloc.string.String.reserve (s : String) (_ : Std.Usize) : Result String := ok s

@[rust_fun
  "alloc::vec::into_iter::{core::iter::traits::iterator::Iterator<alloc::vec::into_iter::IntoIter<@T, @A>, @T>}::size_hint"]
def alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.size_hint {T : Type _}
    {_A : Type _} (it : alloc.vec.into_iter.IntoIter T) : Result (Std.Usize × (Option Std.Usize)) :=
  let n : Std.Usize := Usize.ofNatCore (alloc.vec.Vec.val it).length (by
    have := alloc.vec.Vec.property it; have := Usize.cMax_bound; scalar_tac)
  ok (n, some n)

/-- A `Vec`'s capacity, which Aeneas doesn't model: its length, as for a `String`. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::capacity"]
def alloc.vec.Vec.capacity {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) : Result Std.Usize :=
  ok (Usize.ofNatCore v.val.length (by have := v.property; have := Usize.cMax_bound; scalar_tac))

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::truncate"]
def alloc.vec.Vec.truncate {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (n : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  ok (.from (v.val.take n.val) (by have := v.property; simp only [List.length_take]; omega))

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_slice"]
def alloc.vec.Vec.as_slice {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) : Result (Slice T) :=
  ok (.from v.val v.property)

/-- `Vec::split_off(at)`: the elements from `at` on, which the vector gives up; it panics past the
length. -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::split_off"]
def alloc.vec.Vec.split_off {T : Type _} {A : Type _} (_ : core.clone.Clone A)
    (v : alloc.vec.Vec T) (at_ : Std.Usize) : Result ((alloc.vec.Vec T) × (alloc.vec.Vec T)) :=
  if at_.val ≤ v.val.length then
    ok (.from (v.val.drop at_.val) (by have := v.property; simp only [List.length_drop]; omega),
      .from (v.val.take at_.val) (by have := v.property; simp only [List.length_take]; omega))
  else fail .panic

@[rust_fun "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type _) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

/-- `ct_hex::digit`: the hexadecimal digit of the nibble's low four bits, in the case given. -/
@[rust_fun "ct_hex::digit"]
def ct_hex.digit (nibble : Std.U8) (case : ct_hex.Case) : Result Std.U8 :=
  let d := nibble.val % 16
  ok ⟨BitVec.ofNat 8 (if d < 10 then 0x30 + d else
    (match case with | .Lower => 0x61 | .Upper => 0x41) + (d - 10))⟩

@[rust_fun
  "json::map::{core::iter::traits::iterator::Iterator<json::map::Iter<'a>, (&'a alloc::string::String, &'a json::value::Value)>}::next"]
def map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAStringSharedAValue.next
    (it : map.Iter) : Result ((Option (String × value.Value)) × map.Iter) :=
  match it with
  | .Small inner => do
    let (o, inner) ← core.slice.iter.IteratorSliceIter.next inner
    ok (o, .Small inner)
  | .Large inner =>
    match inner.rest with
    | [] => ok (none, .Large inner)
    | x :: rest => ok (some x, .Large ⟨rest⟩)

@[rust_fun "json::number::{json::number::Number}::as_f64"]
def number.Number.as_f64 (n : number.Number) : Result (Option F64) :=
  ok (some (match n.n with
    | .PosInt u => (UInt64.ofBitVec u.bv).toFloat
    | .NegInt i => -((UInt64.ofNat i.val.natAbs).toFloat)
    | .Float f => f))

/-- `write_finite_f64` appends a finite float's shortest round-trip text (Ryu's), which no model
here computes: a theorem over a written float takes this text as its premise. -/
@[rust_fun "json::number::write_finite_f64"]
opaque number.write_finite_f64 : String → F64 → Result String

@[rust_fun "json::number::{core::convert::From<json::number::Number, json::number::Num>}::from"]
def number.Number.Insts.CoreConvertFromNum.from (n : number.Num) : Result number.Number :=
  ok ⟨match n with
    | .U64 u => .PosInt u
    | .I64 i => if 0 ≤ i.val then .PosInt ⟨BitVec.ofNat 64 i.val.toNat⟩ else .NegInt i
    | .F64 f => .Float (if !f.isNaN && !f.isInf then f else 0.0)⟩

@[rust_fun "json::tree::{json::tree::Tree<'a>}::take_value"]
def tree.Tree.take_value : tree.Tree → Result (value.Value × tree.Tree) :=
  fun _ => fail .panic

end json
