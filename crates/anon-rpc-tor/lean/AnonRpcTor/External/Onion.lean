/-
The external functions the onion group's functions reach, defined from the Rust documentation or
bound to the proved crate that implements them.
- The `TryFrom` conversions between integers are `Ok` of the value when it fits the target and
  `Err` otherwise (Aeneas's `tryFromUScalar` for unsigned sources); `[T; N]::try_from(Vec<T>)` is
  `Ok` of the elements when the length is `N` and gives the vector back otherwise.
- `char::from(u8)` is the code point of the same value (Latin-1).
- `String` is Lean's `String`, as Aeneas maps it: `with_capacity` is empty (the capacity is not
  observable), `push` appends the character, and `deref` is the UTF-8 bytes.
- `Vec::truncate` keeps the first `len` elements; `bool::then_some`, `Option::and_then`,
  `Option::flatten`, `Result::err` and `Result::is_ok_and` are the standard library's
  definitions, calling the closure through its `FnOnce` instance.
- `u8::abs_diff` is the distance of the two values; `u8::is_ascii_alphanumeric` is `0-9`, `A-Z`
  or `a-z`; `<[u8]>::eq_ignore_ascii_case` is equal lengths and equal bytes after mapping `A-Z`
  to `a-z`.
- `RangeInclusive::contains` is `start <= x` and then `x <= end`, or `x < end` once the range is
  exhausted (its `RangeBounds` end is excluded then), with the comparisons' instances.
- `<[T]>::ends_with` compares the last `needle.len()` elements in order with `==`;
  `split_first` and `split_last_chunk` are the first element and the rest, or the last `N`
  elements and what comes before, and `None` when the slice is too short.
- `str::from_utf8` is `Ok` when the bytes are valid UTF-8 and `Err` otherwise, with `std`'s
  `Utf8Error`: `valid_up_to` is where the first ill-formed sequence starts and `error_len` is the
  length of its maximal valid prefix (Unicode Table 3-7), or `None` when the input ends inside it.
- The `ecc_25519` field operations are curve25519's own extraction (`Ecc25519.Funs`), whose
  proofs give their values modulo 2^255 - 19.
- `base32_values` is the table its `const fn` builds: the value of each character of the
  alphabet `a-z2-7`, in either case, and `0x80` for every other byte.
- `last_dot` is the index of the last `.` in the bytes, or `None`.
- `base64_unpadded` is ct-base64's own `encode` with `StandardUnpadded`, and `object_base64`
  removes the newlines (`str::replace('\n', "")`) and runs ct-base64's own `decode` with
  `Standard`, its error becoming `BadObjectBase64`. ct-base64's package proves both against RFC
  4648 section 4 (`ct_base64.encode_spec`, `ct_base64.decode_spec`).
- `names_distinct` says that the strings the spans cut from the text are pairwise distinct; a
  span cuts the text as `text.get(start..end).unwrap_or("")` does.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import Ct.Funs
public import Ed25519.Funs
public import Ecc25519.Funs
public import CtBase64.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace anon_rpc_tor

@[rust_fun
  "alloc::vec::{core::convert::TryFrom<[@T; @N], alloc::vec::Vec<@T>, alloc::vec::Vec<@T>>}::try_from"]
def Array.Insts.CoreConvertTryFromVecVec.try_from
    {T : Type _} (_A : Type _) (N : Std.Usize) (v : alloc.vec.Vec T) :
    Result (core.result.Result (Array T N) (alloc.vec.Vec T)) :=
  if h : v.val.length = N.val then ok (.Ok (Array.make N v.val h)) else ok (.Err v)

@[rust_fun "core::char::convert::{core::convert::From<char, u8>}::from"]
def Char.Insts.CoreConvertFromU8.from (b : Std.U8) : Result Char := ok (Char.ofNat b.val)

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u16, u64, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, u64, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, i32, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from (i : Std.I32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  if 0 ≤ i.val then
    ok (.Ok (UScalar.ofNatCore (ty := .Usize) i.val.toNat (by
      have h1 := i.hBounds
      have h2 : UScalarTy.Usize.numBits ≥ 32 := by
        simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp [*]
      have h3 : (2 : Nat) ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) h2
      simp only [IScalarTy.numBits] at h1
      omega)))
  else ok (.Err ())

/-- A `String`'s UTF-8 bytes as octets. -/
def onionStringBytes (s : String) : List Std.U8 := s.toByteArray.data.toList.map fun b => ⟨b.toBitVec⟩

@[rust_fun
  "alloc::string::{core::ops::deref::Deref<alloc::string::String, str>}::deref"]
def alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (s : String) : Result Str :=
  if h : (onionStringBytes s).length ≤ Usize.max then ok (Slice.from (onionStringBytes s) h)
  else fail .panic

@[rust_fun "alloc::string::{alloc::string::String}::push"]
def alloc.string.String.push (s : String) (c : Char) : Result String := ok (s.push c)

@[rust_fun "alloc::string::{alloc::string::String}::with_capacity"]
def alloc.string.String.with_capacity (_ : Std.Usize) : Result String := ok ""

@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (b : Bool) (t : T) : Result (Option T) :=
  ok (if b then some t else none)

@[rust_fun "core::num::{u8}::abs_diff"]
def core.num.U8.abs_diff (a b : Std.U8) : Result Std.U8 :=
  if a.val ≤ b.val then b - a else a - b

/-- `u8::is_ascii_alphanumeric` on the value. -/
def asciiAlphanumeric (n : Nat) : Bool :=
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122)

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then
    {T : Type _} {U : Type _} {F : Type _} (opsfunctionFnOnceFTupleTOptionInst :
    core.ops.function.FnOnce F T (Option U)) (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x

@[rust_fun
  "core::option::{core::option::Option<core::option::Option<@T>>}::flatten"]
def core.option.OptionOption.flatten {T : Type _} (o : Option (Option T)) : Result (Option T) :=
  ok o.join

@[rust_fun "core::result::{core::result::Result<@T, @E>}::err"]
def core.result.Result.err {T : Type _} {E : Type _} (r : core.result.Result T E) :
    Result (Option E) :=
  match r with
  | .Ok _ => ok none
  | .Err e => ok (some e)

/-- `==` on two lists element by element in order, stopping at the first unequal pair. -/
def onionListEq {T : Type _} (inst : core.cmp.PartialEq T T) : List T → List T → Result Bool
  | [], [] => ok true
  | a :: rest, b :: rest' => do
    let e ← inst.eq a b
    if e then onionListEq inst rest rest' else ok false
  | _, _ => ok false

@[rust_fun "core::slice::{[@T]}::ends_with"]
def core.slice.Slice.ends_with {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T)
    (s needle : Slice T) : Result Bool :=
  if needle.length ≤ s.length then
    onionListEq cmpPartialEqInst (s.val.drop (s.length - needle.length)) needle.val
  else ok false

@[rust_fun "core::slice::{[@T]}::split_last_chunk"]
def core.slice.Slice.split_last_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option ((Slice T) × (Array T N))) :=
  if h : N.val ≤ s.length then
    ok (some (Slice.from (s.val.take (s.length - N.val)) (by
        have := s.property; simp only [List.length_take]; omega),
      Array.make N (s.val.drop (s.length - N.val)) (by
        simp only [List.length_drop, Slice.length] at h ⊢; omega)))
  else ok none

/-- ASCII lower case of a byte's value. -/
def asciiLower (n : Nat) : Nat := if 65 ≤ n ∧ n ≤ 90 then n + 32 else n

@[rust_fun "core::slice::ascii::{[u8]}::eq_ignore_ascii_case"]
def core.slice.ascii.SliceU8.eq_ignore_ascii_case (a b : Slice Std.U8) : Result Bool :=
  ok (decide (a.val.map (fun x => asciiLower x.val) = b.val.map (fun x => asciiLower x.val)))

/-- A `str`'s bytes as a `ByteArray`. -/
def onionStrBytes (s : Slice Std.U8) : ByteArray := ⟨(s.val.map fun b => UInt8.ofBitVec b.bv).toArray⟩

/-- The length of the UTF-8 sequence a lead byte starts (Unicode Table 3-7), or 0 for a byte no
well-formed sequence starts with. -/
def utf8Width (b : Nat) : Nat :=
  if b ≤ 0x7F then 1
  else if 0xC2 ≤ b ∧ b ≤ 0xDF then 2
  else if 0xE0 ≤ b ∧ b ≤ 0xEF then 3
  else if 0xF0 ≤ b ∧ b ≤ 0xF4 then 4
  else 0

/-- Whether `c` may follow the lead byte `b` as the second byte (Table 3-7). -/
def utf8Second (b c : Nat) : Bool :=
  if b = 0xE0 then 0xA0 ≤ c ∧ c ≤ 0xBF
  else if b = 0xED then 0x80 ≤ c ∧ c ≤ 0x9F
  else if b = 0xF0 then 0x90 ≤ c ∧ c ≤ 0xBF
  else if b = 0xF4 then 0x80 ≤ c ∧ c ≤ 0x8F
  else 0x80 ≤ c ∧ c ≤ 0xBF

/-- The sequence starting at `bs` after its lead byte `b` of width `w`: `.ok` when its `w - 1`
continuation bytes are there and in range, else `std`'s `error_len`: `some i` when byte `i` is
out of range, `none` when the input ends first. -/
def utf8Cont (b w : Nat) : Nat → List Nat → Except (Option Nat) Unit
  | i, bs =>
    if i ≥ w then .ok ()
    else match bs with
      | [] => .error none
      | c :: rest =>
        if (if i = 1 then utf8Second b c else (0x80 ≤ c ∧ c ≤ 0xBF : Bool)) then
          utf8Cont b w (i + 1) rest
        else .error (some i)
  termination_by i => w - i

/-- `std`'s validation scan: none when the bytes are UTF-8, else the index of the first bad
sequence and its `error_len`. -/
def utf8Scan : Nat → List Nat → Option (Nat × Option Nat)
  | _, [] => none
  | pos, b :: rest =>
    let w := utf8Width b
    if w = 0 then some (pos, some 1)
    else match utf8Cont b w 1 rest with
      | .ok () => utf8Scan (pos + w) (rest.drop (w - 1))
      | .error e => some (pos, e)
  termination_by _ bs => bs.length

/-- `Utf8Error` at the scan's error: `valid_up_to` and `error_len` (at most 3). -/
def utf8ErrorOf (s : Slice Std.U8) : core.str.error.Utf8Error :=
  match utf8Scan 0 (s.val.map (·.val)) with
  | some (v, e) =>
    { valid_up_to := UScalar.ofNatCore (ty := .Usize) (min v s.length) (by
        have := s.property; simp only [Slice.length] at *; scalar_tac)
      error_len := e.map fun n =>
        UScalar.ofNatCore (ty := .U8) (n % 4) (by simp only [UScalarTy.numBits]; omega) }
  | none => { valid_up_to := UScalar.ofNatCore (ty := .Usize) s.length (by
      have := s.property; simp only [Slice.length] at *; scalar_tac), error_len := none }

@[rust_fun "core::str::converts::from_utf8"]
def core.str.converts.from_utf8 (s : Slice Std.U8) :
    Result (core.result.Result Str core.str.error.Utf8Error) :=
  if (onionStrBytes s).IsValidUTF8 then ok (.Ok s) else ok (.Err (utf8ErrorOf s))

/-- The base32 value of a byte (rend-spec-v3 section 6's alphabet `a-z2-7`, either case), or
`0x80` for a byte outside it. -/
def base32Value (n : Nat) : Nat :=
  if 97 ≤ n ∧ n ≤ 122 then n - 97
  else if 65 ≤ n ∧ n ≤ 90 then n - 65
  else if 50 ≤ n ∧ n ≤ 55 then n - 24
  else 128

theorem base32Value_lt (n : Nat) : base32Value n < 256 := by
  unfold base32Value; split_ifs <;> omega

/-- [anon_rpc_tor::onion::address::base32_values]:
    Source: 'crates/anon-rpc-tor/src/onion/address.rs', lines 194:0-205:1 -/
def onion.address.base32_values : Result (Array Std.U8 256#usize) :=
  ok (Array.make 256#usize (List.ofFn fun (i : Fin 256) =>
    UScalar.ofNatCore (ty := .U8) (base32Value i.val) (by
      have := base32Value_lt i.val; simp only [UScalarTy.numBits]; omega)) (List.length_ofFn))

/-- The index of the last `.` in a list of bytes. -/
def lastDot (l : List Std.U8) : Option Nat :=
  match (l.reverse.findIdx? fun b => b.val = 46) with
  | none => none
  | some k => some (l.length - 1 - k)

/-- [anon_rpc_tor::onion::address::last_dot]:
    Source: 'crates/anon-rpc-tor/src/onion/address.rs', lines 225:0-227:1 -/
def onion.address.last_dot (s : Slice Std.U8) : Result (Option Std.Usize) :=
  match h : lastDot s.val with
  | none => ok none
  | some k => ok (some (UScalar.ofNatCore (ty := .Usize) k (by
      have hs := s.property
      rw [Usize.max_def, Usize.numBits_def] at hs
      have hp : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
      unfold lastDot at h
      split at h
      · simp at h
      · cases h; omega)))

/-- [anon_rpc_tor::onion::desc::base64_unpadded]:
    Source: 'crates/anon-rpc-tor/src/onion/desc.rs', lines 358:0-360:1 -/
def onion.desc.base64_unpadded (s : Slice Std.U8) : Result String :=
  _root_.ct_base64.encode s .StandardUnpadded

/-- Whether byte `i` of `l` starts a character: `0`, the length, or a byte outside
`0x80..=0xBF` (`str::is_char_boundary`). -/
def onionCharBoundary (l : List Std.U8) (i : Nat) : Bool :=
  i = 0 || i = l.length || (i < l.length && !(128 ≤ (l.getD i 0#u8).val && (l.getD i 0#u8).val ≤ 191))

/-- The bytes `text.get(start..end).unwrap_or("")` gives. -/
def spanBytes (text : List Std.U8) (sp : onion.rules.Span) : List Std.U8 :=
  if sp.start.val ≤ sp.«end».val ∧ sp.«end».val ≤ text.length ∧
      onionCharBoundary text sp.start.val ∧ onionCharBoundary text sp.«end».val then
    (text.drop sp.start.val).take (sp.«end».val - sp.start.val)
  else []

/-- [anon_rpc_tor::onion::inner::names_distinct]:
    Source: 'crates/anon-rpc-tor/src/onion/inner.rs', lines 560:0-564:1 -/
def onion.inner.names_distinct (text : Str) (spans : Slice onion.rules.Span) : Result Bool :=
  ok (decide (spans.val.map (spanBytes text.val)).Nodup)

/-- The bytes of `data.replace('\n', "")`: the text without its newlines. -/
def withoutNewlines (data : Str) : Slice Std.U8 :=
  Slice.from (data.val.filter fun b => b.val ≠ 10) (by
    have h1 := data.property
    have h2 := List.length_filter_le (fun b : Std.U8 => decide (b.val ≠ 10)) data.val
    omega)

/-- [anon_rpc_tor::onion::rules::object_base64]:
    Source: 'crates/anon-rpc-tor/src/onion/rules.rs', lines 58:0-61:1 -/
def onion.rules.object_base64 (data : Str) :
    Result (core.result.Result (alloc.vec.Vec Std.U8) onion.rules.NetdocError) := do
  let r ← _root_.ct_base64.decode (withoutNewlines data) .Standard
  match r with
  | .Ok v => ok (.Ok v)
  | .Err _ => ok (.Err .BadObjectBase64)

/-- curve25519's field one, a value in its extraction and a constant in this one. -/
@[rust_const "ecc_25519::field::radix51::{ecc_25519::field::FieldElement}::ONE"]
def ecc_25519.field.radix51.FieldElement.ONE := (ok _root_.ecc_25519.field.radix51.FieldElement.ONE : Result _)

end anon_rpc_tor
