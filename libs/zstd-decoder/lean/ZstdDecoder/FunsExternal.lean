/-
The items the extraction reaches and Aeneas's library does not define, written by hand from the
Rust documentation. `check.sh` fails when the extraction needs any other.
- `&[T] != [U; N]` is true unless the lengths match and every pair of items is equal.
- `TryFrom<usize>` for `u8` is `Ok` below 256 and `Err` otherwise.
- `i16::unsigned_abs` is the absolute value as a `u16`, which holds every one, `i16::MIN`'s
  included.
- `Option::or` is the first option when it is `Some`, and the second otherwise.
- `<[T]>::split_first` is the first element and the rest, or `None` for an empty slice.
- `<[T]>::split_at_checked` is `split_at` when the index is at most the length, and `None` past it.
- `<[T]>::as_chunks::<N>` is the slice's whole runs of `N` elements, in order, and the fewer than
  `N` elements left after them; `N` of 0 panics, as Rust refuses it at compile time.
- `<[T]>::as_chunks_mut::<N>` is `as_chunks`, and writing its runs and rest back is the slice of
  their elements in order.
- `TryFrom<u32>` and `TryFrom<usize>` for an integer type are `Ok` when the value fits, and `Err`
  otherwise.
- `ilog2` is the floor of the base-2 logarithm, and panics on 0; `checked_ilog2` is `None` on 0.
- `usize::wrapping_neg` is `0 - x` modulo 2^usize::BITS.
- `Option<&T>::copied` is the same option, a reference being its value here.
- `<[T]>::last` is the last element, or `None` for an empty slice.
- `<[T]>::first_chunk::<N>` is the first `N` elements, or `None` when there are fewer.
- `<[T]>::first_chunk_mut::<N>` is `first_chunk`, and writing a chunk back replaces the first
  `N` elements.
- `<[MaybeUninit<T>]>::write_copy_of_slice` panics when the lengths differ, and otherwise writes
  each element of the source.
- `core::hint::select_unpredictable` is the first value when the condition holds, and the second
  otherwise.
- `panic_bounds_check` and `panic_const_shl_overflow` panic.
- `MaybeUninit::new` writes its value.
- `u64::trailing_zeros` is the number of zero bits below the lowest set bit, and 64 for 0.
- `Option`'s `?` continues with a `Some` value and returns `None` from the function otherwise.
- `Result::unwrap_or_default` is the `Ok` value, or the type's default for an `Err`.
- `wild`, kept opaque by `check.sh`, is modelled from its source (src/wild.rs), as below. Each
  model follows the Rust line by line; the one raw-pointer step, `window`'s unaligned load, is the
  safe load of the same eight bytes, and outside the frame the model panics. Proofs/Loads.lean
  shows on the model that `fill` never reaches that panic. The Kani harnesses of
  src/wild/proofs.rs check the Rust against the same bounds:
  - `batch` is 0 when the frame is shorter than 8 bytes or a reader's 8 bytes pass its end, and
    otherwise the lowest place over 8, plus 1. Harness: `a_batch_starts_within_the_frame`.
  - `Loads::new` starts with no windows left; `readers` returns the readers. Both copy fields.
  - `Loads::next` asserts the frame is `new`'s, starts a batch when none is left (`None` when
    the batch is empty, and the readers as the batch's start otherwise), and loads each reader's
    window: its 8 bytes from `pos`, little-endian, with bit 0 set, shifted up by `shift`.
    Harness: `the_windows_of_every_batch_load_inside_the_frame`, which runs `new`, `next` and
    `advance` in every order up to four loads and checks each unaligned load inside the frame.
  - `Loads::advance` asserts a window is left, takes one, moves each reader as
    `Reader::advance` does, and at a batch's end asserts some reader moved. Harnesses:
    `a_window_keeps_the_next_within_the_frame` (one move keeps the next window inside) and
    `advance_refuses_a_move_with_no_load` (the first assert).
- `Debug` for `TryFromIntError` writes to a formatter, which the extraction models as opaque, and
  succeeds; only a panic's message reaches it.
-/
module
public import Aeneas
public import ZstdDecoder.Types
@[expose] public section
open Aeneas Aeneas.Std Result

namespace zstd_decoder
set_option linter.dupNamespace false

/-- Item-by-item equality of two lists under `PartialEq`; lists of different lengths differ. -/
def listEq {T U : Type _} (inst : core.cmp.PartialEq T U) : List T → List U → Result Bool
  | [], [] => ok true
  | a :: l, b :: m => do
    let e ← inst.eq a b
    if e then listEq inst l m else ok false
  | _, _ => ok false

@[rust_fun
  "core::array::equality::{core::cmp::PartialEq<&'0 [@T], [@U; @N]>}::ne"]
def Shared0Slice.Insts.CoreCmpPartialEqArray.ne {T : Type _} {U : Type _} {N : Std.Usize}
    (inst : core.cmp.PartialEq T U) (s : Slice T) (a : Array U N) : Result Bool := do
  let e ← listEq inst s.val a.val
  ok (!e)

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u8, usize,
      core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun "core::num::{i16}::unsigned_abs"]
def core.num.I16.unsigned_abs (x : Std.I16) : Result Std.U16 :=
  ok ⟨BitVec.ofNat _ x.val.natAbs⟩

@[rust_fun "core::option::{core::option::Option<@T>}::or"]
def core.option.Option.or {T : Type _} (a b : Option T) : Result (Option T) :=
  match a with
  | some x => ok (some x)
  | none => ok b

@[rust_fun "core::slice::{[@T]}::split_first"]
def core.slice.Slice.split_first {T : Type _} (s : Slice T) : Result (Option (T × (Slice T))) :=
  match h : s.val with
  | [] => ok none
  | a :: l => ok (some (a,
      Slice.from l (by have := s.property; rw [h] at this; simp at this; omega)))

@[rust_fun "core::slice::{[@T]}::split_at_checked"]
def core.slice.Slice.split_at_checked {T : Type _} (s : Slice T) (n : Std.Usize) :
    Result (Option ((Slice T) × (Slice T))) :=
  if n.val ≤ s.length then do
    let p ← core.slice.Slice.split_at s n
    ok (some p)
  else ok none

/-- The whole runs of `n` elements of a list, in order. -/
def chunksOf {T : Type _} (n : Std.Usize) (hn : 0 < n.val) (l : List T) : List (Array T n) :=
  if h : n.val ≤ l.length then
    Array.make n (l.take n.val) (by simp; omega) :: chunksOf n hn (l.drop n.val)
  else []
termination_by l.length
decreasing_by simp; omega

theorem chunksOf_length {T : Type _} (n : Std.Usize) (hn : 0 < n.val) (l : List T) :
    (chunksOf n hn l).length = l.length / n.val := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    unfold chunksOf
    split
    · rename_i hle
      simp only [List.length_cons]
      rw [ih (l.length - n.val) (by omega) (l.drop n.val) (by simp)]
      have : l.length = (l.length - n.val) + n.val := by omega
      subst h
      conv => rhs; rw [this]
      rw [Nat.add_div_right _ hn]
    · rename_i hlt
      simp only [List.length_nil]
      subst h
      exact (Nat.div_eq_of_lt (by omega)).symm

@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Slice (Array T N)) × (Slice T)) :=
  if hn : 0 < N.val then
    ok (Slice.from (chunksOf N hn s.val) (by
          rw [chunksOf_length]; have := s.property
          exact le_trans (Nat.div_le_self _ _) this),
      Slice.from (s.val.drop (s.val.length / N.val * N.val)) (by have := s.property; simp; omega))
  else fail .panic


@[rust_fun "core::slice::{[@T]}::as_chunks_mut"]
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) × (((Slice (Array T N)) × (Slice T)) → Slice T)) :=
  do
  let p ← core.slice.Slice.as_chunks N s
  ok (p, fun q =>
    let l := q.1.val.flatMap (·.val) ++ q.2.val
    if h : l.length ≤ Usize.max then Slice.from l h else s)

/-- Fallible conversion of an unsigned value to `i16`. -/
def tryFromI16 {srcTy : UScalarTy} (i : UScalar srcTy) :
    Result (core.result.Result Std.I16 core.num.error.TryFromIntError) :=
  if i.val ≤ 32767 then ok (.Ok ⟨BitVec.ofNat _ i.val⟩) else ok (.Err ())

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, u32, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : Std.U32) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u16, u32, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : Std.U32) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<i16, u32, core::num::error::TryFromIntError>}::try_from"]
def I16.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : Std.U32) :
    Result (core.result.Result Std.I16 core.num.error.TryFromIntError) :=
  tryFromI16 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u16, usize, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u32, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize i

@[rust_fun "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt (_ : core.num.error.TryFromIntError)
    (f : core.fmt.Formatter) : Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (.Ok (), f)

@[rust_fun "core::num::{u16}::ilog2"]
def core.num.U16.ilog2 (x : Std.U16) : Result Std.U32 :=
  if x.val = 0 then fail .panic else ok ⟨BitVec.ofNat _ (Nat.log2 x.val)⟩

@[rust_fun "core::num::{u32}::ilog2"]
def core.num.U32.ilog2 (x : Std.U32) : Result Std.U32 :=
  if x.val = 0 then fail .panic else ok ⟨BitVec.ofNat _ (Nat.log2 x.val)⟩

@[rust_fun "core::num::{u32}::checked_ilog2"]
def core.num.U32.checked_ilog2 (x : Std.U32) : Result (Option Std.U32) :=
  if x.val = 0 then ok none else ok (some ⟨BitVec.ofNat _ (Nat.log2 x.val)⟩)

@[rust_fun "core::num::{usize}::wrapping_neg"]
def core.num.Usize.wrapping_neg (x : Std.Usize) : Result Std.Usize :=
  ok ⟨-x.bv⟩

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  ok o

@[rust_fun "core::panicking::panic_const::panic_const_shl_overflow"]
def core.panicking.panic_const.panic_const_shl_overflow : Result Never := fail .panic

@[rust_fun "core::panicking::panic_bounds_check"]
def core.panicking.panic_bounds_check (_ _ : Std.Usize) : Result Never := fail .panic

@[rust_fun "core::slice::{[@T]}::last"]
def core.slice.Slice.last {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.getLast?

@[rust_fun "core::slice::{[@T]}::first_chunk"]
def core.slice.Slice.first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.val.length then ok (some (Array.make N (s.val.take N.val) (by simp; omega)))
  else ok none

@[rust_fun "core::slice::{[@T]}::first_chunk_mut"]
def core.slice.Slice.first_chunk_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N) × (Option (Array T N) → Slice T)) :=
  do
  let o ← core.slice.Slice.first_chunk N s
  ok (o, fun o' => match o' with
    | some a =>
      if h : (a.val ++ s.val.drop N.val).length ≤ Usize.max then Slice.from (a.val ++ s.val.drop N.val) h
      else s
    | none => s)

@[rust_fun "core::mem::maybe_uninit::{[core::mem::maybe_uninit::MaybeUninit<@T>]}::write_copy_of_slice"]
def core.mem.maybe_uninit.SliceMaybeUninit.write_copy_of_slice {T : Type _} (_ : core.marker.Copy T)
    (dst : Slice (core.mem.maybe_uninit.MaybeUninit T)) (src : Slice T) :
    Result (Slice T × (Slice T → Slice (core.mem.maybe_uninit.MaybeUninit T))) :=
  if dst.val.length = src.val.length then
    ok (src, fun s' => Slice.from (s'.val.map some) (by have := s'.property; simpa using this))
  else fail .panic

@[rust_fun "core::hint::select_unpredictable"]
def core.hint.select_unpredictable {T : Type _} (b : Bool) (t f : T) : Result T :=
  ok (if b then t else f)

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (i : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize i

@[rust_fun "core::mem::maybe_uninit::{core::mem::maybe_uninit::MaybeUninit<@T>}::new"]
def core.mem.maybe_uninit.MaybeUninit.new {T : Type _} (x : T) :
    Result (core.mem.maybe_uninit.MaybeUninit T) :=
  ok (some x)

/-- The zero bits below the lowest set bit of a positive number. -/
def trailingZeros (n : Nat) : Nat :=
  if h : n = 0 then 0 else if n % 2 = 1 then 0 else trailingZeros (n / 2) + 1
termination_by n
decreasing_by omega

@[rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros (x : Std.U64) : Result Std.U32 :=
  ok ⟨BitVec.ofNat _ (if x.val = 0 then 64 else trailingZeros x.val)⟩

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} (o : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some v => ok (.Continue v)
  | none => ok (.Break none)

@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _)
    (_ : Option Never) : Result (Option T) :=
  ok none

@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_default"]
def core.result.Result.unwrap_or_default {T : Type _} {E : Type _}
    (inst : core.default.Default T) (r : core.result.Result T E) : Result T :=
  match r with
  | .Ok v => ok v
  | .Err _ => inst.default

/-- The first least of a list, as `Iterator::min` returns. -/
def usizeMin : List Std.Usize → Option Std.Usize
  | [] => none
  | x :: xs => some (match usizeMin xs with
    | none => x
    | some m => if m < x then m else x)

/-- The last greatest of a list, as `Iterator::max` returns. -/
def usizeMax : List Std.Usize → Option Std.Usize
  | [] => none
  | x :: xs => some (match usizeMax xs with
    | none => x
    | some m => if x ≤ m then m else x)

def wild.batch (readers : Std.Array (Std.Usize × Std.U32) 4#usize) (len : Std.Usize) :
    Result Std.Usize :=
  match Std.Usize.checked_sub len 8#usize with
  | none => ok 0#usize
  | some last =>
    match usizeMin (readers.val.map (·.1)), usizeMax (readers.val.map (·.1)) with
    | some lowest, some highest =>
      if highest ≤ last then do
        let q ← lowest / 8#usize
        q + 1#usize
      else ok 0#usize
    | _, _ => ok 0#usize

/-- `window`: the reader's 8 bytes from `pos`, little-endian, bit 0 set, shifted up by `shift`. -/
def wild.window (frame : Slice Std.U8) (reader : Std.Usize × Std.U32) : Result Std.U64 :=
  if h : reader.1.val + 8 ≤ frame.length then
    (core.num.U64.from_le_bytes (Array.make 8#usize ((frame.val.drop reader.1.val).take 8)
      (by simp only [Slice.length] at h; simp; omega)) ||| 1#u64) <<< reader.2
  else fail .panic

def wild.Loads.new (frame : Slice Std.U8) (readers : Std.Array Reader 4#usize) :
    Result wild.Loads :=
  let pairs : Std.Array (Std.Usize × Std.U32) 4#usize :=
    Array.make 4#usize (readers.val.map fun r => (r.pos, r.shift)) (by simp)
  ok { len := Slice.len frame, places := pairs, left := 0#usize, before := pairs }

def wild.Loads.readers (self : wild.Loads) : Result (Std.Array Reader 4#usize) :=
  ok (Array.make 4#usize (self.places.val.map fun p => { pos := p.1, shift := p.2 }) (by simp))

/-- The four windows of `Loads::next`. -/
def wild.windows (frame : Slice Std.U8) (readers : Std.Array (Std.Usize × Std.U32) 4#usize) :
    Result (Std.Array Std.U64 4#usize) := do
  let w0 ← wild.window frame readers.val[0]!
  let w1 ← wild.window frame readers.val[1]!
  let w2 ← wild.window frame readers.val[2]!
  let w3 ← wild.window frame readers.val[3]!
  ok (Array.make 4#usize [w0, w1, w2, w3] (by simp))

def wild.Loads.next (self : wild.Loads) (frame : Slice Std.U8) :
    Result (Option (Std.Array Std.U64 4#usize) × wild.Loads) :=
  if Slice.len frame ≠ self.len then fail .panic
  else if self.left = 0#usize then do
    let left ← wild.batch self.places self.len
    if left = 0#usize then ok (none, { self with left := left })
    else
      let marked ← wild.windows frame self.places
      ok (some marked, { self with left := left, before := self.places })
  else do
    let marked ← wild.windows frame self.places
    ok (some marked, self)

/-- One reader's move, as `Reader::advance`: back `read / 8` bytes, shift `read % 8`. -/
def wild.move (reader : Std.Usize × Std.U32) (marked : Std.U64) : Result (Std.Usize × Std.U32) := do
  let read ← core.num.U64.trailing_zeros marked
  let i ← read / 8#u32
  let i1 := UScalar.cast .Usize i
  let shift ← read % 8#u32
  ok (core.num.Usize.wrapping_sub reader.1 i1, shift)

def wild.Loads.advance (self : wild.Loads) (marked : Std.Array Std.U64 4#usize) :
    Result wild.Loads := do
  if self.left = 0#usize then fail .panic
  else
    let left ← self.left - 1#usize
    let r0 ← wild.move self.places.val[0]! marked.val[0]!
    let r1 ← wild.move self.places.val[1]! marked.val[1]!
    let r2 ← wild.move self.places.val[2]! marked.val[2]!
    let r3 ← wild.move self.places.val[3]! marked.val[3]!
    let readers : Std.Array (Std.Usize × Std.U32) 4#usize := Array.make 4#usize [r0, r1, r2, r3] (by simp)
    if left = 0#usize ∧ readers.val = self.before.val then fail .panic
    else ok { self with left := left, places := readers }

end zstd_decoder
