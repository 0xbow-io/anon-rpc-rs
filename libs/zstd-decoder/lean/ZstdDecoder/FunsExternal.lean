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

end zstd_decoder
