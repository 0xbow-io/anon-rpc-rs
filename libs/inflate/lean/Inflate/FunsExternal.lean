/-
The items the extraction reaches and Aeneas's library does not define, written by hand from the
Rust documentation. `check.sh` fails when the extraction needs any other. Arithmetic that
overflows fails, as the extraction's own arithmetic does.

- `bool::then_some` is `Some` of the value when the bool is true, and `None` otherwise.
- `From<u16>` for `i32` keeps the value; each `TryFrom` between unsigned types is `Ok` when the
  value fits the target and `Err` otherwise.
- `u32::swap_bytes` reverses the four bytes, `u32::reverse_bits` the 32 bits.
- `usize::next_multiple_of` is the least multiple of a nonzero `rhs` at or above `self`; a zero
  `rhs` panics, and so does a result past `usize::MAX`.
- `Range`'s `RangeBounds` are `Included(start)` and `Excluded(end)`.
- `Option::unwrap_or_default`, `map_or`, `copied`, `==`, and `?` (`branch`, `from_residual`) are
  the textbook ones.
- `panic_bounds_check` panics.
- `<[T]>::split_first` is the first element and the rest, or `None` for an empty slice;
  `first_chunk::<N>` and `first_chunk_mut::<N>` are the first `N` elements, or `None` when the
  slice is shorter, and writing the chunk back replaces those elements; `as_chunks::<N>` is the
  whole runs of `N` elements and the fewer than `N` left after them, and an `N` of 0 panics, as
  Rust refuses it at compile time.
- `<[T]>::copy_within(src, dest)` copies the elements of `src` to `dest` as if through a
  temporary, and panics when `src` ends before it starts or past the slice, or the copy would end
  past the slice.
- `<&[T]>::default` is the empty slice.
- `Vec::truncate(n)` keeps the first `n` elements; `Vec::as_mut_slice` is the elements, and
  writing the slice back replaces them.
- `Vec::reserve_exact(n)` leaves the elements as they are and panics when `len + n` passes
  `isize::MAX`, the most bytes an allocation holds. Aeneas's `Vec` is its list of elements, and
  the crate never reads a capacity.
- The aarch64 Adler-32 and CRC-32 kernels (`src/arch/aarch64.rs`) are extracted. Their
  intrinsics are the instructions Arm's Neon intrinsics reference names, through the models of
  Arm's pseudocode in `lean/arm-a64` (`ArmA64.ChecksumIntrinsics`), checked against the CPU by its
  known answers. `load_bytes` is `vld1q_u8` on the array's 16 bytes, the first at the lowest
  address; the Kani harness `load_reads_its_bytes` checks it on the Rust. Whether the CPU has
  `FEAT_CRC32` is fixed for a run but unknown here, so `crc_available` reads the opaque
  `cpuHasCrc32`, and a proof about `crc32` covers both the kernel and the portable path.
-/
module
public import Aeneas
public import Inflate.Types
public import ArmA64.ChecksumIntrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

namespace inflate_decoder
set_option linter.dupNamespace false

@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (b : Bool) (x : T) : Result (Option T) :=
  ok (if b then some x else none)

@[rust_fun "core::convert::num::{core::convert::From<i32, u16>}::from"]
def I32.Insts.CoreConvertFromU16.from (x : Std.U16) : Result Std.I32 :=
  ok (UScalar.hcast .I32 x)

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, u16, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU16TryFromIntError.try_from (x : Std.U16) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 x

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u16, u32, core::num::error::TryFromIntError>}::try_from"]
def U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.U16 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U16 x

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u8, u32, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 x

@[rust_fun
  "core::convert::num::{core::convert::TryFrom<u32, u64, core::num::error::TryFromIntError>}::try_from"]
def U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.U32 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U32 x

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u64, usize, core::num::error::TryFromIntError>}::try_from"]
def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Std.Usize) :
    Result (core.result.Result Std.U64 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U64 x

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u32, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

/-- The four bytes of a 32-bit value, last first. -/
def swapBytes (n : Nat) : Nat :=
  n % 256 * 2 ^ 24 + n / 256 % 256 * 2 ^ 16 + n / 2 ^ 16 % 256 * 256 + n / 2 ^ 24 % 256

/-- The 32 bits of a value, last first. -/
def reverseBits (n : Nat) : Nat :=
  (List.range 32).foldl (fun acc i => acc + n / 2 ^ i % 2 * 2 ^ (31 - i)) 0

@[rust_fun "core::num::{u32}::swap_bytes"]
def core.num.U32.swap_bytes (x : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat _ (swapBytes x.val)⟩

@[rust_fun "core::num::{u32}::reverse_bits"]
def core.num.U32.reverse_bits (x : Std.U32) : Result Std.U32 :=
  ok ⟨BitVec.ofNat _ (reverseBits x.val)⟩

@[rust_fun "core::num::{usize}::next_multiple_of"]
def core.num.Usize.next_multiple_of (x rhs : Std.Usize) : Result Std.Usize :=
  if rhs.val = 0 then fail .panic
  else
    let r := if x.val % rhs.val = 0 then x.val else x.val + (rhs.val - x.val % rhs.val)
    if r ≤ Usize.max then ok ⟨BitVec.ofNat _ r⟩ else fail .integerOverflow

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::end_bound"]
def core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound {T : Type _}
    (r : core.ops.range.Range T) : Result (core.ops.range.Bound T) :=
  ok (.Excluded r.end)

@[rust_fun
  "core::ops::range::{core::ops::range::RangeBounds<core::ops::range::Range<@T>, @T>}::start_bound"]
def core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound {T : Type _}
    (r : core.ops.range.Range T) : Result (core.ops.range.Bound T) :=
  ok (.Included r.start)

@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type _} (inst : core.default.Default T) :
    Option T → Result T
  | some x => ok x
  | none => inst.default

@[rust_fun "core::option::{core::option::Option<@T>}::map_or"]
def core.option.Option.map_or {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T U) (o : Option T) (d : U) (f : F) : Result U :=
  match o with
  | some x => inst.call_once f x
  | none => ok d

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  ok o

@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (inst : core.cmp.PartialEq T T) : Option T → Option T → Result Bool
  | some a, some b => inst.eq a b
  | none, none => ok true
  | _, _ => ok false

@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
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
def core.panicking.panic_bounds_check (_ _ : Std.Usize) : Result Never :=
  fail .panic

@[rust_fun "core::slice::{[@T]}::split_first"]
def core.slice.Slice.split_first {T : Type _} (s : Slice T) : Result (Option (T × (Slice T))) :=
  match h : s.val with
  | [] => ok none
  | a :: l => ok (some (a,
      Slice.from l (by have := s.property; rw [h] at this; simp at this; omega)))

@[rust_fun "core::slice::{[@T]}::first_chunk"]
def core.slice.Slice.first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.length then ok (some (Array.make N (s.val.take N.val) (by simp; omega)))
  else ok none

/-- A slice with its first elements replaced by a list no longer than it. -/
def replaceFront {T : Type _} (s : Slice T) (l : List T) : Slice T :=
  if h : l.length ≤ s.length then
    Slice.from (l ++ s.val.drop l.length) (by
      have := s.property; simp only [Slice.length] at h
      simp only [List.length_append, List.length_drop]; omega)
  else s

@[rust_fun "core::slice::{[@T]}::first_chunk_mut"]
def core.slice.Slice.first_chunk_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Option (Array T N)) × (Option (Array T N) → Slice T)) := do
  let chunk ← core.slice.Slice.first_chunk N s
  ok (chunk, fun
    | some a => if chunk.isSome then replaceFront s a.val else s
    | none => s)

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

/-- A `RangeBounds` start as the index of the first element. -/
def startIndex : core.ops.range.Bound Std.Usize → Nat
  | .Included i => i.val
  | .Excluded i => i.val + 1
  | .Unbounded => 0

/-- A `RangeBounds` end as the index past the last element, in a slice of `length` elements. -/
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

@[rust_fun "core::slice::{core::default::Default<&'0 [@T]>}::default"]
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (Slice.from [] (by simp))

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::reserve_exact"]
def alloc.vec.Vec.reserve_exact {T : Type _} (_A : Type _) (v : alloc.vec.Vec T)
    (n : Std.Usize) : Result (alloc.vec.Vec T) :=
  if v.length + n.val ≤ Isize.max then ok v else fail .panic

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::truncate"]
def alloc.vec.Vec.truncate {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (n : Std.Usize) :
    Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.from (v.val.take n.val) (by
    have := v.property; simp only [List.length_take]; omega))

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::as_mut_slice"]
def alloc.vec.Vec.as_mut_slice {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) :
    Result ((Slice T) × (Slice T → alloc.vec.Vec T)) :=
  ok (v.slice, fun s => { slice := s })

/-- Whether the CPU running the code has `FEAT_CRC32`: fixed for a run, unknown to the proofs. -/
opaque cpuHasCrc32 : Bool

def arch.aarch64.crc_available : Result Bool := ok cpuHasCrc32

open core.core_arch.arm_shared.neon

def arch.aarch64.load_bytes (bytes : Array Std.U8 16#usize) : Result uint8x16_t :=
  ok (ArmA64.vld1q_u8 fun e => (bytes.val.getD e 0#u8).bv)

set_option linter.style.nameCheck false in
@[rust_fun "core::core_arch::arm_shared::neon::generated::__crc32b"]
def core.core_arch.arm_shared.neon.generated.__crc32b (crc : Std.U32) (data : Std.U8) :
    Result Std.U32 :=
  ok ⟨ArmA64.crc32b crc.bv data.bv⟩

set_option linter.style.nameCheck false in
@[rust_fun "core::core_arch::aarch64::neon::generated::__crc32d"]
def core.core_arch.aarch64.neon.generated.__crc32d (crc : Std.U32) (data : Std.U64) :
    Result Std.U32 :=
  ok ⟨ArmA64.crc32d crc.bv data.bv⟩

def core.core_arch.arm_shared.neon.generated.vaddq_u32 (a b : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.vaddq_u32 a b)

def core.core_arch.aarch64.neon.generated.vaddvq_u32 (a : uint32x4_t) : Result Std.U32 :=
  ok ⟨ArmA64.vaddvq_u32 a⟩

def core.core_arch.arm_shared.neon.generated.vaddw_u8 (a : uint16x8_t) (b : uint8x8_t) :
    Result uint16x8_t :=
  ok (ArmA64.vaddw_u8 a b)

def core.core_arch.arm_shared.neon.generated.vaddw_high_u8 (a : uint16x8_t) (b : uint8x16_t) :
    Result uint16x8_t :=
  ok (ArmA64.vaddw_high_u8 a b)

def core.core_arch.arm_shared.neon.generated.vdupq_n_u16 (value : Std.U16) : Result uint16x8_t :=
  ok (ArmA64.vdupq_n_u16 value.bv)

def core.core_arch.arm_shared.neon.generated.vdupq_n_u32 (value : Std.U32) : Result uint32x4_t :=
  ok (ArmA64.vdupq_n_u32 value.bv)

def core.core_arch.arm_shared.neon.generated.vget_low_u8 (a : uint8x16_t) : Result uint8x8_t :=
  ok (ArmA64.vget_low a)

def core.core_arch.arm_shared.neon.generated.vget_low_u16 (a : uint16x8_t) : Result uint16x4_t :=
  ok (ArmA64.vget_low a)

def core.core_arch.arm_shared.neon.generated.vmlal_u16 (a : uint32x4_t) (b c : uint16x4_t) :
    Result uint32x4_t :=
  ok (ArmA64.vmlal_u16 a b c)

def core.core_arch.aarch64.neon.generated.vmlal_high_u16 (a : uint32x4_t) (b c : uint16x8_t) :
    Result uint32x4_t :=
  ok (ArmA64.vmlal_high_u16 a b c)

def core.core_arch.arm_shared.neon.generated.vmovl_u8 (a : uint8x8_t) : Result uint16x8_t :=
  ok (ArmA64.vmovl_u8 a)

def core.core_arch.aarch64.neon.generated.vmovl_high_u8 (a : uint8x16_t) : Result uint16x8_t :=
  ok (ArmA64.vmovl_high_u8 a)

def core.core_arch.arm_shared.neon.generated.vpaddlq_u8 (a : uint8x16_t) : Result uint16x8_t :=
  ok (ArmA64.vpaddlq_u8 a)

def core.core_arch.arm_shared.neon.generated.vpadalq_u8 (a : uint16x8_t) (b : uint8x16_t) :
    Result uint16x8_t :=
  ok (ArmA64.vpadalq_u8 a b)

def core.core_arch.arm_shared.neon.generated.vpadalq_u16 (a : uint32x4_t) (b : uint16x8_t) :
    Result uint32x4_t :=
  ok (ArmA64.vpadalq_u16 a b)

/-- `vshlq_n_u32::<N>`: Rust accepts `0 ≤ N ≤ 31` at compile time; any other `N` fails. -/
def core.core_arch.arm_shared.neon.generated.vshlq_n_u32 (N : Std.I32) (a : uint32x4_t) :
    Result uint32x4_t :=
  if 0 ≤ N.val ∧ N.val ≤ 31 then ok (ArmA64.vshlq_n_u32 N.val.toNat a) else fail .panic

end inflate_decoder
