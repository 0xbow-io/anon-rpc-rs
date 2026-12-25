/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- aead-ciphers' `TAG_BYTES` is its extraction's constant, passed on.
- `u32::swap_bytes` and `u64::reverse_bits` are as Rust documents them: the octets in reverse
  order and the bits in reverse order.
- `u128::from_ne_bytes` and `to_ne_bytes` use the target's byte order. Every target the crate
  builds for (aarch64, x86_64, wasm32) is little-endian, so they are `from_le_bytes` and
  `to_le_bytes`.
- Counter mode's standard-library calls are as Rust documents them: the integer `try_from`s fail
  with `Err` outside the target type, `saturating_mul` stops at `usize::MAX`, `contains` checks
  both bounds of a `RangeInclusive`, the `unwrap_or_default`s and `copied` pass the value on,
  `as_chunks` and `as_chunks_mut` split off the whole chunks in order, `as_flattened` joins them,
  and `into_iter` on `&mut [T]` starts an `IterMut` at the front. `u64::from_ne_bytes` and
  `to_ne_bytes` are little-endian, as for `u128`.
- `core::hint::black_box` returns its argument. It only hides the value from the optimizer:
  `Gcm::tag` reads the tag mask through it after the hash, so the compiler reloads the mask from
  the wiped array and keeps no copy in a register that the hash's calls save on the stack.
- ct-wipe's wipes write each element's default value with volatile stores and a fence, which keep
  the stores in the compiled code: `Plain` values become their default, and arrays wipe every
  element.
- The aarch64 backends (`src/aes/armv8.rs`, `src/ghash/pmull.rs`) are extracted. Their
  intrinsics are the instructions Arm's Neon intrinsics reference names, through the models of
  Arm's pseudocode in `lean/arm-a64` (`ArmA64`); a lane index, shift or `EXT` immediate outside
  the range Rust accepts at compile time fails. Each load and store helper reads or writes through
  a pointer after asserting that its 16 octets lie inside the borrowed array or slice, so each is
  `LD1` or `ST1` of those octets in order (aead-ciphers' `AeadCiphers.Lanes`), and fails where the
  Rust asserts. Whether the CPU has `FEAT_AES` or `FEAT_PMULL` is fixed for a run but unknown
  here, so the `available` checks read the opaque `cpuHasAes` and `cpuHasPmull` (POLYVAL's PMULL
  check asks for `FEAT_PMULL` as GHASH's does), and a proof about a cipher or a hash covers both
  the instruction and the portable path. POLYVAL's `load` and `store` are `LD1` and `ST1` of a
  whole 16-octet array.
- `core::array::from_ref` is the one-element array of its argument, and `last_chunk` the last
  `N` elements as an array, or `None` in a shorter slice.
-/
module
public import Aeneas
public import AesGcm.Types
public import AeadCiphers.Funs
public import AeadCiphers.Lanes
public import ArmA64.Intrinsics
public import ArmA64.AesInverse
@[expose] public section
set_option linter.dupNamespace false
open Aeneas Aeneas.Std Result

-- In this crate's namespace, because the extractions of sha2-hmac, keccak-kmac and
-- chacha20-poly1305 define some of the same names and tls-client-floor's package imports them all.
namespace aes_gcm

open aead_ciphers (ld1Octets st1Into st1Into_length)

/-- aead-ciphers' `TAG_BYTES`, which this extraction reads as a computation. -/
@[rust_const "aead_ciphers::TAG_BYTES"]
def aead_ciphers.TAG_BYTES : Result Std.Usize := ok _root_.aead_ciphers.TAG_BYTES

@[rust_fun "core::num::{u32}::swap_bytes"]
def core.num.U32.swap_bytes (x : Std.U32) : Result Std.U32 :=
  ok ⟨ArmA64.Reverse x.bv 8⟩

@[rust_fun "core::num::{u64}::reverse_bits"]
def core.num.U64.reverse_bits (x : Std.U64) : Result Std.U64 := ok ⟨x.bv.reverse⟩

@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} (x : T) : Result T := ok x

@[rust_fun "core::num::{u128}::from_ne_bytes"]
def core.num.U128.from_ne_bytes (a : Array Std.U8 16#usize) : Result Std.U128 :=
  ok (core.num.U128.from_le_bytes a)

@[rust_fun "core::num::{u128}::to_ne_bytes"]
def core.num.U128.to_ne_bytes (x : Std.U128) : Result (Array Std.U8 16#usize) :=
  ok (core.num.U128.to_le_bytes x)

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-! ## The standard library's functions that counter mode calls -/

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<u8, usize, core::num::error::TryFromIntError>}::try_from"]
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Std.Usize) :
    Result (core.result.Result Std.U8 core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .U8 i

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u128, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU128TryFromIntError.try_from (i : Std.U128) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize i

@[rust_fun "core::num::{u64}::from_ne_bytes"]
def core.num.U64.from_ne_bytes (a : Array Std.U8 8#usize) : Result Std.U64 :=
  ok (core.num.U64.from_le_bytes a)

@[rust_fun "core::num::{u64}::to_ne_bytes"]
def core.num.U64.to_ne_bytes (x : Std.U64) : Result (Array Std.U8 8#usize) :=
  ok (core.num.U64.to_le_bytes x)

/-- The product, or `usize::MAX` where it overflows. -/
@[rust_fun "core::num::{usize}::saturating_mul"]
def core.num.Usize.saturating_mul (a b : Std.Usize) : Result Std.Usize :=
  ok ⟨BitVec.ofNat _ (min (a.val * b.val) Std.Usize.max)⟩

/-- `RangeBounds::contains`: `start <= item`, and `item <= end`, or `item < end` once the range
is exhausted. -/
@[rust_fun "core::ops::range::{core::ops::range::RangeInclusive<@Idx>}::contains"]
def core.ops.range.RangeInclusive.contains {Idx : Type _} {U : Type _}
    (_ : core.cmp.PartialOrd Idx Idx) (startInst : core.cmp.PartialOrd Idx U)
    (endInst : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (item : U) :
    Result Bool := do
  let low ← startInst.le r.start item
  let high ← if r.exhausted then endInst.lt item r.«end» else endInst.le item r.«end»
  ok (low && high)

@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_default"]
def core.option.Option.unwrap_or_default {T : Type _} (inst : core.default.Default T) :
    Option T → Result T
  | some x => ok x
  | none => inst.default

@[rust_fun "core::option::{core::option::Option<&'0 @T>}::copied"]
def core.option.OptionShared0T.copied {T : Type _} (_ : core.marker.Copy T) (o : Option T) :
    Result (Option T) :=
  ok o

@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_default"]
def core.result.Result.unwrap_or_default {T : Type _} {E : Type _}
    (inst : core.default.Default T) : core.result.Result T E → Result T
  | .Ok x => ok x
  | .Err _ => inst.default

/-- The empty slice. -/
@[rust_fun "core::slice::{core::default::Default<&'0 [@T]>}::default"]
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type _) : Result (Slice T) :=
  ok (Slice.new T)

/-- Chunk `i` of `N` elements of `l`. -/
def chunkAt {T : Type _} (N : Std.Usize) (l : List T) (i : Fin (l.length / N.val)) :
    Array T N :=
  Array.from ((l.drop (i.val * N.val)).take N.val) (by
    have := i.isLt
    have : (i.val + 1) * N.val ≤ l.length / N.val * N.val :=
      Nat.mul_le_mul_right _ (by omega)
    have := Nat.div_mul_le_self l.length N.val
    simp only [List.length_take, List.length_drop]
    rw [Nat.add_mul] at *
    omega)

/-- The whole chunks of `N` elements at the front of `s`, in order. -/
def chunksOf {T : Type _} (N : Std.Usize) (s : Slice T) : Slice (Array T N) :=
  Slice.from (List.ofFn (chunkAt N s.val)) (by
    have := s.length_ineq
    have := Nat.div_le_self s.val.length N.val
    simp only [List.length_ofFn]
    omega)

/-- The elements after the whole chunks of `N`. -/
def chunksRest {T : Type _} (N : Std.Usize) (s : Slice T) : Slice T :=
  Slice.from (s.val.drop (s.val.length / N.val * N.val)) (by
    have := s.length_ineq
    simp only [List.length_drop]
    omega)

/-- `as_chunks` splits `s` into its whole chunks of `N` elements and the rest; `N = 0` fails to
compile in Rust and fails here. -/
@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result ((Slice (Array T N)) × (Slice T)) :=
  if N.val = 0 then fail .panic else ok (chunksOf N s, chunksRest N s)

/-- The elements of the chunks in order, then the rest; the length of a slice bounds it, and a
longer pair gives the borrowed slice back unchanged. -/
def unchunk {T : Type _} {N : Std.Usize} (s : Slice T) (p : Slice (Array T N) × Slice T) :
    Slice T :=
  let l := p.1.val.flatMap (fun a => a.val) ++ p.2.val
  if h : l.length ≤ Std.Usize.max then Slice.from l h else s

@[rust_fun "core::slice::{[@T]}::as_chunks_mut"]
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) × (((Slice (Array T N)) × (Slice T)) → Slice T)) :=
  if N.val = 0 then fail .panic else ok ((chunksOf N s, chunksRest N s), unchunk s)

/-- The arrays' elements in order; Rust panics where the length overflows a `usize`. -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) :
    Result (Slice T) :=
  let l := s.val.flatMap (fun a => a.val)
  if h : l.length ≤ Std.Usize.max then ok (Slice.from l h) else fail .panic

/-- `(&mut [T]).into_iter()`, for the x86_64 and wasm32 extractions: an `IterMut` from the
start. -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::collect::IntoIterator<&'a mut [@T], &'a mut @T, core::slice::iter::IterMut<'a, @T>>}::into_iter"]
def MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter {T : Type _}
    (s : Slice T) :
    Result ((core.slice.iter.IterMut T) × (core.slice.iter.IterMut T → Slice T)) :=
  ok ({ slice := s }, fun it => it.slice)

@[rust_fun "core::array::from_ref"]
def core.array.from_ref {T : Type _} (x : T) : Result (Array T 1#usize) :=
  ok (Array.from [x] rfl)

/-- The last `N` elements of `s`, where it has that many. -/
@[rust_fun "core::slice::{[@T]}::last_chunk"]
def core.slice.Slice.last_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : N.val ≤ s.length then
    ok (some (Array.from (s.val.drop (s.length - N.val)) (by
      simp only [List.length_drop, Slice.length] at *
      omega)))
  else ok none

/-! ## The aarch64 loads, stores and feature checks -/

/-- Whether the CPU running the code has `FEAT_AES`: fixed for a run, unknown to the proofs. -/
opaque cpuHasAes : Bool

/-- Whether the CPU running the code has `FEAT_PMULL`: fixed for a run, unknown to the proofs. -/
opaque cpuHasPmull : Bool

def aes.armv8.available : Result Bool := ok cpuHasAes

def ghash.pmull.available : Result Bool := ok cpuHasPmull

def aes.armv8.load (block : Array Std.U8 16#usize) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (ld1Octets block.val 0)

def aes.armv8.store (block : Array Std.U8 16#usize)
    (value : core.core_arch.arm_shared.neon.uint8x16_t) : Result (Array Std.U8 16#usize) :=
  have h : block.val.length = 16 := by simp
  ok (Array.from (st1Into block.val 0 value) (by rw [st1Into_length _ _ _ (by omega), h]; rfl))

def aes.armv8.load_words (octets : Slice Std.U8) (at_ : Std.Usize) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  if at_.val + 16 ≤ octets.length then ok (ld1Octets octets.val at_.val) else fail .panic

def aes.armv8.load_at (buffer : Slice Std.U8) (at_ : Std.Usize) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  if at_.val + 16 ≤ buffer.length then ok (ld1Octets buffer.val at_.val) else fail .panic

def aes.armv8.store_at (buffer : Slice Std.U8) (at_ : Std.Usize)
    (value : core.core_arch.arm_shared.neon.uint8x16_t) : Result (Slice Std.U8) :=
  if h : at_.val + 16 ≤ buffer.length then
    ok (Slice.from (st1Into buffer.val at_.val value) (by rw [st1Into_length _ _ _ h]; exact buffer.property))
  else fail .panic

def polyval.pmull.available : Result Bool := ok cpuHasPmull

/-- `vreinterpretq_u64_u8(vld1q_u8(block))`. -/
def polyval.pmull.load (block : Array Std.U8 16#usize) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (ld1Octets block.val 0)

/-- `vst1q_u8` of `vreinterpretq_u8_u64(x)` into a fresh 16-octet array. -/
def polyval.pmull.store (x : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result (Array Std.U8 16#usize) :=
  ok (Array.from (st1Into (List.replicate 16 0#u8) 0 x)
    (by rw [st1Into_length _ _ _ (by simp)]; simp))

/-- `vreinterpretq_u64_u8(vrev64q_u8(vld1q_u8(data + at)))`. -/
def ghash.pmull.load_block (data : Slice Std.U8) (at_ : Std.Usize) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  if at_.val + 16 ≤ data.length then ok (ArmA64.vrev64q_u8 (ld1Octets data.val at_.val))
  else fail .panic

/-! ## The intrinsics -/

namespace core.core_arch

open arm_shared.neon

@[rust_fun "core::core_arch::aarch64::neon::generated::vmull_p64"]
def aarch64.neon.generated.vmull_p64 (a b : Std.U64) : Result Std.U128 :=
  ok ⟨ArmA64.vmull_p64 a.bv b.bv⟩

@[rust_fun "core::core_arch::aarch64::neon::generated::vmull_high_p64"]
def aarch64.neon.generated.vmull_high_p64 (a b : poly64x2_t) : Result Std.U128 :=
  ok ⟨ArmA64.vmull_high_p64 a b⟩

@[rust_fun "core::core_arch::aarch64::neon::generated::vcopyq_laneq_u64"]
def aarch64.neon.generated.vcopyq_laneq_u64 (LANE1 LANE2 : Std.I32) (a b : uint64x2_t) :
    Result uint64x2_t :=
  if 0 ≤ LANE1.val ∧ LANE1.val ≤ 1 ∧ 0 ≤ LANE2.val ∧ LANE2.val ≤ 1 then
    ok (ArmA64.vcopyq_laneq_u64 LANE1.val.toNat LANE2.val.toNat a b)
  else fail .panic

@[rust_fun "core::core_arch::aarch64::neon::generated::vqtbl1q_u8"]
def aarch64.neon.generated.vqtbl1q_u8 (t idx : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vqtbl1q_u8 t idx)

@[rust_fun "core::core_arch::aarch64::neon::generated::vreinterpretq_p64_u64"]
def aarch64.neon.generated.vreinterpretq_p64_u64 (a : uint64x2_t) : Result poly64x2_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::aarch64::neon::generated::vsriq_n_u32"]
def aarch64.neon.generated.vsriq_n_u32 (N : Std.I32) (a b : uint32x4_t) : Result uint32x4_t :=
  if 1 ≤ N.val ∧ N.val ≤ 32 then ok (ArmA64.vsriq_n_u32 N.val.toNat a b) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaeseq_u8"]
def arm_shared.neon.generated.vaeseq_u8 (data key : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vaeseq_u8 data key)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaddq_u8"]
def arm_shared.neon.generated.vaddq_u8 (a b : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vaddq_u8 a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaesdq_u8"]
def arm_shared.neon.generated.vaesdq_u8 (data key : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vaesdq_u8 data key)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaesimcq_u8"]
def arm_shared.neon.generated.vaesimcq_u8 (data : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vaesimcq_u8 data)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaesmcq_u8"]
def arm_shared.neon.generated.vaesmcq_u8 (data : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vaesmcq_u8 data)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_laneq_u32"]
def arm_shared.neon.generated.vdupq_laneq_u32 (N : Std.I32) (a : uint32x4_t) :
    Result uint32x4_t :=
  if 0 ≤ N.val ∧ N.val ≤ 3 then ok (ArmA64.vdupq_laneq_u32 N.val.toNat a) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_u32"]
def arm_shared.neon.generated.vdupq_n_u32 (value : Std.U32) : Result uint32x4_t :=
  ok (ArmA64.vdupq_n_u32 value.bv)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_u64"]
def arm_shared.neon.generated.vdupq_n_u64 (value : Std.U64) : Result uint64x2_t :=
  ok (ArmA64.vdupq_n_u64 value.bv)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_u8"]
def arm_shared.neon.generated.vdupq_n_u8 (value : Std.U8) : Result uint8x16_t :=
  ok (ArmA64.vdupq_n_u8 value.bv)

@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u8"]
def arm_shared.neon.generated.veorq_u8 (a b : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.veorq a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u32"]
def arm_shared.neon.generated.veorq_u32 (a b : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.veorq a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u64"]
def arm_shared.neon.generated.veorq_u64 (a b : uint64x2_t) : Result uint64x2_t :=
  ok (ArmA64.veorq_u64 a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vextq_u32"]
def arm_shared.neon.generated.vextq_u32 (N : Std.I32) (a b : uint32x4_t) : Result uint32x4_t :=
  if 0 ≤ N.val ∧ N.val ≤ 3 then ok (ArmA64.vextq_u32 N.val.toNat a b) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vextq_u64"]
def arm_shared.neon.generated.vextq_u64 (N : Std.I32) (a b : uint64x2_t) : Result uint64x2_t :=
  if 0 ≤ N.val ∧ N.val ≤ 1 then ok (ArmA64.vextq_u64 N.val.toNat a b) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vgetq_lane_u64"]
def arm_shared.neon.generated.vgetq_lane_u64 (IMM5 : Std.I32) (v : uint64x2_t) :
    Result Std.U64 :=
  if 0 ≤ IMM5.val ∧ IMM5.val ≤ 1 then ok ⟨ArmA64.vgetq_lane_u64 IMM5.val.toNat v⟩
  else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u32_u8"]
def arm_shared.neon.generated.vreinterpretq_u32_u8 (a : uint8x16_t) : Result uint32x4_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u8_u32"]
def arm_shared.neon.generated.vreinterpretq_u8_u32 (a : uint32x4_t) : Result uint8x16_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u64_u8"]
def arm_shared.neon.generated.vreinterpretq_u64_u8 (a : uint8x16_t) : Result uint64x2_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u8_u64"]
def arm_shared.neon.generated.vreinterpretq_u8_u64 (a : uint64x2_t) : Result uint8x16_t :=
  ok (ArmA64.vreinterpretq a)

/-- A `p128` is the 128-bit register's bits. -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u64_p128"]
def arm_shared.neon.generated.vreinterpretq_u64_p128 (a : Std.U128) : Result uint64x2_t :=
  ok (ArmA64.vreinterpretq a.bv)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vsetq_lane_u32"]
def arm_shared.neon.generated.vsetq_lane_u32 (LANE : Std.I32) (a : Std.U32) (v : uint32x4_t) :
    Result uint32x4_t :=
  if 0 ≤ LANE.val ∧ LANE.val ≤ 3 then ok (ArmA64.vsetq_lane_u32 LANE.val.toNat a.bv v) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vsetq_lane_u64"]
def arm_shared.neon.generated.vsetq_lane_u64 (LANE : Std.I32) (a : Std.U64) (v : uint64x2_t) :
    Result uint64x2_t :=
  if 0 ≤ LANE.val ∧ LANE.val ≤ 1 then ok (ArmA64.vsetq_lane_u64 LANE.val.toNat a.bv v)
  else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vshlq_n_u32"]
def arm_shared.neon.generated.vshlq_n_u32 (N : Std.I32) (a : uint32x4_t) : Result uint32x4_t :=
  if 0 ≤ N.val ∧ N.val ≤ 31 then ok (ArmA64.vshlq_n_u32 N.val.toNat a) else fail .panic

@[rust_fun
  "core::core_arch::arm_shared::neon::{core::clone::Clone<core::core_arch::arm_shared::neon::uint8x16_t>}::clone"]
def arm_shared.neon.uint8x16_t.Insts.CoreCloneClone.clone (a : uint8x16_t) : Result uint8x16_t :=
  ok a

@[rust_fun
  "core::core_arch::arm_shared::neon::{core::clone::Clone<core::core_arch::arm_shared::neon::uint64x2_t>}::clone"]
def arm_shared.neon.uint64x2_t.Insts.CoreCloneClone.clone (a : uint64x2_t) : Result uint64x2_t :=
  ok a

end core.core_arch

end aes_gcm
