/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- `core::hint::black_box` returns its argument. It only hides the value from the optimizer: the
  round constants on ARM pass through it.
- The HMAC tag compare (`hmac::bytes_equal`) calls ct-choice's `CtEq`, which reads every byte and
  passes the OR of the differences through its optimization barrier. It is whether the two
  slices hold the same bytes, and the model fails where the Rust asserts equal lengths.
- The wipes (`src/wipe.rs`) write zeros through `ct-wipe`, whose volatile stores, compiler fence
  and assembly barrier keep the stores in the compiled code. Each is the zeros it writes:
  `wipe_bytes` fills the slice with zeros and keeps its length, `wipe_words32` and
  `wipe_words64` return eight zero words, and `wipe_block32` returns sixteen. `wipe_frames`,
  `wipe_portable_frames` and `wipe_mac_frames` zero the stack below their caller's frame, which
  holds no value of the model's, so they return unit.
- `<[[T; N]]>::as_flattened` is the slice's arrays one after another. Rust documents a panic
  when the length overflows `usize`, which only arrays of zero-sized types can reach.
- `<[T]>::as_chunks::<N>` splits the slice into its whole `N`-element arrays, in order, and the
  shorter rest. Rust rejects `N = 0` at compile time; the model fails there.
- The aarch64 backend (`src/hw/aarch64.rs`) is extracted. Its intrinsics are the instructions
  Arm's Neon intrinsics reference names, through the models of Arm's pseudocode in
  `lean/arm-a64` (`ArmA64.Intrinsics`); a lane index or `EXT` immediate outside the range Rust
  accepts at compile time fails. Its three loads (`load_u8x16`, `load_u32x4`, `u64x2`) are
  `vld1q` of an array the borrow checker proves readable, so each is LD1 of the array's
  elements in order. Whether the CPU has `FEAT_SHA256` or `FEAT_SHA512` is fixed for a run but
  unknown here, so `sha256_available` and `sha512_available` read the opaque `cpuHasSha256` and
  `cpuHasSha512`, and a proof about `compress` covers both the instruction and the portable path.
-/
module
public import Aeneas
public import Sha2Hmac.Types
public import ArmA64.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result
open sha2_hmac

@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} (x : T) : Result T := ok x

@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize} (s : Slice (Array T N)) :
    Result (Slice T) :=
  let flat := s.val.flatMap (fun a => a.val)
  if h : flat.length ≤ Usize.max then ok (Slice.from flat h) else fail .panic

/-- Chunk `i` of `l` in `N`-element pieces, while `N (i + 1) ≤ |l|`. -/
def chunkOf {T : Type _} (N : Std.Usize) (l : List T) (i : Fin (l.length / N.val)) : Array T N :=
  Array.from ((l.drop (N.val * i.val)).take N.val) (by
    have h1 : N.val * (i.val + 1) ≤ N.val * (l.length / N.val) := Nat.mul_le_mul_left _ i.isLt
    have h2 : N.val * (l.length / N.val) ≤ l.length := Nat.mul_div_le l.length N.val
    rw [Nat.mul_succ] at h1
    simp only [List.length_take, List.length_drop]
    omega)

@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Slice (Array T N) × Slice T) :=
  if N.val = 0 then fail .panic else
    ok (Slice.from ((List.finRange (s.val.length / N.val)).map (chunkOf N s.val)) (by
        have := s.property
        have := Nat.div_le_self s.val.length N.val
        simp only [List.length_map, List.length_finRange]
        omega),
      Slice.from (s.val.drop (N.val * (s.val.length / N.val))) (by
        have := s.property
        simp only [List.length_drop]
        omega))

/-- Whether the CPU running the code has `FEAT_SHA256`: fixed for a run, unknown to the proofs. -/
opaque cpuHasSha256 : Bool

/-- Whether the CPU running the code has `FEAT_SHA512`: fixed for a run, unknown to the proofs. -/
opaque cpuHasSha512 : Bool

def hw.aarch64.sha256_available : Result Bool := ok cpuHasSha256

def hw.aarch64.sha512_available : Result Bool := ok cpuHasSha512

def hw.aarch64.load_u8x16 (bytes : Array Std.U8 16#usize) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (ArmA64.vld1q_u8 fun e => (bytes.val.getD e 0#u8).bv)

def hw.aarch64.load_u32x4 (words : Array Std.U32 4#usize) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ArmA64.vld1q_u32 fun e => (words.val.getD e 0#u32).bv)

def hw.aarch64.u64x2 (words : Array Std.U64 2#usize) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (ArmA64.vld1q_u64 fun e => (words.val.getD e 0#u64).bv)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vaddq_u32"]
def core.core_arch.arm_shared.neon.generated.vaddq_u32 (a b : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.vaddq_u32 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u32"]
def core.core_arch.arm_shared.neon.generated.veorq_u32 (a b : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.veorq a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vaddq_u64"]
def core.core_arch.arm_shared.neon.generated.vaddq_u64 (a b : uint64x2_t) : Result uint64x2_t :=
  ok (ArmA64.vaddq_u64 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vextq_u64"]
def core.core_arch.arm_shared.neon.generated.vextq_u64 (N : Std.I32) (a b : uint64x2_t) :
    Result uint64x2_t :=
  if 0 ≤ N.val ∧ N.val ≤ 1 then ok (ArmA64.vextq_u64 N.val.toNat a b) else fail .panic

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vgetq_lane_u32"]
def core.core_arch.arm_shared.neon.generated.vgetq_lane_u32 (IMM5 : Std.I32) (v : uint32x4_t) :
    Result Std.U32 :=
  if 0 ≤ IMM5.val ∧ IMM5.val ≤ 3 then ok ⟨ArmA64.vgetq_lane_u32 IMM5.val.toNat v⟩
  else fail .panic

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u32_u8"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8 (a : uint8x16_t) :
    Result uint32x4_t :=
  ok a

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u64_u8"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8 (a : uint8x16_t) :
    Result uint64x2_t :=
  ok a

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vrev32q_u8"]
def core.core_arch.arm_shared.neon.generated.vrev32q_u8 (a : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vrev32q_u8 a)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vrev64q_u8"]
def core.core_arch.arm_shared.neon.generated.vrev64q_u8 (a : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vrev64q_u8 a)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256hq_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256hq_u32 (a b c : uint32x4_t) :
    Result uint32x4_t :=
  ok (ArmA64.vsha256hq_u32 a b c)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256h2q_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256h2q_u32 (a b c : uint32x4_t) :
    Result uint32x4_t :=
  ok (ArmA64.vsha256h2q_u32 a b c)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256su0q_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256su0q_u32 (a b : uint32x4_t) :
    Result uint32x4_t :=
  ok (ArmA64.vsha256su0q_u32 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256su1q_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256su1q_u32 (a b c : uint32x4_t) :
    Result uint32x4_t :=
  ok (ArmA64.vsha256su1q_u32 a b c)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vsha512hq_u64"]
def core.core_arch.aarch64.neon.generated.vsha512hq_u64 (a b c : uint64x2_t) :
    Result uint64x2_t :=
  ok (ArmA64.vsha512hq_u64 a b c)
open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::arm_shared::neon::generated::vsetq_lane_u32"]
def core.core_arch.arm_shared.neon.generated.vsetq_lane_u32 (LANE : Std.I32) (a : Std.U32)
    (v : uint32x4_t) : Result uint32x4_t :=
  if 0 ≤ LANE.val ∧ LANE.val ≤ 3 then ok (ArmA64.vsetq_lane_u32 LANE.val.toNat a.bv v)
  else fail .panic

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vsha512h2q_u64"]
def core.core_arch.aarch64.neon.generated.vsha512h2q_u64 (a b c : uint64x2_t) :
    Result uint64x2_t :=
  ok (ArmA64.vsha512h2q_u64 a b c)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vsha512su0q_u64"]
def core.core_arch.aarch64.neon.generated.vsha512su0q_u64 (a b : uint64x2_t) :
    Result uint64x2_t :=
  ok (ArmA64.vsha512su0q_u64 a b)

open core.core_arch.arm_shared.neon in
@[rust_fun "core::core_arch::aarch64::neon::generated::vsha512su1q_u64"]
def core.core_arch.aarch64.neon.generated.vsha512su1q_u64 (a b c : uint64x2_t) :
    Result uint64x2_t :=
  ok (ArmA64.vsha512su1q_u64 a b c)

def hmac.bytes_equal (a b : Slice Std.U8) : Result Bool :=
  if a.length = b.length then ok (decide (a.val = b.val)) else fail .panic

def wipe.wipe_bytes (bytes : Slice Std.U8) : Result (Slice Std.U8) :=
  core.slice.Slice.fill core.clone.CloneU8 bytes 0#u8

/-- `wipe_frames` writes only stack the model has no value in. -/
def sha2_hmac.wipe.wipe_frames : Result Unit := ok ()

/-- `wipe_portable_frames` writes only stack the model has no value in. -/
def sha2_hmac.wipe.wipe_portable_frames : Result Unit := ok ()

/-- `wipe_mac_frames` writes only stack the model has no value in. -/
def wipe.wipe_mac_frames : Result Unit := ok ()

def wipe.wipe_words32 (_words : Array Std.U32 8#usize) : Result (Array Std.U32 8#usize) :=
  ok (Array.repeat 8#usize 0#u32)

def wipe.wipe_block32 (_words : Array Std.U32 16#usize) : Result (Array Std.U32 16#usize) :=
  ok (Array.repeat 16#usize 0#u32)

def wipe.wipe_words64 (_words : Array Std.U64 8#usize) : Result (Array Std.U64 8#usize) :=
  ok (Array.repeat 8#usize 0#u64)
