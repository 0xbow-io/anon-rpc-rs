/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- aead-ciphers' `TAG_BYTES` is its extraction's constant, passed on.
- `u32::swap_bytes` and `u64::reverse_bits` are as Rust documents them: the octets in reverse
  order and the bits in reverse order.
- `u128::from_ne_bytes` and `to_ne_bytes` use the target's byte order. Every target the crate
  builds for (aarch64, x86_64, wasm32) is little-endian, so they are `from_le_bytes` and
  `to_le_bytes`.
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
  here, so the two `available` checks read the opaque `cpuHasAes` and `cpuHasPmull`, and a proof
  about a cipher or a hash covers both the instruction and the portable path.
-/
module
public import Aeneas
public import AesGcm.Types
public import AeadCiphers.Funs
public import AeadCiphers.Lanes
public import ArmA64.Intrinsics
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

@[rust_fun "core::core_arch::aarch64::neon::generated::vreinterpretq_p64_u64"]
def aarch64.neon.generated.vreinterpretq_p64_u64 (a : uint64x2_t) : Result poly64x2_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::aarch64::neon::generated::vsriq_n_u32"]
def aarch64.neon.generated.vsriq_n_u32 (N : Std.I32) (a b : uint32x4_t) : Result uint32x4_t :=
  if 1 ≤ N.val ∧ N.val ≤ 32 then ok (ArmA64.vsriq_n_u32 N.val.toNat a b) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaeseq_u8"]
def arm_shared.neon.generated.vaeseq_u8 (data key : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vaeseq_u8 data key)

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
