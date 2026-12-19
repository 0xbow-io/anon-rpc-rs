/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- aead-ciphers' `TAG_BYTES` is its extraction's constant, passed on.
- ct-wipe's wipes write each element's default value with volatile stores and a fence, which keep
  the stores in the compiled code: `Plain` values become their default, and arrays wipe every
  element. A `Secret<T>` holds its value, and `deref` reads it.
- The aarch64 keystream (`src/chacha20/neon.rs`) is extracted. Its intrinsics are the
  instructions Arm's Neon intrinsics reference names, through the models of Arm's pseudocode in
  `lean/arm-a64` (`ArmA64`); a lane index, shift or `EXT` immediate outside the range Rust
  accepts at compile time fails. Each load and store helper reads or writes through a pointer
  after asserting that its 16 octets lie inside the borrowed array or slice, so each is `LD1` or
  `ST1` of those octets in order (aead-ciphers' `AeadCiphers.Lanes`), and fails where the Rust
  asserts.
-/
module
public import Aeneas
public import Chacha20Poly1305.Types
public import AeadCiphers.Funs
public import AeadCiphers.Lanes
public import ArmA64.Intrinsics
@[expose] public section
set_option linter.dupNamespace false
open Aeneas Aeneas.Std Result

-- In this crate's namespace, because the extractions of sha2-hmac, keccak-kmac and aes-gcm define
-- some of the same names and tls-client-floor's package imports them all.
namespace chacha20_poly1305

open aead_ciphers (ld1Octets st1Into st1Into_length)

/-- aead-ciphers' `TAG_BYTES`, which this extraction reads as a computation. -/
@[rust_const "aead_ciphers::TAG_BYTES"]
def aead_ciphers.TAG_BYTES : Result Std.Usize := ok _root_.aead_ciphers.TAG_BYTES

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

@[rust_fun "ct_wipe::secret::{ct_wipe::secret::Secret<@T>}::new"]
def ct_wipe.secret.Secret.new {T : Type _} (_ : ct_wipe.wipe.Wipe T) (x : T) :
    Result (ct_wipe.secret.Secret T) :=
  ok x

@[rust_fun
  "ct_wipe::secret::{core::ops::deref::Deref<ct_wipe::secret::Secret<@T>, @T>}::deref"]
def ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref {T : Type _} (_ : ct_wipe.wipe.Wipe T)
    (x : ct_wipe.secret.Secret T) : Result T :=
  ok x

/-! ## The aarch64 loads and stores -/

def chacha20.neon.load_words (words : Array Std.U32 4#usize) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ArmA64.vld1q_u32 fun e => (words.val.getD e 0#u32).bv)

def chacha20.neon.load_octets (octets : Slice Std.U8) (at_ : Std.Usize) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  if at_.val + 16 ≤ octets.length then ok (ld1Octets octets.val at_.val) else fail .panic

def chacha20.neon.store_octets (octets : Slice Std.U8) (at_ : Std.Usize)
    (row : core.core_arch.arm_shared.neon.uint8x16_t) : Result (Slice Std.U8) :=
  if h : at_.val + 16 ≤ octets.length then
    ok (Slice.from (st1Into octets.val at_.val row) (by rw [st1Into_length _ _ _ h]; exact octets.property))
  else fail .panic

/-! ## The intrinsics -/

namespace core.core_arch

open arm_shared.neon

@[rust_fun "core::core_arch::aarch64::neon::generated::vqtbl1q_u8"]
def aarch64.neon.generated.vqtbl1q_u8 (t idx : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.vqtbl1q_u8 t idx)

@[rust_fun "core::core_arch::aarch64::neon::generated::vsriq_n_u32"]
def aarch64.neon.generated.vsriq_n_u32 (N : Std.I32) (a b : uint32x4_t) : Result uint32x4_t :=
  if 1 ≤ N.val ∧ N.val ≤ 32 then ok (ArmA64.vsriq_n_u32 N.val.toNat a b) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaddq_u32"]
def arm_shared.neon.generated.vaddq_u32 (a b : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.vaddq_u32 a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u8"]
def arm_shared.neon.generated.veorq_u8 (a b : uint8x16_t) : Result uint8x16_t :=
  ok (ArmA64.veorq a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u32"]
def arm_shared.neon.generated.veorq_u32 (a b : uint32x4_t) : Result uint32x4_t :=
  ok (ArmA64.veorq a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vextq_u32"]
def arm_shared.neon.generated.vextq_u32 (N : Std.I32) (a b : uint32x4_t) : Result uint32x4_t :=
  if 0 ≤ N.val ∧ N.val ≤ 3 then ok (ArmA64.vextq_u32 N.val.toNat a b) else fail .panic

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u32_u8"]
def arm_shared.neon.generated.vreinterpretq_u32_u8 (a : uint8x16_t) : Result uint32x4_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u32_u16"]
def arm_shared.neon.generated.vreinterpretq_u32_u16 (a : uint16x8_t) : Result uint32x4_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u8_u32"]
def arm_shared.neon.generated.vreinterpretq_u8_u32 (a : uint32x4_t) : Result uint8x16_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u16_u32"]
def arm_shared.neon.generated.vreinterpretq_u16_u32 (a : uint32x4_t) : Result uint16x8_t :=
  ok (ArmA64.vreinterpretq a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vrev32q_u16"]
def arm_shared.neon.generated.vrev32q_u16 (a : uint16x8_t) : Result uint16x8_t :=
  ok (ArmA64.vrev32q_u16 a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vshlq_n_u32"]
def arm_shared.neon.generated.vshlq_n_u32 (N : Std.I32) (a : uint32x4_t) : Result uint32x4_t :=
  if 0 ≤ N.val ∧ N.val ≤ 31 then ok (ArmA64.vshlq_n_u32 N.val.toNat a) else fail .panic

@[rust_fun
  "core::core_arch::arm_shared::neon::{core::clone::Clone<core::core_arch::arm_shared::neon::uint32x4_t>}::clone"]
def arm_shared.neon.uint32x4_t.Insts.CoreCloneClone.clone (a : uint32x4_t) : Result uint32x4_t :=
  ok a

end core.core_arch

end chacha20_poly1305
