/-
The functions the x86_64 extraction leaves external. `check.sh` fails when the extraction needs
any other.

- The functions that `check.sh` keeps opaque as `SHARED_OPAQUE` have no `#[cfg]` that x86_64 and
  the host extraction tell apart, so inside the namespace `aes_gcm.x86` their names resolve to the
  host extraction's definitions (`AesGcm.Funs`), which the host's proofs cover, and aead-ciphers'
  functions to its extraction. `u128::from_ne_bytes` and `to_ne_bytes` are the host's too: x86_64
  is little-endian. So is `core::hint::black_box`, which returns its argument on every target.
- ct-wipe's wipes write each element's default value, as `AesGcm.FunsExternal` defines them.
  They are written again because each extraction has its own `Wipe` and `Plain` traits.
- The intrinsics are the instructions Intel's Intrinsics Guide names, through the models of
  Intel's pseudocode in `lean/x86-64` (`X86_64`).
- Whether the CPU has AES-NI or `PCLMULQDQ` is fixed for a run but unknown here, so the two
  `available` checks read the opaque `cpuHasAesNi` and `cpuHasPclmulqdq`, and a proof about a
  cipher covers both the instruction and the portable path.
-/
module
public import Aeneas
public import AesGcm.X86.Types
public import AesGcm.Funs
public import X86_64.Intrinsics
public import X86_64.AesInverse
@[expose] public section
set_option linter.dupNamespace false
open Aeneas Aeneas.Std Result

namespace core.core_arch.x86

@[rust_fun "core::core_arch::x86::aes::_mm_aesenc_si128"]
def aes._mm_aesenc_si128 (a roundKey : __m128i) : Result __m128i :=
  ok (X86_64._mm_aesenc_si128 a roundKey)

@[rust_fun "core::core_arch::x86::aes::_mm_aesenclast_si128"]
def aes._mm_aesenclast_si128 (a roundKey : __m128i) : Result __m128i :=
  ok (X86_64._mm_aesenclast_si128 a roundKey)

@[rust_fun "core::core_arch::x86::aes::_mm_aesdec_si128"]
def aes._mm_aesdec_si128 (a roundKey : __m128i) : Result __m128i :=
  ok (X86_64._mm_aesdec_si128 a roundKey)

@[rust_fun "core::core_arch::x86::aes::_mm_aesdeclast_si128"]
def aes._mm_aesdeclast_si128 (a roundKey : __m128i) : Result __m128i :=
  ok (X86_64._mm_aesdeclast_si128 a roundKey)

@[rust_fun "core::core_arch::x86::aes::_mm_aesimc_si128"]
def aes._mm_aesimc_si128 (a : __m128i) : Result __m128i :=
  ok (X86_64._mm_aesimc_si128 a)

/-- The immediate is one octet: Rust rejects any other at compile time. -/
@[rust_fun "core::core_arch::x86::pclmulqdq::_mm_clmulepi64_si128"]
def pclmulqdq._mm_clmulepi64_si128 (IMM8 : Std.I32) (a b : __m128i) : Result __m128i :=
  if 0 ≤ IMM8.val ∧ IMM8.val ≤ 255 then ok (X86_64._mm_clmulepi64_si128 IMM8.val.toNat a b)
  else fail .panic

@[rust_fun "core::core_arch::x86::sse2::_mm_xor_si128"]
def sse2._mm_xor_si128 (a b : __m128i) : Result __m128i := ok (X86_64._mm_xor_si128 a b)

@[rust_fun "core::core_arch::x86::sse2::_mm_set_epi64x"]
def sse2._mm_set_epi64x (e1 e0 : Std.I64) : Result __m128i :=
  ok (X86_64._mm_set_epi64x e1.bv e0.bv)

@[rust_fun "core::core_arch::x86::sse2::_mm_unpackhi_epi64"]
def sse2._mm_unpackhi_epi64 (a b : __m128i) : Result __m128i :=
  ok (X86_64._mm_unpackhi_epi64 a b)

@[rust_fun "core::core_arch::x86::sse2::_mm_setzero_si128"]
def sse2._mm_setzero_si128 : Result __m128i := ok X86_64._mm_setzero_si128

@[rust_fun
  "core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m128i>}::clone"]
def __m128i.Insts.CoreCloneClone.clone (a : __m128i) : Result __m128i := ok a

end core.core_arch.x86

@[rust_fun "core::core_arch::x86_64::sse2::_mm_cvtsi128_si64"]
def core.core_arch.x86_64.sse2._mm_cvtsi128_si64 (a : core.core_arch.x86.__m128i) :
    Result Std.I64 :=
  ok ⟨X86_64._mm_cvtsi128_si64 a⟩

namespace aes_gcm.x86

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Std.Array T N) : Result (Std.Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Std.Array.from l h) else fail .panic

/-- Whether the CPU running the code has AES-NI: fixed for a run, unknown to the proofs. -/
opaque cpuHasAesNi : Bool

/-- Whether the CPU running the code has `PCLMULQDQ`: fixed for a run, unknown to the proofs. -/
opaque cpuHasPclmulqdq : Bool

def aes.x86.available : Result Bool := ok cpuHasAesNi

def ghash.clmul.available : Result Bool := ok cpuHasPclmulqdq

end aes_gcm.x86
