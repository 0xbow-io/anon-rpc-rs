/-
The functions the x86_64 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- The intrinsics of `src/hw/x86.rs` are the instructions Intel's Intrinsics Guide names, through
  the models of Intel's pseudocode in `lean/x86-64` (`X86_64.Intrinsics`). An immediate outside the
  range stdarch's `static_assert!` accepts at compile time fails.
- Whether the CPU has the SHA extensions, SSSE3 and SSE4.1 is fixed for a run but unknown here, so
  `sha256_available` reads the opaque `cpuHasSha`, and a proof about `compress` covers both the
  instruction and the portable path.
- Every other name has no `#[cfg]` on the target and resolves, inside the namespace
  `sha2_hmac.x86`, to the host extraction's external item (`Sha2Hmac.FunsExternal`).
-/
module
public import Aeneas
public import Sha2Hmac.X86.Types
public import Sha2Hmac.FunsExternal
public import X86_64.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

-- The intrinsics keep Rust's path inside the extraction's namespace, which repeats a name.
set_option linter.dupNamespace false

namespace sha2_hmac.x86

/-- Whether the CPU running the code has the SHA extensions, SSSE3 and SSE4.1: fixed for a run,
unknown to the proofs. -/
opaque cpuHasSha : Bool

def hw.x86.sha256_available : Result Bool := ok cpuHasSha

namespace core.core_arch.x86

@[rust_fun "core::core_arch::x86::sse2::_mm_add_epi32"]
def sse2._mm_add_epi32 (a b : __m128i) : Result __m128i := ok (X86_64._mm_add_epi32 a b)

@[rust_fun "core::core_arch::x86::sse2::_mm_set_epi64x"]
def sse2._mm_set_epi64x (e1 e0 : Std.I64) : Result __m128i :=
  ok (X86_64._mm_set_epi64x e1.bv e0.bv)

@[rust_fun "core::core_arch::x86::sse2::_mm_set_epi32"]
def sse2._mm_set_epi32 (e3 e2 e1 e0 : Std.I32) : Result __m128i :=
  ok (X86_64._mm_set_epi32 e3.bv e2.bv e1.bv e0.bv)

@[rust_fun "core::core_arch::x86::sse2::_mm_shuffle_epi32"]
def sse2._mm_shuffle_epi32 (IMM8 : Std.I32) (a : __m128i) : Result __m128i :=
  if 0 ≤ IMM8.val ∧ IMM8.val < 256 then ok (X86_64._mm_shuffle_epi32 IMM8.val.toNat a)
  else fail .panic

@[rust_fun "core::core_arch::x86::ssse3::_mm_shuffle_epi8"]
def ssse3._mm_shuffle_epi8 (a b : __m128i) : Result __m128i := ok (X86_64._mm_shuffle_epi8 a b)

@[rust_fun "core::core_arch::x86::ssse3::_mm_alignr_epi8"]
def ssse3._mm_alignr_epi8 (IMM8 : Std.I32) (a b : __m128i) : Result __m128i :=
  if 0 ≤ IMM8.val ∧ IMM8.val < 256 then ok (X86_64._mm_alignr_epi8 IMM8.val.toNat a b)
  else fail .panic

@[rust_fun "core::core_arch::x86::sse41::_mm_blend_epi16"]
def sse41._mm_blend_epi16 (IMM8 : Std.I32) (a b : __m128i) : Result __m128i :=
  if 0 ≤ IMM8.val ∧ IMM8.val < 256 then ok (X86_64._mm_blend_epi16 IMM8.val.toNat a b)
  else fail .panic

@[rust_fun "core::core_arch::x86::sse41::_mm_extract_epi32"]
def sse41._mm_extract_epi32 (IMM8 : Std.I32) (a : __m128i) : Result Std.I32 :=
  if 0 ≤ IMM8.val ∧ IMM8.val < 4 then ok ⟨X86_64._mm_extract_epi32 IMM8.val.toNat a⟩
  else fail .panic

@[rust_fun "core::core_arch::x86::sha::_mm_sha256rnds2_epu32"]
def sha._mm_sha256rnds2_epu32 (a b k : __m128i) : Result __m128i :=
  ok (X86_64._mm_sha256rnds2_epu32 a b k)

@[rust_fun "core::core_arch::x86::sha::_mm_sha256msg1_epu32"]
def sha._mm_sha256msg1_epu32 (a b : __m128i) : Result __m128i :=
  ok (X86_64._mm_sha256msg1_epu32 a b)

@[rust_fun "core::core_arch::x86::sha::_mm_sha256msg2_epu32"]
def sha._mm_sha256msg2_epu32 (a b : __m128i) : Result __m128i :=
  ok (X86_64._mm_sha256msg2_epu32 a b)

end core.core_arch.x86

end sha2_hmac.x86
