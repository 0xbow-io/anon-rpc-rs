module
public import X86_64.Crypto
public import X86_64.Sha
public import X86_64.Sse

/-!
# The SSE intrinsics the kernels call, as instructions

Rust's `core::arch::x86_64` intrinsics follow the Intel Intrinsics Guide, which gives each one's
instruction and operand order, or its operation where it compiles to a sequence. An `__m128i` is
the register's 128 bits, and an `i32` or `i64` argument or result its 32 or 64 bits.

The known answers (`X86_64Kat`) run each intrinsic through Rust and compare its result with the
definition here, which checks the operand order along with the instruction model.
-/

@[expose] public section

namespace X86_64

/-- `_mm_aesenc_si128(a, RoundKey)`: `AESENC a, RoundKey`. -/
def _mm_aesenc_si128 (a roundKey : BitVec 128) : BitVec 128 := AESENC a roundKey

/-- `_mm_aesenclast_si128(a, RoundKey)`: `AESENCLAST a, RoundKey`. -/
def _mm_aesenclast_si128 (a roundKey : BitVec 128) : BitVec 128 := AESENCLAST a roundKey

/-- `_mm_clmulepi64_si128(a, b, imm8)`: `PCLMULQDQ a, b, imm8`. -/
def _mm_clmulepi64_si128 (imm8 : Nat) (a b : BitVec 128) : BitVec 128 := PCLMULQDQ a b imm8

/-- `_mm_xor_si128(a, b)`: `PXOR a, b`. -/
def _mm_xor_si128 (a b : BitVec 128) : BitVec 128 := PXOR a b

/-- `_mm_setzero_si128()`: `PXOR xmm, xmm`, all zeros. -/
def _mm_setzero_si128 : BitVec 128 := 0

/-- `_mm_set_epi64x(e1, e0)`: `dst[63:0] := e0; dst[127:64] := e1`. -/
def _mm_set_epi64x (e1 e0 : BitVec 64) : BitVec 128 := e1 ++ e0

/-- `_mm_cvtsi128_si64(a)`: `MOVQ r64, a`, the low quadword. -/
def _mm_cvtsi128_si64 (a : BitVec 128) : BitVec 64 := ArmA64.elem a 0 64

/-- `_mm_unpackhi_epi64(a, b)`: `PUNPCKHQDQ a, b`. -/
def _mm_unpackhi_epi64 (a b : BitVec 128) : BitVec 128 := PUNPCKHQDQ a b

/-- `_mm_set_epi32(e3, e2, e1, e0)`: `dst[31:0] := e0; dst[63:32] := e1; dst[95:64] := e2;
dst[127:96] := e3`. -/
def _mm_set_epi32 (e3 e2 e1 e0 : BitVec 32) : BitVec 128 := e3 ++ e2 ++ e1 ++ e0

/-- `_mm_add_epi32(a, b)`: `PADDD a, b`. -/
def _mm_add_epi32 (a b : BitVec 128) : BitVec 128 := PADDD a b

/-- `_mm_shuffle_epi32(a, imm8)`: `PSHUFD dst, a, imm8`. -/
def _mm_shuffle_epi32 (imm8 : Nat) (a : BitVec 128) : BitVec 128 := PSHUFD a imm8

/-- `_mm_shuffle_epi8(a, b)`: `PSHUFB a, b`. -/
def _mm_shuffle_epi8 (a b : BitVec 128) : BitVec 128 := PSHUFB a b

/-- `_mm_alignr_epi8(a, b, imm8)`: `PALIGNR a, b, imm8`. -/
def _mm_alignr_epi8 (imm8 : Nat) (a b : BitVec 128) : BitVec 128 := PALIGNR a b imm8

/-- `_mm_blend_epi16(a, b, imm8)`: `PBLENDW a, b, imm8`. -/
def _mm_blend_epi16 (imm8 : Nat) (a b : BitVec 128) : BitVec 128 := PBLENDW a b imm8

/-- `_mm_extract_epi32(a, imm8)`: `PEXTRD r32, a, imm8`. -/
def _mm_extract_epi32 (imm8 : Nat) (a : BitVec 128) : BitVec 32 := PEXTRD a imm8

/-- `_mm_sha256rnds2_epu32(a, b, k)`: `SHA256RNDS2 a, b, <k>`, with the state words `C`, `D`, `G`,
`H` in `a` and `A`, `B`, `E`, `F` in `b`. -/
def _mm_sha256rnds2_epu32 (a b k : BitVec 128) : BitVec 128 := SHA256RNDS2 a b k

/-- `_mm_sha256msg1_epu32(a, b)`: `SHA256MSG1 a, b`. -/
def _mm_sha256msg1_epu32 (a b : BitVec 128) : BitVec 128 := SHA256MSG1 a b

/-- `_mm_sha256msg2_epu32(a, b)`: `SHA256MSG2 a, b`. -/
def _mm_sha256msg2_epu32 (a b : BitVec 128) : BitVec 128 := SHA256MSG2 a b

end X86_64
