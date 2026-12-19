/-
The functions the x86_64 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- The AVX and AVX2 intrinsics of `src/simd/avx2.rs` are defined on the four 64-bit elements of
  `__m256i` (X86/TypesExternal.lean) as stdarch's source (`core::core_arch::x86`) and Intel's
  intrinsics guide define them. A const-generic immediate outside the range stdarch's
  `static_assert_uimm_bits!` accepts at compile time fails.
- `simd::avx2::available` detects AVX2 at run time, as the x86_64 baseline lacks it. Whether
  the CPU has it is fixed for a run but unknown here, so it reads the opaque `cpuHasAvx2`, and
  the dispatch theorems cover both answers.
- `__m256i`'s `Clone`, which `[_mm256_set1_epi64x(0); LANES]` reaches, returns its argument: the
  type is `Copy`.
- The portable permutation and the scalar node rounds have no `#[cfg]`, so both
  targets compile the same code, and inside the namespace `keccak_kmac.x86` their names resolve
  to the host extraction's definitions (`KeccakKmac.Funs`), which the host's proofs cover.
  `wipe::wipe_frames` and `wipe::wipe_x4_frames` resolve to the host's definitions the same way.
-/
module
public import Aeneas
public import KeccakKmac.X86.Types
public import KeccakKmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

open core.core_arch.x86 in
/-- `_mm256_set_epi64x(e3, e2, e1, e0)`: element `k` is `ek`. -/
@[rust_fun "core::core_arch::x86::avx::_mm256_set_epi64x"]
def core.core_arch.x86.avx._mm256_set_epi64x (e3 e2 e1 e0 : Std.I64) : Result __m256i :=
  ok fun k => match k with
    | 0 => ⟨e0.bv⟩
    | 1 => ⟨e1.bv⟩
    | 2 => ⟨e2.bv⟩
    | 3 => ⟨e3.bv⟩

open core.core_arch.x86 in
/-- `_mm256_set1_epi64x(a)`: every element is `a`. -/
@[rust_fun "core::core_arch::x86::avx::_mm256_set1_epi64x"]
def core.core_arch.x86.avx._mm256_set1_epi64x (a : Std.I64) : Result __m256i :=
  ok fun _ => ⟨a.bv⟩

open core.core_arch.x86 in
/-- `_mm256_andnot_si256(a, b)`: `(NOT a) AND b`. -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_andnot_si256"]
def core.core_arch.x86.avx2._mm256_andnot_si256 (a b : __m256i) : Result __m256i :=
  ok fun k => ~~~(a k) &&& b k

open core.core_arch.x86 in
/-- `_mm256_or_si256(a, b)`: `a OR b`. -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_or_si256"]
def core.core_arch.x86.avx2._mm256_or_si256 (a b : __m256i) : Result __m256i :=
  ok fun k => a k ||| b k

open core.core_arch.x86 in
/-- `_mm256_xor_si256(a, b)`: `a XOR b`. -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_xor_si256"]
def core.core_arch.x86.avx2._mm256_xor_si256 (a b : __m256i) : Result __m256i :=
  ok fun k => a k ^^^ b k

open core.core_arch.x86 in
/-- `_mm256_slli_epi64::<IMM8>(a)`: each element shifted left by `IMM8`, or zero when `IMM8` is
64 or more. -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_slli_epi64"]
def core.core_arch.x86.avx2._mm256_slli_epi64 (IMM8 : Std.I32) (a : __m256i) : Result __m256i :=
  if 0 ≤ IMM8.val ∧ IMM8.val < 256 then
    ok fun k => if 64 ≤ IMM8.val then 0#u64 else ⟨(a k).bv <<< IMM8.val.toNat⟩
  else fail .panic

open core.core_arch.x86 in
/-- `_mm256_srli_epi64::<IMM8>(a)`: each element shifted right, filling with zeros, by `IMM8`,
or zero when `IMM8` is 64 or more. -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_srli_epi64"]
def core.core_arch.x86.avx2._mm256_srli_epi64 (IMM8 : Std.I32) (a : __m256i) : Result __m256i :=
  if 0 ≤ IMM8.val ∧ IMM8.val < 256 then
    ok fun k => if 64 ≤ IMM8.val then 0#u64 else ⟨(a k).bv >>> IMM8.val.toNat⟩
  else fail .panic

open core.core_arch.x86 in
@[rust_fun "core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m256i>}::clone"]
def core.core_arch.x86.__m256i.Insts.CoreCloneClone.clone (a : __m256i) : Result __m256i :=
  ok a

open core.core_arch.x86 in
/-- `_mm256_extract_epi64::<INDEX>(a)`: element `INDEX`. -/
@[rust_fun "core::core_arch::x86_64::avx::_mm256_extract_epi64"]
def core.core_arch.x86_64.avx._mm256_extract_epi64 (INDEX : Std.I32) (a : __m256i) :
    Result Std.I64 :=
  if h : 0 ≤ INDEX.val ∧ INDEX.val < 4 then ok ⟨(a ⟨INDEX.val.toNat, by omega⟩).bv⟩
  else fail .panic

/-- Whether the CPU running the code has AVX2: fixed for a run, unknown to the proofs. -/
opaque cpuHasAvx2 : Bool

def simd.avx2.available : Result Bool := ok cpuHasAvx2
