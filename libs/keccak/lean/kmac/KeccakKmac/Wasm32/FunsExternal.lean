/-
The functions the WebAssembly extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

- The simd128 intrinsics of `src/simd/wasm.rs` are the shared models (`lean/wasm-simd128`), whose
  package checks each against node. A lane index outside the range stdarch's `static_assert!`
  accepts at compile time fails.
- `v128`'s `Clone`, which `[u64x2_splat(0); LANES]` reaches, returns its argument: the type is
  `Copy`.
- The portable permutation and the scalar node rounds have no `#[cfg]`, so both
  targets compile the same code, and inside the namespace `keccak_kmac.wasm32` their names
  resolve to the host extraction's definitions (`KeccakKmac.Funs`), which the host's proofs
  cover. `wipe::wipe_frames` and `wipe::wipe_x4_frames` resolve to the host's definitions the
  same way.
-/
module
public import Aeneas
public import KeccakKmac.Wasm32.Types
public import KeccakKmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

-- The intrinsics keep Rust's path inside the extraction's namespace, which repeats two names.
set_option linter.dupNamespace false

namespace keccak_kmac.wasm32.core.core_arch.wasm32.simd128

@[rust_fun "core::core_arch::wasm32::simd128::u64x2"]
def u64x2 (a0 a1 : Std.U64) : Result v128 := ok (ofModel (WasmSimd128.u64x2 a0.bv a1.bv))

@[rust_fun "core::core_arch::wasm32::simd128::u64x2_splat"]
def u64x2_splat (a : Std.U64) : Result v128 := ok (ofModel (WasmSimd128.u64x2_splat a.bv))

@[rust_fun "core::core_arch::wasm32::simd128::u64x2_extract_lane"]
def u64x2_extract_lane (N : Std.Usize) (a : v128) : Result Std.U64 :=
  if h : N.val < 2 then ok ⟨WasmSimd128.u64x2_extract_lane ⟨N.val, h⟩ (toModel a)⟩
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::v128_andnot"]
def v128_andnot (a b : v128) : Result v128 :=
  ok (ofModel (WasmSimd128.v128_andnot (toModel a) (toModel b)))

@[rust_fun "core::core_arch::wasm32::simd128::v128_or"]
def v128_or (a b : v128) : Result v128 :=
  ok (ofModel (WasmSimd128.v128_or (toModel a) (toModel b)))

@[rust_fun "core::core_arch::wasm32::simd128::v128_xor"]
def v128_xor (a b : v128) : Result v128 :=
  ok (ofModel (WasmSimd128.v128_xor (toModel a) (toModel b)))

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_shl"]
def i64x2_shl (a : v128) (amt : Std.U32) : Result v128 :=
  ok (ofModel (WasmSimd128.i64x2_shl (toModel a) amt.bv))

@[rust_fun "core::core_arch::wasm32::simd128::u64x2_shr"]
def u64x2_shr (a : v128) (amt : Std.U32) : Result v128 :=
  ok (ofModel (WasmSimd128.u64x2_shr (toModel a) amt.bv))

@[rust_fun
  "core::core_arch::wasm32::simd128::{core::clone::Clone<core::core_arch::wasm32::simd128::v128>}::clone"]
def v128.Insts.CoreCloneClone.clone (a : v128) : Result v128 := ok a

end keccak_kmac.wasm32.core.core_arch.wasm32.simd128
