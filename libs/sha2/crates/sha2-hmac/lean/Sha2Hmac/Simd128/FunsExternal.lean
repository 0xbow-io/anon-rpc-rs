/-
The functions the wasm32 extraction with `simd128` leaves external, written by hand. `check.sh`
fails when the extraction needs any other.

- The simd128 intrinsics of `src/hw/wasm32.rs` are `lean/wasm-simd128`'s models. A lane index outside
  the range stdarch's `static_assert!` accepts at compile time fails.
- Every other name has no `#[cfg]` on the target and resolves, inside the namespace
  `sha2_hmac.simd128`, to the host extraction's external item (`Sha2Hmac.FunsExternal`).
-/
module
public import Aeneas
public import Sha2Hmac.Simd128.Types
public import Sha2Hmac.FunsExternal
public import WasmSimd128.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

namespace sha2_hmac.simd128.core.core_arch.wasm32.simd128

@[rust_fun "core::core_arch::wasm32::simd128::u32x4"]
def u32x4 (a0 a1 a2 a3 : Std.U32) : Result v128 := ok (WasmSimd128.u32x4 a0.bv a1.bv a2.bv a3.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u64x2"]
def u64x2 (a0 a1 : Std.U64) : Result v128 := ok (WasmSimd128.u64x2 a0.bv a1.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u32x4_extract_lane"]
def u32x4_extract_lane (N : Std.Usize) (a : v128) : Result Std.U32 :=
  if h : N.val < 4 then ok ⟨WasmSimd128.u32x4_extract_lane ⟨N.val, h⟩ a⟩ else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::u64x2_extract_lane"]
def u64x2_extract_lane (N : Std.Usize) (a : v128) : Result Std.U64 :=
  if h : N.val < 2 then ok ⟨WasmSimd128.u64x2_extract_lane ⟨N.val, h⟩ a⟩ else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i8x16_shuffle"]
def i8x16_shuffle (I0 I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 : Std.Usize)
    (a b : v128) : Result v128 :=
  let I := [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14, I15]
  if h : ∀ k : Fin 16, I[k].val < 32 then
    ok (WasmSimd128.i8x16_shuffle (fun k => ⟨I[k].val, h k⟩) a b)
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_shuffle"]
def i32x4_shuffle (I0 I1 I2 I3 : Std.Usize) (a b : v128) : Result v128 :=
  if h : I0.val < 8 ∧ I1.val < 8 ∧ I2.val < 8 ∧ I3.val < 8 then
    ok (WasmSimd128.i32x4_shuffle ⟨I0.val, h.1⟩ ⟨I1.val, h.2.1⟩ ⟨I2.val, h.2.2.1⟩
      ⟨I3.val, h.2.2.2⟩ a b)
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_shuffle"]
def i64x2_shuffle (I0 I1 : Std.Usize) (a b : v128) : Result v128 :=
  if h : I0.val < 4 ∧ I1.val < 4 then
    ok (WasmSimd128.i64x2_shuffle ⟨I0.val, h.1⟩ ⟨I1.val, h.2⟩ a b)
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_add"]
def i32x4_add (a b : v128) : Result v128 := ok (WasmSimd128.i32x4_add a b)

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_add"]
def i64x2_add (a b : v128) : Result v128 := ok (WasmSimd128.i64x2_add a b)

@[rust_fun "core::core_arch::wasm32::simd128::v128_xor"]
def v128_xor (a b : v128) : Result v128 := ok (WasmSimd128.v128_xor a b)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_shl"]
def i32x4_shl (a : v128) (amt : Std.U32) : Result v128 := ok (WasmSimd128.i32x4_shl a amt.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u32x4_shr"]
def u32x4_shr (a : v128) (amt : Std.U32) : Result v128 := ok (WasmSimd128.u32x4_shr a amt.bv)

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_shl"]
def i64x2_shl (a : v128) (amt : Std.U32) : Result v128 := ok (WasmSimd128.i64x2_shl a amt.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u64x2_shr"]
def u64x2_shr (a : v128) (amt : Std.U32) : Result v128 := ok (WasmSimd128.u64x2_shr a amt.bv)

end sha2_hmac.simd128.core.core_arch.wasm32.simd128
