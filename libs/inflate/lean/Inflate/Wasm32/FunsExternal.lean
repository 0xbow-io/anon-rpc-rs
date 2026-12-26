/-
The functions the wasm32 extraction with `simd128` leaves external, written by hand. `check.sh`
fails when the extraction needs any other.

- The simd128 intrinsics of `src/arch/wasm32.rs` are `lean/wasm-simd128`'s models, checked
  against node by its known answers. Rust's `u16x8_add`, `u16x8_extadd_pairwise_u8x16`,
  `u16x8_extend_low_u8x16`, `u16x8_extend_high_u8x16`, `u32x4_add`, `u32x4_extadd_pairwise_u16x8`,
  `u32x4_extmul_low_u16x8`, `u32x4_extmul_high_u16x8` and `u32x4_shl` are the `i16x8_` and `i32x4_`
  instructions of the same names, which the extraction calls. A lane index outside the range
  stdarch's `static_assert!` accepts at compile time fails.
- `usize::trailing_zeros` is the number of zero bits below the lowest set bit, and the width for 0.
- `Result::unwrap_or_default` is the `Ok` value, or the type's default for an `Err`.
- Every other name has no `#[cfg]` on the target and resolves, inside the namespace
  `inflate_decoder.wasm32`, to the host extraction's external item (`Inflate.FunsExternal`).
-/
module
public import Aeneas
public import Inflate.Wasm32.Types
public import Inflate.FunsExternal
public import WasmSimd128.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace inflate_decoder.wasm32

@[rust_fun "core::num::{usize}::trailing_zeros"]
def core.num.Usize.trailing_zeros (x : Std.Usize) : Result Std.U32 :=
  let zeros := ((List.range Usize.numBits).find? fun i => x.val.testBit i).getD Usize.numBits
  ok ⟨BitVec.ofNat 32 zeros⟩

@[rust_fun "core::result::{core::result::Result<@T, @E>}::unwrap_or_default"]
def core.result.Result.unwrap_or_default {T E : Type _} (inst : core.default.Default T) :
    core.result.Result T E → Result T
  | .Ok x => ok x
  | .Err _ => inst.default

end inflate_decoder.wasm32

namespace inflate_decoder.wasm32.core.core_arch.wasm32.simd128

@[rust_fun "core::core_arch::wasm32::simd128::u16x8"]
def u16x8 (a0 a1 a2 a3 a4 a5 a6 a7 : Std.U16) : Result v128 :=
  ok (WasmSimd128.u16x8 a0.bv a1.bv a2.bv a3.bv a4.bv a5.bv a6.bv a7.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u16x8_splat"]
def u16x8_splat (a : Std.U16) : Result v128 := ok (WasmSimd128.u16x8_splat a.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u32x4_splat"]
def u32x4_splat (a : Std.U32) : Result v128 := ok (WasmSimd128.u32x4_splat a.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u64x2"]
def u64x2 (a0 a1 : Std.U64) : Result v128 := ok (WasmSimd128.u64x2 a0.bv a1.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u32x4_extract_lane"]
def u32x4_extract_lane (N : Std.Usize) (a : v128) : Result Std.U32 :=
  if h : N.val < 4 then ok ⟨WasmSimd128.u32x4_extract_lane ⟨N.val, h⟩ a⟩ else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i16x8_add"]
def i16x8_add (a b : v128) : Result v128 := ok (WasmSimd128.i16x8_add a b)

@[rust_fun "core::core_arch::wasm32::simd128::i16x8_extadd_pairwise_u8x16"]
def i16x8_extadd_pairwise_u8x16 (a : v128) : Result v128 :=
  ok (WasmSimd128.i16x8_extadd_pairwise_u8x16 a)

@[rust_fun "core::core_arch::wasm32::simd128::i16x8_extend_low_u8x16"]
def i16x8_extend_low_u8x16 (a : v128) : Result v128 := ok (WasmSimd128.i16x8_extend_low_u8x16 a)

@[rust_fun "core::core_arch::wasm32::simd128::i16x8_extend_high_u8x16"]
def i16x8_extend_high_u8x16 (a : v128) : Result v128 := ok (WasmSimd128.i16x8_extend_high_u8x16 a)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_add"]
def i32x4_add (a b : v128) : Result v128 := ok (WasmSimd128.i32x4_add a b)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_extadd_pairwise_u16x8"]
def i32x4_extadd_pairwise_u16x8 (a : v128) : Result v128 :=
  ok (WasmSimd128.i32x4_extadd_pairwise_u16x8 a)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_extmul_low_u16x8"]
def i32x4_extmul_low_u16x8 (a b : v128) : Result v128 :=
  ok (WasmSimd128.i32x4_extmul_low_u16x8 a b)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_extmul_high_u16x8"]
def i32x4_extmul_high_u16x8 (a b : v128) : Result v128 :=
  ok (WasmSimd128.i32x4_extmul_high_u16x8 a b)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_shl"]
def i32x4_shl (a : v128) (amt : Std.U32) : Result v128 := ok (WasmSimd128.i32x4_shl a amt.bv)

end inflate_decoder.wasm32.core.core_arch.wasm32.simd128
