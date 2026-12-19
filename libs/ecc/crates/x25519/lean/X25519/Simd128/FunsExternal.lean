/-
The functions the simd128 extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- The intrinsics of `src/lanes.rs` are the shared models (`lean/wasm-simd128`), whose
  package checks each against node. A lane index outside the range stdarch's `static_assert!`
  accepts at compile time fails.
- `ct_wipe::barrier` is a compiler barrier: it returns, and changes nothing.
- Every other name is a function with no `#[cfg]` on `simd128`, so it resolves, inside the
  namespace `x25519.wasm32.simd128`, to the WebAssembly extraction's definition
  (`X25519.Wasm32.Funs`, `X25519.Wasm32.FunsExternal`), which its proofs cover.
-/
module
public import Aeneas
public import X25519.Simd128.Types
public import X25519.Wasm32.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

-- The intrinsics keep Rust's path inside the extraction's namespace, which repeats two names.
set_option linter.dupNamespace false

namespace x25519.wasm32.simd128

@[rust_fun "ct_wipe::barrier::barrier"]
def ct_wipe.barrier.barrier {T : Type _} (_ : T) : Result Unit := ok ()

namespace core.core_arch.wasm32.simd128

@[rust_fun
  "core::core_arch::wasm32::simd128::{core::clone::Clone<core::core_arch::wasm32::simd128::v128>}::clone"]
def v128.Insts.CoreCloneClone.clone (a : v128) : Result v128 := ok a

@[rust_fun "core::core_arch::wasm32::simd128::u32x4"]
def u32x4 (a0 a1 a2 a3 : Std.U32) : Result v128 :=
  ok (WasmSimd128.u32x4 a0.bv a1.bv a2.bv a3.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u32x4_splat"]
def u32x4_splat (a : Std.U32) : Result v128 := ok (WasmSimd128.u32x4_splat a.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u32x4_extract_lane"]
def u32x4_extract_lane (N : Std.Usize) (a : v128) : Result Std.U32 :=
  if h : N.val < 4 then ok ⟨WasmSimd128.u32x4_extract_lane ⟨N.val, h⟩ a⟩ else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_shuffle"]
def i32x4_shuffle (I0 I1 I2 I3 : Std.Usize) (a b : v128) : Result v128 :=
  if h : I0.val < 8 ∧ I1.val < 8 ∧ I2.val < 8 ∧ I3.val < 8 then
    ok (WasmSimd128.i32x4_shuffle ⟨I0.val, h.1⟩ ⟨I1.val, h.2.1⟩ ⟨I2.val, h.2.2.1⟩
      ⟨I3.val, h.2.2.2⟩ a b)
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_add"]
def i32x4_add (a b : v128) : Result v128 := ok (WasmSimd128.i32x4_add a b)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_sub"]
def i32x4_sub (a b : v128) : Result v128 := ok (WasmSimd128.i32x4_sub a b)

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_mul"]
def i32x4_mul (a b : v128) : Result v128 := ok (WasmSimd128.i32x4_mul a b)

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_add"]
def i64x2_add (a b : v128) : Result v128 := ok (WasmSimd128.i64x2_add a b)

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_extmul_low_u32x4"]
def i64x2_extmul_low_u32x4 (a b : v128) : Result v128 :=
  ok (WasmSimd128.i64x2_extmul_low_u32x4 a b)

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_extmul_high_u32x4"]
def i64x2_extmul_high_u32x4 (a b : v128) : Result v128 :=
  ok (WasmSimd128.i64x2_extmul_high_u32x4 a b)

@[rust_fun "core::core_arch::wasm32::simd128::i64x2_shl"]
def i64x2_shl (a : v128) (amt : Std.U32) : Result v128 := ok (WasmSimd128.i64x2_shl a amt.bv)

@[rust_fun "core::core_arch::wasm32::simd128::u64x2_shr"]
def u64x2_shr (a : v128) (amt : Std.U32) : Result v128 := ok (WasmSimd128.u64x2_shr a amt.bv)

@[rust_fun "core::core_arch::wasm32::simd128::v128_and"]
def v128_and (a b : v128) : Result v128 := ok (WasmSimd128.v128_and a b)

@[rust_fun "core::core_arch::wasm32::simd128::v128_xor"]
def v128_xor (a b : v128) : Result v128 := ok (WasmSimd128.v128_xor a b)

end core.core_arch.wasm32.simd128

end x25519.wasm32.simd128
