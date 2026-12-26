import Lake
open Lake DSL

/-! The WebAssembly simd128 models import only Lean's core library, so this package needs no
Aeneas or Mathlib. The proof packages that use them (x25519's and chacha20-poly1305's) add `require aeneas` the way
`libs/u256num/lean/lakefile.lean` does. -/

package «wasm_simd128_lean»

lean_lib «WasmSimd128» {}

/-- Evaluates the models on the known answers node gave under `vectors/` and exits nonzero on any
mismatch. -/
lean_exe «wasm-simd128-kat» where
  root := `WasmSimd128Kat
