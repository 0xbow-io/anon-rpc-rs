/-
The types the simd128 extraction leaves external: `v128`, as the shared models hold it
(`lean/wasm-simd128`), and the WebAssembly extraction's (`X25519.Wasm32.Types`), which the names
resolve to inside the namespace `x25519.wasm32.simd128`.
-/
module
public import Aeneas
public import X25519.Wasm32.Types
public import WasmSimd128.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

-- The type keeps Rust's path inside the extraction's namespace, which repeats two names.
set_option linter.dupNamespace false

namespace x25519.wasm32.simd128

@[rust_type "core::core_arch::wasm32::simd128::v128"]
abbrev core.core_arch.wasm32.simd128.v128 : Type := WasmSimd128.V128

end x25519.wasm32.simd128
