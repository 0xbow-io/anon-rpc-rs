/-
The type the wasm32 extraction with `simd128` leaves external: `v128`, 128 bits held as their two
64-bit lanes, as the intrinsic models in `lean/wasm-simd128` (`WasmSimd128`) take it. It is declared
inside this extraction's namespace, since other crates' extractions declare the same Rust name at
the root.
-/
module
public import Aeneas
public import Sha2Hmac.Types
public import WasmSimd128.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

namespace sha2_hmac.simd128

@[rust_type "core::core_arch::wasm32::simd128::v128"]
abbrev core.core_arch.wasm32.simd128.v128 : Type := WasmSimd128.V128

end sha2_hmac.simd128
