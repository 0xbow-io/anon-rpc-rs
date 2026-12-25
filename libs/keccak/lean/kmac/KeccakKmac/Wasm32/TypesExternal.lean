/-
The standard-library types the WebAssembly extraction reaches and Aeneas's library does not
define, written by hand. `check.sh` fails when the extraction needs any other.

- `v128` is 128 bits, held as its two 64-bit lanes: lane `k` is bits `64k` to `64k + 63`, the
  lanes WebAssembly's `i64x2` interpretation indexes. The shared models (`lean/wasm-simd128`)
  hold the same lanes as bit vectors, where the proofs here use Aeneas's `U64`. `toModel` and
  `ofModel` change between the two.
-/
module
public import Aeneas
public import KeccakKmac.Types
public import WasmSimd128.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

-- The type keeps Rust's path inside the extraction's namespace, which repeats two names.
set_option linter.dupNamespace false

namespace keccak_kmac.wasm32.core.core_arch.wasm32.simd128

@[rust_type "core::core_arch::wasm32::simd128::v128"]
abbrev v128 : Type := Fin 2 → Std.U64

/-- The vector as the shared models hold it. -/
def toModel (a : v128) : WasmSimd128.V128 := fun k => (a k).bv

/-- A vector of the shared models as `v128`. -/
def ofModel (a : WasmSimd128.V128) : v128 := fun k => ⟨a k⟩

end keccak_kmac.wasm32.core.core_arch.wasm32.simd128
