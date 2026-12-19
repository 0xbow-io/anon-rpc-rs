/-
The types the WebAssembly extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- `v128` is its 128 bits. The WebAssembly specification's `i8x16` and `i32x4` interpretations
  number lanes from the least significant bits: octet `k` is bits `8 k` to `8 k + 7`, and word
  `k` is bits `32 k` to `32 k + 31`.
- `Limbs26` and ct-wipe's `Secret` are the host extraction's: they have no `#[cfg]` that the two
  extractions tell apart, so inside the namespace `chacha20_poly1305.wasm32` the names resolve to
  the host extraction's definitions (`Chacha20Poly1305.Types`).
-/
module
public import Aeneas
public import Chacha20Poly1305.Types
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_type "core::core_arch::wasm32::simd128::v128"]
abbrev core.core_arch.wasm32.simd128.v128 : Type := BitVec 128
