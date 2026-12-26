/-
The functions the WebAssembly extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

- The simd128 intrinsics of `src/chacha20/simd128.rs` are `lean/wasm-simd128`'s models, on the
  register's two 64-bit lanes. A lane index outside the range stdarch's `static_assert!` accepts
  at compile time fails. `v128`'s `Clone` returns its argument: the type is `Copy`.
- `TryFromIntError`'s `Debug` writes a message into a formatter, which the model doesn't hold.
  Only the panic of `expect` would call it.
- The functions that `check.sh` keeps opaque as `SHARED_OPAQUE`, `pad_block` and `Limbs26` have
  no `#[cfg]` that the two extractions tell apart, so inside the namespace
  `chacha20_poly1305.wasm32` their names resolve to the host extraction's definitions
  (`Chacha20Poly1305.Funs`), which the host's proofs cover, and aead-ciphers' functions to its
  extraction.
- ct-wipe's wipes write each element's default value and its `Secret` holds its value, as
  `Chacha20Poly1305.FunsExternal` defines them. They are written again because each extraction has its
  own `Wipe` and `Plain` traits.
-/
module
public import Aeneas
public import Chacha20Poly1305.Wasm32.Types
public import Chacha20Poly1305.Funs
public import WasmSimd128.Intrinsics
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Chacha20Poly1305.Wasm

/-- A register as the two 64-bit lanes `WasmSimd128` holds it in. -/
def split (r : BitVec 128) : WasmSimd128.V128 := fun k => r.extractLsb' (64 * k.val) 64

/-- The register with the two 64-bit lanes `v`. -/
def join (v : WasmSimd128.V128) : BitVec 128 := v 1 ++ v 0

end Chacha20Poly1305.Wasm

namespace core.core_arch.wasm32.simd128
open Chacha20Poly1305.Wasm

@[rust_fun
  "core::core_arch::wasm32::simd128::{core::clone::Clone<core::core_arch::wasm32::simd128::v128>}::clone"]
def v128.Insts.CoreCloneClone.clone (a : v128) : Result v128 := ok a

@[rust_fun "core::core_arch::wasm32::simd128::u32x4"]
def u32x4 (a0 a1 a2 a3 : Std.U32) : Result v128 :=
  ok (join (WasmSimd128.u32x4 a0.bv a1.bv a2.bv a3.bv))

@[rust_fun "core::core_arch::wasm32::simd128::u64x2"]
def u64x2 (a0 a1 : Std.U64) : Result v128 := ok (join (WasmSimd128.u64x2 a0.bv a1.bv))

@[rust_fun "core::core_arch::wasm32::simd128::u64x2_extract_lane"]
def u64x2_extract_lane (N : Std.Usize) (a : v128) : Result Std.U64 :=
  if h : N.val < 2 then ok ⟨WasmSimd128.u64x2_extract_lane ⟨N.val, h⟩ (split a)⟩
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i8x16_shuffle"]
def i8x16_shuffle (I0 I1 I2 I3 I4 I5 I6 I7 I8 I9 I10 I11 I12 I13 I14 I15 : Std.Usize)
    (a b : v128) : Result v128 :=
  let I := [I0, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14, I15]
  if h : ∀ k : Fin 16, I[k].val < 32 then
    ok (join (WasmSimd128.i8x16_shuffle (fun k => ⟨I[k].val, h k⟩) (split a) (split b)))
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_shuffle"]
def i32x4_shuffle (I0 I1 I2 I3 : Std.Usize) (a b : v128) : Result v128 :=
  if h : I0.val < 8 ∧ I1.val < 8 ∧ I2.val < 8 ∧ I3.val < 8 then
    ok (join (WasmSimd128.i32x4_shuffle ⟨I0.val, h.1⟩ ⟨I1.val, h.2.1⟩ ⟨I2.val, h.2.2.1⟩
      ⟨I3.val, h.2.2.2⟩ (split a) (split b)))
  else fail .panic

@[rust_fun "core::core_arch::wasm32::simd128::v128_or"]
def v128_or (a b : v128) : Result v128 := ok (join (WasmSimd128.v128_or (split a) (split b)))

@[rust_fun "core::core_arch::wasm32::simd128::v128_xor"]
def v128_xor (a b : v128) : Result v128 := ok (join (WasmSimd128.v128_xor (split a) (split b)))

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_shl"]
def i32x4_shl (a : v128) (amt : Std.U32) : Result v128 :=
  ok (join (WasmSimd128.i32x4_shl (split a) amt.bv))

@[rust_fun "core::core_arch::wasm32::simd128::u32x4_shr"]
def u32x4_shr (a : v128) (amt : Std.U32) : Result v128 :=
  ok (join (WasmSimd128.u32x4_shr (split a) amt.bv))

@[rust_fun "core::core_arch::wasm32::simd128::i32x4_add"]
def i32x4_add (a b : v128) : Result v128 := ok (join (WasmSimd128.i32x4_add (split a) (split b)))

end core.core_arch.wasm32.simd128

@[rust_fun
  "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt (_ : core.num.error.TryFromIntError)
    (f : core.fmt.Formatter) : Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (.Ok (), f)

namespace chacha20_poly1305.wasm32

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Std.Array T N) : Result (Std.Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Std.Array.from l h) else fail .panic

@[rust_fun "ct_wipe::secret::{ct_wipe::secret::Secret<@T>}::new"]
def ct_wipe.secret.Secret.new {T : Type _} (_ : ct_wipe.wipe.Wipe T) (x : T) :
    Result (ct_wipe.secret.Secret T) :=
  ok x

@[rust_fun
  "ct_wipe::secret::{core::ops::deref::Deref<ct_wipe::secret::Secret<@T>, @T>}::deref"]
def ct_wipe.secret.Secret.Insts.CoreOpsDerefDeref.deref {T : Type _} (_ : ct_wipe.wipe.Wipe T)
    (x : ct_wipe.secret.Secret T) : Result T :=
  ok x

end chacha20_poly1305.wasm32
