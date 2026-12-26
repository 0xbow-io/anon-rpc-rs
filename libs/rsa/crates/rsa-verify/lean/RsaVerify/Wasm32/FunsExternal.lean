/-
The functions the wasm32 `simd128` extraction leaves external, bound to the other crates' builds for
the target. `check.sh` fails when the extraction needs any other. ecc-field's `wide::pow_vartime`
and its constant are its own wasm32 extraction's, which has no `simd128` code
(`EccField.Wasm32.Funs`), and sha2-hmac's hashers are that crate's wasm32 `simd128` build
(`Sha2Hmac.Simd128.Funs`).
-/
module
public import Aeneas
public import RsaVerify.Wasm32.Types
public import RsaVerify.FunsExternal
public import EccField.Wasm32.Funs
public import Sha2Hmac.Simd128.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace rsa_verify.wasm32

def ecc_field.public.MAX_PUBLIC_LIMBS : Result Std.Usize :=
  ok _root_.ecc_field.wasm32.public.MAX_PUBLIC_LIMBS

@[reducible] def ecc_field.wide.pow_vartime := @_root_.ecc_field.wasm32.wide.pow_vartime

@[reducible] def sha2_hmac.sha256.Sha224.new := @_root_.sha2_hmac.simd128.sha256.Sha224.new

@[reducible] def sha2_hmac.sha256.Sha224.update := @_root_.sha2_hmac.simd128.sha256.Sha224.update

@[reducible] def sha2_hmac.sha256.Sha224.finalize :=
  @_root_.sha2_hmac.simd128.sha256.Sha224.finalize

@[reducible] def sha2_hmac.sha256.Sha256.new := @_root_.sha2_hmac.simd128.sha256.Sha256.new

@[reducible] def sha2_hmac.sha256.Sha256.update := @_root_.sha2_hmac.simd128.sha256.Sha256.update

@[reducible] def sha2_hmac.sha256.Sha256.finalize :=
  @_root_.sha2_hmac.simd128.sha256.Sha256.finalize

@[reducible] def sha2_hmac.sha512.Sha384.new := @_root_.sha2_hmac.simd128.sha512.Sha384.new

@[reducible] def sha2_hmac.sha512.Sha384.update := @_root_.sha2_hmac.simd128.sha512.Sha384.update

@[reducible] def sha2_hmac.sha512.Sha384.finalize :=
  @_root_.sha2_hmac.simd128.sha512.Sha384.finalize

@[reducible] def sha2_hmac.sha512.Sha512.new := @_root_.sha2_hmac.simd128.sha512.Sha512.new

@[reducible] def sha2_hmac.sha512.Sha512.update := @_root_.sha2_hmac.simd128.sha512.Sha512.update

@[reducible] def sha2_hmac.sha512.Sha512.finalize :=
  @_root_.sha2_hmac.simd128.sha512.Sha512.finalize

@[reducible] def sha2_hmac.sha512.Sha512_224.new := @_root_.sha2_hmac.simd128.sha512.Sha512_224.new

@[reducible] def sha2_hmac.sha512.Sha512_224.update :=
  @_root_.sha2_hmac.simd128.sha512.Sha512_224.update

@[reducible] def sha2_hmac.sha512.Sha512_224.finalize :=
  @_root_.sha2_hmac.simd128.sha512.Sha512_224.finalize

@[reducible] def sha2_hmac.sha512.Sha512_256.new := @_root_.sha2_hmac.simd128.sha512.Sha512_256.new

@[reducible] def sha2_hmac.sha512.Sha512_256.update :=
  @_root_.sha2_hmac.simd128.sha512.Sha512_256.update

@[reducible] def sha2_hmac.sha512.Sha512_256.finalize :=
  @_root_.sha2_hmac.simd128.sha512.Sha512_256.finalize

end rsa_verify.wasm32
