/-
The functions the WebAssembly extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

ecc-25519's and ecc-field's are their own WebAssembly extractions' (`Ecc25519.Wasm32.Funs`,
`EccField.Wasm32.Funs`), bound here under the names the code uses, the `Fe` operations as the
host's are. `carry_over` fails when the extraction reaches a host function that has a WebAssembly
counterpart, so none is missing. SHA-512 is sha2-hmac's as wasm32 without `simd128` compiles it
(`Sha2Hmac.Wasm32.Funs`), and ecc-field's `dit::no_dit::Guard::set` does nothing on a target
without DIT. Every other name, the wipes and ct-choice's operations among them, resolves, inside
the namespace `ed25519.wasm32`, to the host's definition (`Ed25519.FunsExternal`), since both
extractions share the traits those definitions take (`Wasm32_HOST_TYPES` in `check.sh`).
-/
module
public import Aeneas
public import Ed25519.Wasm32.Types
public import Ed25519.FunsExternal
public import Ecc25519.Wasm32.Funs
public import EccField.Wasm32.Funs
public import Sha2Hmac.Wasm32.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace ed25519.wasm32

@[reducible] def ecc_25519.edwards.EdwardsPoint.Insts.CoreCloneClone.clone := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.Insts.CoreCloneClone.clone
@[reducible] def ecc_25519.edwards.EdwardsPoint.add := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.add
@[reducible] def ecc_25519.edwards.EdwardsPoint.compress := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.compress
@[reducible] def ecc_25519.edwards.EdwardsPoint.ct_eq := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.ct_eq
@[reducible] def ecc_25519.edwards.EdwardsPoint.decompress := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.decompress
@[reducible] def ecc_25519.edwards.EdwardsPoint.is_small_order := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.is_small_order
@[reducible] def ecc_25519.edwards.EdwardsPoint.mul := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.mul
@[reducible] def ecc_25519.edwards.EdwardsPoint.mul_base := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.mul_base
@[reducible] def ecc_25519.edwards.EdwardsPoint.mul_base_double_vartime := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.mul_base_double_vartime
@[reducible] def ecc_25519.edwards.EdwardsPoint.neg := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.neg
@[reducible] def ecc_25519.edwards.EdwardsPoint.sub := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.sub
@[reducible] def ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS := @_root_.ecc_25519.wasm32.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
@[reducible] def ecc_25519.scalar.from_bytes_reduced := @_root_.ecc_25519.wasm32.scalar.from_bytes_reduced
@[reducible] def ecc_25519.scalar.from_canonical_bytes := @_root_.ecc_25519.wasm32.scalar.from_canonical_bytes
@[reducible] def ecc_25519.scalar.from_wide_bytes := @_root_.ecc_25519.wasm32.scalar.from_wide_bytes
@[reducible] def ecc_25519.scalar.reduce_wide_bytes := @_root_.ecc_25519.wasm32.scalar.reduce_wide_bytes
@[reducible] def ecc_25519.scalar.to_bytes := @_root_.ecc_25519.wasm32.scalar.to_bytes
@[reducible] def ecc_25519.wipe.EdwardsPoint.wipe := @_root_.ecc_25519.wasm32.wipe.EdwardsPoint.wipe

@[reducible] def ecc_field.element.Fe.Insts.CoreCloneClone.clone := @_root_.ecc_field.wasm32.element.Fe.Insts.CoreCloneClone.clone

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

def ecc_field.element.Fe.ZERO : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.wasm32.element.Fe.ZERO inst.toEccField

def ecc_field.element.Fe.add (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.wasm32.element.Fe.add inst.toEccField x y

def ecc_field.element.Fe.mul (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.wasm32.element.Fe.mul inst.toEccField x y

def ecc_field.element.Fe.ct_eq (x y : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.wasm32.element.Fe.ct_eq inst.toEccField x y

def ecc_field.wipe.Fe.wipe (_x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.wasm32.element.Fe.ZERO inst.toEccField

end

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::new"]
def sha2_hmac.sha512.Sha512.new : Result _root_.sha2_hmac.sha512.Sha512 :=
  _root_.sha2_hmac.wasm32.sha512.Sha512.new

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::update"]
def sha2_hmac.sha512.Sha512.update (hasher : _root_.sha2_hmac.sha512.Sha512)
    (data : Slice Std.U8) : Result _root_.sha2_hmac.sha512.Sha512 :=
  _root_.sha2_hmac.wasm32.sha512.Sha512.update hasher data

@[rust_fun "sha2_hmac::sha512::{sha2_hmac::sha512::Sha512}::finalize"]
def sha2_hmac.sha512.Sha512.finalize (hasher : _root_.sha2_hmac.sha512.Sha512) :
    Result (Array Std.U8 64#usize) :=
  _root_.sha2_hmac.wasm32.sha512.Sha512.finalize hasher

@[rust_fun "ecc_field::dit::no_dit::{ecc_field::dit::no_dit::Guard}::set"]
def ecc_field.dit.no_dit.Guard.set : Result ecc_field.dit.no_dit.Guard :=
  ok ()

end ed25519.wasm32
