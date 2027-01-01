/-
The functions the WebAssembly extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

ecc-field's `Fe::mul`, and the zero `Fe::wipe` leaves, are that crate's own extraction's for the
target, bound as the host's are. ecc-25519's are that crate's WebAssembly extraction's (`Ecc25519.Wasm32.Funs`), bound here under
the names the code uses, with `FieldElement::ONE` and `FieldElement::ZERO` wrapped in `ok` as the
host's are. `carry_over` fails when the extraction reaches a host function that has a WebAssembly
counterpart, so none is missing. ecc-field's `dit::no_dit::Guard::set` does nothing on a target
without DIT. Every other name, the wipes, the barrier and ct-choice's `Choice` operations among
them, resolves, inside the namespace `x25519.wasm32`, to the host's definition
(`X25519.FunsExternal`), since both extractions share the traits those definitions take
(`Wasm32_HOST_TYPES` in `check.sh`).
-/
module
public import Aeneas
public import X25519.Wasm32.Types
public import X25519.FunsExternal
public import Ecc25519.Wasm32.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace x25519.wasm32

def ecc_25519.field.radix25.FieldElement.ONE : Result _root_.ecc_25519.wasm32.field.FieldElement :=
  ok _root_.ecc_25519.wasm32.field.radix25.FieldElement.ONE

def ecc_25519.field.radix25.FieldElement.ZERO : Result _root_.ecc_25519.wasm32.field.FieldElement :=
  ok _root_.ecc_25519.wasm32.field.radix25.FieldElement.ZERO

@[reducible] def ecc_25519.edwards.EdwardsPoint.mul_base := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.mul_base
@[reducible] def ecc_25519.edwards.EdwardsPoint.to_montgomery := @_root_.ecc_25519.wasm32.edwards.EdwardsPoint.to_montgomery
@[reducible] def ecc_25519.field.FieldElement.Insts.CoreCloneClone.clone := @_root_.ecc_25519.wasm32.field.FieldElement.Insts.CoreCloneClone.clone
@[reducible] def ecc_25519.field.FieldElement.Insts.CoreDefaultDefault.default := @_root_.ecc_25519.wasm32.field.FieldElement.Insts.CoreDefaultDefault.default
@[reducible] def ecc_25519.field.FieldElement.add_for_mul := @_root_.ecc_25519.wasm32.field.FieldElement.add_for_mul
@[reducible] def ecc_25519.field.FieldElement.invert := @_root_.ecc_25519.wasm32.field.FieldElement.invert
@[reducible] def ecc_25519.field.FieldElement.is_zero := @_root_.ecc_25519.wasm32.field.FieldElement.is_zero
@[reducible] def ecc_25519.field.FieldElement.sub_for_mul := @_root_.ecc_25519.wasm32.field.FieldElement.sub_for_mul
@[reducible] def ecc_25519.field.Sum.mul_a24 := @_root_.ecc_25519.wasm32.field.Sum.mul_a24
@[reducible] def ecc_25519.field.Sum.mul_sum := @_root_.ecc_25519.wasm32.field.Sum.mul_sum
@[reducible] def ecc_25519.field.Sum.square := @_root_.ecc_25519.wasm32.field.Sum.square
@[reducible] def ecc_25519.field.radix25.FieldElement.from_bytes := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.from_bytes
@[reducible] def ecc_25519.field.radix25.FieldElement.mul := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.mul
@[reducible] def ecc_25519.field.radix25.FieldElement.select := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.select
@[reducible] def ecc_25519.field.radix25.FieldElement.swap := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.swap
@[reducible] def ecc_25519.field.radix25.FieldElement.to_bytes := @_root_.ecc_25519.wasm32.field.radix25.FieldElement.to_bytes
@[reducible] def ecc_25519.wipe.EdwardsPoint.wipe := @_root_.ecc_25519.wasm32.wipe.EdwardsPoint.wipe
@[reducible] def ecc_25519.wipe.FieldElement.wipe := @_root_.ecc_25519.wasm32.wipe.FieldElement.wipe
@[reducible] def ecc_25519.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS := @_root_.ecc_25519.wasm32.scalar.Order.Insts.Ecc_fieldElementFieldParams4.MODULUS
@[reducible] def ecc_25519.scalar.from_bytes_reduced := @_root_.ecc_25519.wasm32.scalar.from_bytes_reduced
@[reducible] def ecc_25519.scalar.from_canonical_bytes := @_root_.ecc_25519.wasm32.scalar.from_canonical_bytes
@[reducible] def ecc_25519.scalar.to_bytes := @_root_.ecc_25519.wasm32.scalar.to_bytes

@[rust_fun "ecc_field::dit::no_dit::{ecc_field::dit::no_dit::Guard}::set"]
def ecc_field.dit.no_dit.Guard.set : Result ecc_field.dit.no_dit.Guard :=
  ok ()

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

def ecc_field.element.Fe.mul (a b : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.wasm32.element.Fe.mul inst.toEccField a b

def ecc_field.wipe.Fe.wipe (_x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.wasm32.element.Fe.ZERO inst.toEccField

end

end x25519.wasm32
