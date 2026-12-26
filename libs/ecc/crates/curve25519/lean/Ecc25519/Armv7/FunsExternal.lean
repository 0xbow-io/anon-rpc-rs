/-
The functions the 32-bit ARM extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

Its names resolve, inside the namespace `ecc_25519.armv7`, to the host extraction's definitions
(`Ecc25519.FunsExternal`, which says why each is what it is), since both extractions share the
traits those definitions take (`Armv7_HOST_TYPES` in `check.sh`). The rest are armv7's own:
- ecc-field's functions are the ones its own 32-bit ARM extraction defines (`EccField.Armv7.Funs`),
  bound here as the host's are. `carry_over_armv7` fails when the extraction reaches a host
  function that has a 32-bit ARM counterpart, so none is missing;
- ecc-field's `dit::no_dit::Guard::set` and `u32::wrapping_neg` are the WebAssembly extraction's
  (`Ecc25519.Wasm32.FunsExternal`): a target without DIT compiles the same guard.
-/
module
public import Aeneas
public import Ecc25519.Armv7.Types
public import Ecc25519.FunsExternal
public import Ecc25519.Wasm32.FunsExternal
public import EccField.Armv7.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_25519.armv7

@[reducible] def ecc_field.modulus.Modulus.new := @_root_.ecc_field.armv7.modulus.Modulus.new

@[reducible] def ecc_field.modulus.Modulus4.invert := @_root_.ecc_field.armv7.modulus.Modulus4.invert

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

def ecc_field.element.Fe.from_canonical (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.armv7.element.Fe.from_canonical inst.toEccField a

def ecc_field.element.Fe.from_montgomery_form (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.armv7.element.Fe.from_montgomery_form inst.toEccField a

def ecc_field.element.Fe.to_canonical (x : _root_.ecc_field.element.Fe F N) :
    Result (Array Std.U64 N) :=
  _root_.ecc_field.armv7.element.Fe.to_canonical inst.toEccField x

end

end ecc_25519.armv7
