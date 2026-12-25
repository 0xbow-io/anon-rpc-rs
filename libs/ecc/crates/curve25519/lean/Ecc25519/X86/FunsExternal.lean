/-
The functions the x86_64 extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

Its names resolve, inside the namespace `ecc_25519.x86`, to the host extraction's definitions
(`Ecc25519.FunsExternal`, which says why each is what it is), since both extractions share the
traits those definitions take (`X86_HOST_TYPES` in `check.sh`). The rest are x86_64's own:
- ecc-field's functions are the ones its own x86_64 extraction defines (`EccField.X86.Funs`),
  bound here as the host's are. `carry_over_x86` fails when the extraction reaches a host
  function that has an x86_64 counterpart, so none is missing;
- ecc-field's `dit::no_dit::Guard::set` is the WebAssembly extraction's
  (`Ecc25519.Wasm32.FunsExternal`): x86_64 has no DIT either, so it compiles the same guard.
-/
module
public import Aeneas
public import Ecc25519.X86.Types
public import Ecc25519.FunsExternal
public import Ecc25519.Wasm32.FunsExternal
public import EccField.X86.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_25519.x86

@[reducible] def ecc_field.modulus.Modulus.new := @_root_.ecc_field.x86.modulus.Modulus.new

@[reducible] def ecc_field.modulus.Modulus4.invert := @_root_.ecc_field.x86.modulus.Modulus4.invert

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

def ecc_field.element.Fe.from_canonical (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.x86.element.Fe.from_canonical inst.toEccField a

def ecc_field.element.Fe.from_montgomery_form (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.x86.element.Fe.from_montgomery_form inst.toEccField a

def ecc_field.element.Fe.to_canonical (x : _root_.ecc_field.element.Fe F N) :
    Result (Array Std.U64 N) :=
  _root_.ecc_field.x86.element.Fe.to_canonical inst.toEccField x

end

end ecc_25519.x86
