/-
The functions the WebAssembly extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

Its names resolve, inside the namespace `ecc_25519.wasm32`, to the host extraction's definitions
(`Ecc25519.FunsExternal`, which says why each is what it is), since both extractions share the
traits those definitions take (`Wasm32_HOST_TYPES` in `check.sh`). The rest are wasm32's own:
- ecc-field's functions are the ones its own WebAssembly extraction defines
  (`EccField.Wasm32.Funs`), bound here as the host's are. `carry_over` fails when the extraction
  reaches a host function that has a WebAssembly counterpart, so none is missing;
- ecc-field's `dit::no_dit::Guard::set`, the DIT guard on a target without DIT, does nothing;
- `u32::wrapping_neg` is `0 − x` modulo `2^32`, as ecc-field defines `u64::wrapping_neg`.
-/
module
public import Aeneas
public import Ecc25519.Wasm32.Types
public import Ecc25519.FunsExternal
public import EccField.Wasm32.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

@[rust_fun "ecc_field::dit::no_dit::{ecc_field::dit::no_dit::Guard}::set"]
def ecc_field.dit.no_dit.Guard.set : Result ecc_field.dit.no_dit.Guard :=
  ok ()

@[rust_fun "core::num::{u32}::wrapping_neg"]
def core.num.U32.wrapping_neg (x : Std.U32) : Result Std.U32 :=
  ok (core.num.U32.wrapping_sub 0#u32 x)

namespace ecc_25519.wasm32

@[reducible] def ecc_field.modulus.Modulus.new := @_root_.ecc_field.wasm32.modulus.Modulus.new

@[reducible] def ecc_field.modulus.Modulus4.invert := @_root_.ecc_field.wasm32.modulus.Modulus4.invert

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

def ecc_field.element.Fe.from_canonical (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.wasm32.element.Fe.from_canonical inst.toEccField a

def ecc_field.element.Fe.from_montgomery_form (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.wasm32.element.Fe.from_montgomery_form inst.toEccField a

def ecc_field.element.Fe.to_canonical (x : _root_.ecc_field.element.Fe F N) :
    Result (Array Std.U64 N) :=
  _root_.ecc_field.wasm32.element.Fe.to_canonical inst.toEccField x

end

end ecc_25519.wasm32
