/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

Most are ecc-25519's, ecc-field's and sha2-hmac's, which their own extractions (`Ecc25519.Funs`,
`EccField.Funs`, `Sha2Hmac.Funs`) define under the same names, so the names resolve to them and
their proofs apply here unchanged. The rest:
- the `Fe` operations take a `FieldParams` instance, and this crate's extraction declares its own
  copy of that trait (`ed25519.ecc_field.element.FieldParams`, the same single `MODULUS`
  constant). The definitions under `ed25519` below pass the constant on to EccField's operation,
  and the extracted code finds them first because it lives in the `ed25519` namespace;
- ct-choice's comparisons take this extraction's copy of `CtEq` the same way;
- the wipes overwrite a value with its wiped state (`ct_wipe::Wipe`): a `Plain` type's default
  value, every item of an array, and zero for an element of ecc-field; nothing reads a wiped
  value afterwards;
- ecc-field's `dit::Guard::set` sets PSTATE.DIT with inline assembly where the CPU has it, which
  changes no value (`Ed25519.TypesExternal`).
-/
module
public import Aeneas
public import Ed25519.Types
public import Ecc25519.Funs
public import Ecc25519.FunsExternal
public import Sha2Hmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace ed25519

/-- This crate's `FieldParams` instance as EccField's: the same `MODULUS`. -/
def ecc_field.element.FieldParams.toEccField {F : Type _} {N : Std.Usize}
    (inst : ecc_field.element.FieldParams F N) : _root_.ecc_field.element.FieldParams F N :=
  { MODULUS := inst.MODULUS }

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

@[rust_const "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::ZERO"]
def ecc_field.element.Fe.ZERO : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.ZERO inst.toEccField

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::add"]
def ecc_field.element.Fe.add (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.add inst.toEccField x y

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::mul"]
def ecc_field.element.Fe.mul (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.mul inst.toEccField x y

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::ct_eq"]
def ecc_field.element.Fe.ct_eq (x y : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.element.Fe.ct_eq inst.toEccField x y

@[rust_fun "ecc_field::wipe::{ecc_field::element::Fe<@F, @N>}::wipe"]
def ecc_field.wipe.Fe.wipe (_x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.ZERO inst.toEccField

end

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_x : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let items ← a.val.mapM WipeInst.wipe
  if h : items.length = N.val then ok (Array.make N items h) else fail .panic

/-- This extraction's copy of ct-choice's `CtEq` as ct-choice's own (`Ct.Types`), with the trait's
provided `ct_eq` and `ct_ne`. -/
def ct_choice.traits.CtEq.toCt {T : Type _} (inst : ct_choice.traits.CtEq T) :
    _root_.ct_choice.traits.CtEq T where
  ct_difference := inst.ct_difference
  ct_eq a b := inst.ct_difference a b >>= _root_.ct_choice.choice.Choice.from_zero
  ct_ne a b := inst.ct_difference a b >>= _root_.ct_choice.choice.Choice.from_nonzero

-- ct-choice's comparison of octet strings, as its own extraction defines it (`Ct.Funs`), so
-- `ct_choice.array_ct_difference_spec` applies.
@[reducible] def U8.Insts.Ct_choiceTraitsCtEq.ct_difference :=
  @_root_.ct_choice.U8.Insts.Ct_choiceTraitsCtEq.ct_difference

def Array.Insts.Ct_choiceTraitsCtEq.ct_difference {T : Type _} {N : Std.Usize}
    (inst : ct_choice.traits.CtEq T) (a b : Array T N) : Result Std.U64 :=
  _root_.ct_choice.Array.Insts.Ct_choiceTraitsCtEq.ct_difference inst.toCt a b

@[rust_fun "ecc_field::dit::dit_state::{ecc_field::dit::dit_state::Guard}::set"]
def ecc_field.dit.dit_state.Guard.set : Result ecc_field.dit.dit_state.Guard :=
  ok ()

end ed25519
