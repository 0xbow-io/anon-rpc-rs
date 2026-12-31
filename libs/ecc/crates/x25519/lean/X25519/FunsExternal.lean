/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

Most are ecc-25519's and ecc-field's, which their own extractions (`Ecc25519.Funs`,
`EccField.Funs`) define under the same names, so the names resolve to them and their proofs apply
here unchanged. The rest:
- ecc-25519's `FieldElement::ONE` and `FieldElement::ZERO` are that extraction's constants. Aeneas
  reads an opaque constant through `Result`, so each is wrapped in `ok` here;
- `core::hint::black_box` at a `&mut T`, as `swap_words` calls it, returns the borrow it was
  given, so the value comes back unchanged. The extraction models the returned `&mut T` as the
  value and its backward function;
- ct-choice's `barrier::hide` returns its argument: an empty inline-assembly block that only
  hides the value from the optimizer;
- the wipes overwrite a value with its wiped state (`ct_wipe::Wipe`): a `Plain` type's default
  value, or every item of an array; nothing reads a wiped value afterwards;
- ecc-field's `dit::Guard::set` sets PSTATE.DIT with inline assembly where the CPU has it, which
  changes no value (`X25519.TypesExternal`);
- `Fe::mul` takes a `FieldParams` instance, and this crate's extraction declares its own copy of
  that trait, as ecc-25519's does, so `Fe.mul` here passes the same `MODULUS` on to EccField's;
- `Fe::wipe` overwrites a scalar with zero, its wiped state.
-/
module
public import Aeneas
public import X25519.Types
public import Ecc25519.Funs
public import Ecc25519.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace x25519

def ecc_25519.field.radix51.FieldElement.ONE : Result _root_.ecc_25519.field.FieldElement :=
  ok _root_.ecc_25519.field.radix51.FieldElement.ONE

def ecc_25519.field.radix51.FieldElement.ZERO : Result _root_.ecc_25519.field.FieldElement :=
  ok _root_.ecc_25519.field.radix51.FieldElement.ZERO

@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} (x : T) : Result (T × (T → T)) :=
  ok (x, id)

@[rust_fun "ct_choice::barrier::hide"]
def ct_choice.barrier.hide (x : Std.U64) : Result Std.U64 :=
  ok x

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_x : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let items ← a.val.mapM WipeInst.wipe
  if h : items.length = N.val then ok (Array.make N items h) else fail .panic

@[rust_fun "ecc_field::dit::dit_state::{ecc_field::dit::dit_state::Guard}::set"]
def ecc_field.dit.dit_state.Guard.set : Result ecc_field.dit.dit_state.Guard :=
  ok ()

/-- This crate's `FieldParams` instance as EccField's: the same `MODULUS`. -/
def ecc_field.element.FieldParams.toEccField {F : Type _} {N : Std.Usize}
    (inst : ecc_field.element.FieldParams F N) : _root_.ecc_field.element.FieldParams F N :=
  { MODULUS := inst.MODULUS }

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::mul"]
def ecc_field.element.Fe.mul {F : Type _} {N : Std.Usize}
    (inst : ecc_field.element.FieldParams F N) (a b : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.mul inst.toEccField a b

@[rust_fun "ecc_field::wipe::{ecc_field::element::Fe<@F, @N>}::wipe"]
def ecc_field.wipe.Fe.wipe {F : Type _} {N : Std.Usize}
    (inst : ecc_field.element.FieldParams F N) (_x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.ZERO inst.toEccField

end x25519
