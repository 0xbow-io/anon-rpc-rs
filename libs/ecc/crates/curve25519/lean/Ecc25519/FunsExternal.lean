/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

Most are ecc-field's, which its own extraction (`EccField.Funs`) defines under the same names, so
its proofs apply here unchanged:
- the `Choice` operations, `Modulus::new`, `Modulus::<4>::invert` and `u64::wrapping_neg` come
  from that extraction as they are;
- the `Fe` operations take a `FieldParams` instance, and this crate's extraction declares its own
  copy of that trait (`ecc_25519.ecc_field.element.FieldParams`, the same single `MODULUS`
  constant). The definitions under `ecc_25519` below pass the constant on to EccField's
  operation, and the extracted code finds them first because it lives in the `ecc_25519`
  namespace.

The rest:
- `i8::unsigned_abs` is the magnitude as a `u8`, which holds all of them, `128` included;
- ct-choice's `barrier::hide` returns its argument: an empty inline-assembly block that only
  hides the value from the optimizer, as ecc-field's own barrier is;
- the wipes overwrite a value with its wiped state (`ct_wipe::Wipe`): a `Plain` type's default
  value, every item of an array, and zero for an element of ecc-field; nothing reads a wiped
  value afterwards;
- ecc-field's `dit::Guard::set` sets PSTATE.DIT with inline assembly where the CPU has it, which
  changes no value (`Ecc25519.TypesExternal`);
- `base_table::data`'s `BASE_POINTS` and `ODD_POINTS` are `src/base_table/data.rs`'s tables:
  `Ecc25519.BaseTable` holds their coordinates as integers, generated from data.rs and compared
  with it by `check.sh`, and `limbsOf` splits each one into the four least-significant-first
  limbs data.rs writes.
-/
module
public import Aeneas
public import Ecc25519.Types
public import Ecc25519.BaseTable
public import EccField.Funs
public import EccField.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace ecc_25519

/-- This crate's `FieldParams` instance as EccField's: the same `MODULUS`. -/
def ecc_field.element.FieldParams.toEccField {F : Type _} {N : Std.Usize}
    (inst : ecc_field.element.FieldParams F N) : _root_.ecc_field.element.FieldParams F N :=
  { MODULUS := inst.MODULUS }

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::from_canonical"]
def ecc_field.element.Fe.from_canonical (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.element.Fe.from_canonical inst.toEccField a

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::from_montgomery_form"]
def ecc_field.element.Fe.from_montgomery_form (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.element.Fe.from_montgomery_form inst.toEccField a

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::to_canonical"]
def ecc_field.element.Fe.to_canonical (x : _root_.ecc_field.element.Fe F N) :
    Result (Array Std.U64 N) :=
  _root_.ecc_field.element.Fe.to_canonical inst.toEccField x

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

end ecc_25519

@[rust_fun "core::num::{i8}::unsigned_abs"]
def core.num.I8.unsigned_abs (x : Std.I8) : Result Std.U8 :=
  ok ⟨BitVec.ofNat 8 x.val.natAbs⟩

-- In this crate's namespace, as the field operations above, so that a package importing this
-- extraction beside ct-choice's or ecc-p384's, which define the same names, compiles.
namespace ecc_25519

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

@[rust_fun "ct_choice::barrier::hide"]
def ct_choice.barrier.hide (x : Std.U64) : Result Std.U64 :=
  ok x

@[rust_fun "ecc_field::dit::dit_state::{ecc_field::dit::dit_state::Guard}::set"]
def ecc_field.dit.dit_state.Guard.set : Result ecc_field.dit.dit_state.Guard :=
  ok ()

end ecc_25519

/-- The four 64-bit limbs of `v` below `2^256`, least significant first. -/
def Ecc25519.BaseTable.limbsOf (v : Nat) : Array Std.U64 4#usize :=
  Array.make 4#usize (List.ofFn fun (k : Fin 4) => (⟨BitVec.ofNat 64 (v >>> (64 * k.val))⟩ : Std.U64))
    (by rw [List.length_ofFn]; rfl)

/-- An entry `(x, y)` as data.rs writes it: two coordinates of four limbs. -/
def Ecc25519.BaseTable.pointOf (e : Nat × Nat) : Array (Array Std.U64 4#usize) 2#usize :=
  Array.make 2#usize [Ecc25519.BaseTable.limbsOf e.1, Ecc25519.BaseTable.limbsOf e.2] rfl

@[rust_const "ecc_25519::base_table::data::BASE_POINTS"]
def ecc_25519.base_table.data.BASE_POINTS :
    Result (Array (Array (Array (Array Std.U64 4#usize) 2#usize) 16#usize) 52#usize) :=
  ok (Array.make 52#usize (List.ofFn fun (i : Fin 52) =>
    Array.make 16#usize (List.ofFn fun (j : Fin 16) =>
      Ecc25519.BaseTable.pointOf ((Ecc25519.BaseTable.basePoints[i.val]!)[j.val]!))
      (by rw [List.length_ofFn]; rfl))
    (by rw [List.length_ofFn]; rfl))

@[rust_const "ecc_25519::base_table::data::ODD_POINTS"]
def ecc_25519.base_table.data.ODD_POINTS :
    Result (Array (Array (Array Std.U64 4#usize) 2#usize) 64#usize) :=
  ok (Array.make 64#usize (List.ofFn fun (j : Fin 64) =>
    Ecc25519.BaseTable.pointOf (Ecc25519.BaseTable.oddPoints[j.val]!))
    (by rw [List.length_ofFn]; rfl))
