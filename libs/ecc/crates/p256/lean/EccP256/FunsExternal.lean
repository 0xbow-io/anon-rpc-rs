/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

Most are ecc-field's, which its own extraction (`EccField.Funs`) defines under the same names, so
the field proofs apply here unchanged:
- the `Choice` operations, `Modulus::new`, and `Fe`'s `Clone` and `Debug` come from
  `EccField.Funs` as they are;
- the `Fe` operations take a `FieldParams` instance, and this crate's extraction declares its own
  copy of that trait (`ecc_p256.ecc_field.element.FieldParams`, the same single `MODULUS`
  constant). The definitions under `ecc_p256` below pass the constant on to EccField's operation,
  and the extracted code finds them first because it lives in the `ecc_p256` namespace;
- `Choice::FALSE` is a constant that EccField's extraction evaluates and this one reads as a
  computation, so it is wrapped in `ok`.

The rest:
- the wipes overwrite a value with its wiped state (`ct_wipe::Wipe`): a `Plain` type's default
  value, every item of an array, and zero for an element of ecc-field; nothing reads a wiped
  value afterwards;
- `ecc_ecdsa`'s `der::decode_signature` and `rfc6979::Nonces` come from `EccEcdsa.Funs` as they
  are, so `ecc_ecdsa.Der.decode_signature_spec` and `ecc_ecdsa.Rfc`'s theorems apply here;
  `MAX_CANDIDATES` is a constant like `Choice::FALSE`;
- ecc-field's `dit::Guard::set` sets PSTATE.DIT with inline assembly where the CPU has it, which
  changes no value (`EccP256.TypesExternal`);
- `base_table::data::BASE_POINTS` is `src/base_table/data.rs`'s table: `EccP256.BaseTable`
  holds its coordinates as integers, generated from data.rs and compared with it by `check.sh`,
  and `limbsOf` splits each one into the four least-significant-first limbs data.rs writes. It is
  in the `ecc_p256` namespace, so a package can import ecc-p384's extraction too, which has a
  table of the same name.
-/
module
public import Aeneas
public import EccP256.Types
public import EccP256.BaseTable
public import EccEcdsa.Funs
public import EccField.Funs
public import EccField.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result

namespace ecc_p256

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_x : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let items ← a.val.mapM WipeInst.wipe
  if h : items.length = N.val then ok (Array.make N items h) else fail .panic

/-- This crate's `FieldParams` instance as EccField's: the same `MODULUS`. -/
def ecc_field.element.FieldParams.toEccField {F : Type _} {N : Std.Usize}
    (inst : ecc_field.element.FieldParams F N) : _root_.ecc_field.element.FieldParams F N :=
  { MODULUS := inst.MODULUS }

@[rust_const "ct_choice::choice::{ct_choice::choice::Choice}::FALSE"]
def ct_choice.choice.Choice.FALSE : Result _root_.ct_choice.choice.Choice :=
  ok _root_.ct_choice.choice.Choice.FALSE

@[rust_const "ecc_ecdsa::rfc6979::MAX_CANDIDATES"]
def ecc_ecdsa.rfc6979.MAX_CANDIDATES : Result Std.Usize :=
  ok _root_.ecc_ecdsa.rfc6979.MAX_CANDIDATES

section
variable {F : Type _} {N : Std.Usize} (inst : ecc_field.element.FieldParams F N)

@[rust_const "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::ZERO"]
def ecc_field.element.Fe.ZERO : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.ZERO inst.toEccField

@[rust_const "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::ONE"]
def ecc_field.element.Fe.ONE : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.ONE inst.toEccField

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::from_canonical_const"]
def ecc_field.element.Fe.from_canonical_const (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.from_canonical_const inst.toEccField a

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::from_canonical"]
def ecc_field.element.Fe.from_canonical (a : Array Std.U64 N) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.element.Fe.from_canonical inst.toEccField a

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::to_canonical"]
def ecc_field.element.Fe.to_canonical (x : _root_.ecc_field.element.Fe F N) :
    Result (Array Std.U64 N) :=
  _root_.ecc_field.element.Fe.to_canonical inst.toEccField x

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::from_be_bytes"]
def ecc_field.element.Fe.from_be_bytes (bytes : Slice Std.U8) :
    Result (_root_.ecc_field.element.Fe F N × _root_.ct_choice.choice.Choice) :=
  _root_.ecc_field.element.Fe.from_be_bytes inst.toEccField bytes

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::write_be_bytes"]
def ecc_field.element.Fe.write_be_bytes (x : _root_.ecc_field.element.Fe F N)
    (out : Slice Std.U8) : Result (Slice Std.U8) :=
  _root_.ecc_field.element.Fe.write_be_bytes inst.toEccField x out

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::add"]
def ecc_field.element.Fe.add (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.add inst.toEccField x y

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::sub"]
def ecc_field.element.Fe.sub (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.sub inst.toEccField x y

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::double"]
def ecc_field.element.Fe.double (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.double inst.toEccField x

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::neg"]
def ecc_field.element.Fe.neg (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.neg inst.toEccField x

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::mul"]
def ecc_field.element.Fe.mul (x y : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.mul inst.toEccField x y

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::square"]
def ecc_field.element.Fe.square (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.square inst.toEccField x

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::is_zero"]
def ecc_field.element.Fe.is_zero (x : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.element.Fe.is_zero inst.toEccField x

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::ct_eq"]
def ecc_field.element.Fe.ct_eq (x y : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.element.Fe.ct_eq inst.toEccField x y

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::eq_vartime"]
def ecc_field.element.Fe.eq_vartime (x y : _root_.ecc_field.element.Fe F N) : Result Bool :=
  _root_.ecc_field.element.Fe.eq_vartime inst.toEccField x y

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::is_odd"]
def ecc_field.element.Fe.is_odd (x : _root_.ecc_field.element.Fe F N) :
    Result _root_.ct_choice.choice.Choice :=
  _root_.ecc_field.element.Fe.is_odd inst.toEccField x

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::pow_vartime"]
def ecc_field.element.Fe.pow_vartime (x : _root_.ecc_field.element.Fe F N)
    (exponent : Array Std.U64 N) : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.pow_vartime inst.toEccField x exponent

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::invert"]
def ecc_field.element.Fe.invert (x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.invert inst.toEccField x

@[rust_fun "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::select"]
def ecc_field.element.Fe.select (a b : _root_.ecc_field.element.Fe F N)
    (condition : _root_.ct_choice.choice.Choice) : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.select inst.toEccField a b condition

@[rust_fun "ecc_field::wipe::{ecc_field::element::Fe<@F, @N>}::wipe"]
def ecc_field.wipe.Fe.wipe (_x : _root_.ecc_field.element.Fe F N) :
    Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.ZERO inst.toEccField

end

@[rust_fun "ecc_field::dit::dit_state::{ecc_field::dit::dit_state::Guard}::set"]
def ecc_field.dit.dit_state.Guard.set : Result ecc_field.dit.dit_state.Guard :=
  ok ()

/-- The four 64-bit limbs of `v` below `2^256`, least significant first. -/
def _root_.EccP256.BaseTable.limbsOf (v : Nat) : Array Std.U64 4#usize :=
  Array.make 4#usize (List.ofFn fun (k : Fin 4) => (⟨BitVec.ofNat 64 (v >>> (64 * k.val))⟩ : Std.U64))

@[rust_const "ecc_p256::base_table::data::BASE_POINTS"]
def base_table.data.BASE_POINTS :
    Result (Array (Array (Array (Array Std.U64 4#usize) 2#usize) 8#usize) 33#usize) :=
  ok (Array.make 33#usize (List.ofFn fun (i : Fin 33) =>
    Array.make 8#usize (List.ofFn fun (j : Fin 8) =>
      let e := (EccP256.BaseTable.basePoints[i.val]!)[j.val]!
      Array.make 2#usize [EccP256.BaseTable.limbsOf e.1, EccP256.BaseTable.limbsOf e.2])))

end ecc_p256
