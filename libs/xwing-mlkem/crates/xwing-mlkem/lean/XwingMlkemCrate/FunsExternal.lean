/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- ml-kem's keys and shared secret come from its extraction (`MlKemCrate.Funs`) under the same
  names. `SEED_LEN` is a constant that extraction evaluates and this one reads as a computation, so
  it is wrapped in `ok`. `panic_bounds_check` and `<[T]>::as_chunks` come from the same import.
- ct-wipe's `Wipe` writes `T::default()` over a `Plain` value (`src/wipe.rs`) and over each element
  of an array; `barrier` is an empty inline-assembly block, which changes no value. Both take this
  crate's copy of the traits, so they live in the `xwing_mlkem` namespace, where the extracted code
  finds them before ml-kem's.
- keccak-kmac's hashes and x25519's `x25519` and `x25519_base` come from those crates'
  extractions (`KeccakKmac.Funs`, `X25519.Funs`).
- ecc-p384's `hybrid` functions come from its extraction (`EccP384.Funs`). `NSEED` is a constant
  that extraction evaluates and this one reads as a computation, so it is wrapped in `ok`, and the
  scalar field's `ZERO` passes this crate's `FieldParams` copy on as ecc-p384 does.
- `core` functions are Rust's documented behaviour: `Result::is_err` tests the variant, and the
  slice adapters split a slice by length.
-/
module
public import Aeneas
public import XwingMlkemCrate.Types
public import MlKemCrate.Funs
public import EccP384.Funs
public import EccP384.FunsExternal
public import X25519.Funs
public import KeccakKmac.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! ### core -/

def core.result.Result.is_err {T : Type _} {E : Type _} :
    core.result.Result T E → Result Bool
  | .Ok _ => ok false
  | .Err _ => ok true

/-- The first `N` elements, when the slice has that many. -/
def core.slice.Slice.first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : (s.val.take N.val).length = N.val then ok (some (Array.from _ h)) else ok none

/-- The first `N` elements and the rest, when the slice has `N`. -/
def core.slice.Slice.split_first_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option ((Array T N) × (Slice T))) :=
  if h : (s.val.take N.val).length = N.val then
    ok (some (Array.from _ h, Slice.from (s.val.drop N.val) (by
      have := s.property; simp only [List.length_drop]; omega)))
  else ok none

/-! ### ct-wipe -/

def ct_wipe.barrier.barrier {T : Type _} (_ : T) : Result Unit := ok ()

namespace xwing_mlkem

def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : xwing_mlkem.ct_wipe.wipe.Plain T)
    (_ : T) : Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : xwing_mlkem.ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-! ### ml-kem -/

@[rust_const "ml_kem::mlkem::SEED_LEN"]
def ml_kem.mlkem.SEED_LEN : Result Std.Usize := ok _root_.ml_kem.mlkem.SEED_LEN

/-! ### ecc-p384 -/

@[rust_const "ecc_p384::hybrid::NSEED"]
def ecc_p384.hybrid.NSEED : Result Std.Usize := ok _root_.ecc_p384.hybrid.NSEED

@[rust_const "ecc_field::element::{ecc_field::element::Fe<@F, @N>}::ZERO"]
def ecc_field.element.Fe.ZERO {F : Type _} {N : Std.Usize}
    (inst : ecc_field.element.FieldParams F N) : Result (_root_.ecc_field.element.Fe F N) :=
  _root_.ecc_field.element.Fe.ZERO { MODULUS := inst.MODULUS }

end xwing_mlkem

def ecc_p384.Error.Insts.CoreFmtDebug.fmt (_ : ecc_p384.Error) (f : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  ok (.Ok (), f)
