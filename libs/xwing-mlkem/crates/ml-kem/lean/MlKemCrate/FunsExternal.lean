/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- ct-choice's `Choice::from_zero` comes from its extraction (`Ct.Funs`) under the same name. The
  `CtSelect` operations take this crate's copy of the trait, so the definitions under
  `ml_kem` below are ct-choice's (`src/traits.rs`) on that copy, and the extracted code finds
  them first because it lives in the `ml_kem` namespace. `barrier::hide` returns its
  argument, and `Ct.FunsExternal` defines it.
- ct-wipe's `Wipe` writes `T::default()` over a `Plain` value (`src/wipe.rs`) and over each element
  of an array.
- `Proofs/External.lean` proves the ct-choice and ct-wipe definitions here equal to those crates'
  extractions (`Ct.Funs`, `CtWipe.Funs`) under the premises their proofs take.
- keccak-kmac's hashes and sponges come from its extraction (`KeccakKmac.Funs`). `Domain::SHAKE`
  and `SHAKE128_RATE` are constants that keccak-kmac's extraction evaluates and this one reads as
  computations, so they are wrapped in `ok`.
- `<[T]>::as_chunks` is sha2-hmac's definition (`Sha2Hmac.FunsExternal`), the one every package
  that imports this extraction with sha2-hmac's or ecc-25519's shares.
- `core` functions are Rust's documented behaviour: `From<u8> for i16` zero-extends,
  `panic_bounds_check` panics, and `last_chunk` takes a slice's last elements.
-/
module
public import Aeneas
public import MlKemCrate.Types
public import Ct.Funs
public import Ct.FunsExternal
public import KeccakKmac.Funs
public import Sha2Hmac.FunsExternal
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! ### core -/

@[rust_fun "core::convert::{core::convert::From<i16, u8>}::from"]
def I16.Insts.CoreConvertFromU8.from (x : Std.U8) : Result Std.I16 :=
  ok ⟨x.bv.zeroExtend 16⟩

def core.panicking.panic_bounds_check (_ _ : Std.Usize) : Result Never := fail .panic

/-- The last `N` elements, when the slice has that many. -/
def core.slice.Slice.last_chunk {T : Type _} (N : Std.Usize) (s : Slice T) :
    Result (Option (Array T N)) :=
  if h : (s.val.drop (s.val.length - N.val)).length = N.val then ok (some (Array.from _ h))
  else ok none

/-! ### ct-choice -/

@[rust_fun "ct_choice::traits::{ct_choice::traits::CtSelect<u8>}::ct_select"]
def U8.Insts.Ct_choiceTraitsCtSelect.ct_select (a b : Std.U8) (c : ct_choice.choice.Choice) :
    Result Std.U8 :=
  ct_choice.U8.Insts.Ct_choiceTraitsCtSelect.ct_select a b c

namespace ml_kem

@[trait_default, rust_fun "ct_choice::traits::CtSelect::ct_assign"]
def ct_choice.traits.CtSelect.ct_assign.default {Self : Type _}
    (CtSelectInst : ct_choice.traits.CtSelect Self) (self other : Self)
    (condition : _root_.ct_choice.choice.Choice) : Result Self :=
  CtSelectInst.ct_select self other condition

@[rust_fun "ct_choice::traits::{ct_choice::traits::CtSelect<[@T; @N]>}::ct_select"]
def Array.Insts.Ct_choiceTraitsCtSelect.ct_select {T : Type _} {N : Std.Usize}
    (CtSelectInst : ct_choice.traits.CtSelect T) (a b : Array T N)
    (c : _root_.ct_choice.choice.Choice) : Result (Array T N) := do
  let l ← (List.zip a.val b.val).mapM fun (x, y) => CtSelectInst.ct_select x y c
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

end ml_kem

/-! ### ct-wipe -/

namespace ml_kem

/-- In this crate's namespace, as ct-wipe's extraction declares the same name. -/
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ml_kem.ct_wipe.wipe.Plain T)
    (_ : T) : Result T :=
  PlainInst.coredefaultDefaultInst.default

end ml_kem

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ml_kem.ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

/-! ### keccak-kmac -/

namespace ml_kem

@[rust_const "keccak_kmac::sponge::{keccak_kmac::sponge::Domain}::SHAKE"]
def keccak_kmac.sponge.Domain.SHAKE : Result _root_.keccak_kmac.sponge.Domain :=
  ok _root_.keccak_kmac.sponge.Domain.SHAKE

@[rust_const "keccak_kmac::fips202::SHAKE128_RATE"]
def keccak_kmac.fips202.SHAKE128_RATE : Result Std.Usize :=
  ok _root_.keccak_kmac.fips202.SHAKE128_RATE

end ml_kem
