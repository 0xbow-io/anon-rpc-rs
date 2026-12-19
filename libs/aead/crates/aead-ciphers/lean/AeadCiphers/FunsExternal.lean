/-
The items the extraction reaches and Aeneas's library does not define, written by hand.
`check.sh` fails when the extraction needs any other.

- `u64::wrapping_neg` is as Rust documents it: `2^64 - x` modulo `2^64`.
- ct-choice's `barrier::hide` returns its argument through an assembly barrier or a volatile
  read, which only hides the value from the optimizer, as `libs/ct/lean` models it, and
  `barrier::hide_in_register` returns it through `hide` or directly.
- ct-wipe's wipes write each element's default value with volatile stores and a fence, which keep
  the stores in the compiled code: `Plain` values become their default, and slices wipe every
  element.
- `?` on an `Option` goes on with the value of `Some` and returns `None` on `None`.
-/
module
public import Aeneas
public import AeadCiphers.Types
@[expose] public section
set_option linter.dupNamespace false
open Aeneas Aeneas.Std Result

-- In this crate's namespace, because the extractions of sha2-hmac and keccak-kmac define some of
-- the same names and tls-client-floor's package imports all three.
namespace aead_ciphers

@[rust_fun "core::num::{u64}::wrapping_neg"]
def core.num.U64.wrapping_neg (x : Std.U64) : Result Std.U64 := ok ⟨-x.bv⟩

@[rust_fun "ct_choice::barrier::hide"]
def ct_choice.barrier.hide (x : Std.U64) : Result Std.U64 := ok x

@[rust_fun "ct_choice::barrier::hide_in_register"]
def ct_choice.barrier.hide_in_register (x : Std.U64) : Result Std.U64 := ok x

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T]>}::wipe"]
def Slice.Insts.Ct_wipeWipeWipe.wipe {T : Type _} (WipeInst : ct_wipe.wipe.Wipe T)
    (s : Slice T) : Result (Slice T) := do
  let l ← s.val.mapM WipeInst.wipe
  if h : l.length ≤ Usize.max then ok (Slice.from l h) else fail .panic

/-- `?` on an `Option` goes on with the value of `Some` and returns `None`. -/
@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | none => ok (.Break none)
  | some x => ok (.Continue x)

@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _) :
    Option Never → Result (Option T)
  | _ => ok none

end aead_ciphers
