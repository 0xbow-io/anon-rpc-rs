/-
The functions the extraction leaves external, written by hand. `check.sh` fails when the
extraction needs any other.

- aes-gcm's and aead-ciphers' functions come from their extractions under the same names. Where
  the other extraction evaluates a constant, the definition below passes it on.
- ct-wipe's `Wipe` writes `T::default()` over a `Plain` value (`src/wipe.rs`) and over each element
  of an array or a slice.
-/
module
public import Aeneas
public import AesGcmSiv.Types
public import AeadCiphers.Funs
public import AesGcm.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace aes_gcm_siv

@[rust_const "aes_gcm::block::BLOCK_LEN"]
def aes_gcm.block.BLOCK_LEN : Result Std.Usize := ok _root_.aes_gcm.block.BLOCK_LEN

@[rust_const "aes_gcm::block::AES256_KEY_LEN"]
def aes_gcm.block.AES256_KEY_LEN : Result Std.Usize := ok _root_.aes_gcm.block.AES256_KEY_LEN

@[rust_const "aead_ciphers::TAG_BYTES"]
def aead_ciphers.TAG_BYTES : Result Std.Usize := ok _root_.aead_ciphers.TAG_BYTES

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<@T>}::wipe"]
def ct_wipe.wipe.Wipe.Blanket.wipe {T : Type _} (PlainInst : ct_wipe.wipe.Plain T) (_ : T) :
    Result T :=
  PlainInst.coredefaultDefaultInst.default

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T; @N]>}::wipe"]
def Array.Insts.Ct_wipeWipeWipe.wipe {T : Type _} {N : Std.Usize}
    (WipeInst : ct_wipe.wipe.Wipe T) (a : Array T N) : Result (Array T N) := do
  let l ← a.val.mapM WipeInst.wipe
  if h : l.length = N.val then ok (Array.from l h) else fail .panic

@[rust_fun "ct_wipe::wipe::{ct_wipe::wipe::Wipe<[@T]>}::wipe"]
def Slice.Insts.Ct_wipeWipeWipe.wipe {T : Type _} (WipeInst : ct_wipe.wipe.Wipe T)
    (s : Slice T) : Result (Slice T) := do
  let l ← s.val.mapM WipeInst.wipe
  if h : l.length ≤ Usize.max then ok (Slice.from l h) else fail .panic

end aes_gcm_siv
