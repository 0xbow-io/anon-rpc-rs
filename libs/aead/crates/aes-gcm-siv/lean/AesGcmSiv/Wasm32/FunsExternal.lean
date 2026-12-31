/-
The functions the wasm32 extraction leaves external, written by hand. `check.sh` fails when
the extraction needs any other.

- `Aes256Enc`'s and `Uhf`'s functions are aes-gcm's wasm32 extraction's.
- The constants have no `#[cfg]`: the definitions below pass on the host extractions' values.
- ct-wipe's wipes write each element's default value, as `AesGcmSiv.FunsExternal` defines them.
  They are written again because each extraction has its own `Wipe` and `Plain` traits.
-/
module
public import Aeneas
public import AesGcmSiv.Wasm32.Types
public import AeadCiphers.Funs
public import AesGcm.Funs
public import AesGcm.Wasm32.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace aes_gcm_siv.wasm32

@[rust_const "aes_gcm::block::BLOCK_LEN"]
def aes_gcm.block.BLOCK_LEN : Result Std.Usize := ok _root_.aes_gcm.block.BLOCK_LEN

@[rust_const "aes_gcm::block::AES256_KEY_LEN"]
def aes_gcm.block.AES256_KEY_LEN : Result Std.Usize := ok _root_.aes_gcm.block.AES256_KEY_LEN

@[rust_const "aead_ciphers::TAG_BYTES"]
def aead_ciphers.TAG_BYTES : Result Std.Usize := ok _root_.aead_ciphers.TAG_BYTES

@[reducible] def aes_gcm.block.Aes256Enc.new := @_root_.aes_gcm.wasm32.block.Aes256Enc.new

@[reducible] def aes_gcm.block.Aes256Enc.encrypt := @_root_.aes_gcm.wasm32.block.Aes256Enc.encrypt

@[reducible] def aes_gcm.block.Aes256Enc.siv_ctr := @_root_.aes_gcm.wasm32.block.Aes256Enc.siv_ctr

@[reducible] def aes_gcm.block.Aes256Enc.is_accelerated :=
  @_root_.aes_gcm.wasm32.block.Aes256Enc.is_accelerated

@[reducible] def aes_gcm.polyval.Uhf.new := @_root_.aes_gcm.wasm32.polyval.Uhf.new

@[reducible] def aes_gcm.polyval.Uhf.hash_segments :=
  @_root_.aes_gcm.wasm32.polyval.Uhf.hash_segments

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

end aes_gcm_siv.wasm32
