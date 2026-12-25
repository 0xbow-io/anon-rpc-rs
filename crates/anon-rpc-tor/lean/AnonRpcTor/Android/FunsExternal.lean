/-
The functions the Android aarch64 extraction leaves external, written by hand. `check.sh` fails
when the extraction needs any other.
- aes-gcm's block ciphers and counter mode are that crate's Android extraction's
  (`AesGcm.Android.Funs`), bound here under the names the code uses.
- Every other name has no `#[cfg]` that Android meets differently, so it resolves, inside the
  namespace `anon_rpc_tor.android`, to the host's definition (`AnonRpcTor.FunsExternal`).
-/
module
public import Aeneas
public import AnonRpcTor.Android.Types
public import AnonRpcTor.FunsExternal
public import AesGcm.Android.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace anon_rpc_tor.android

@[reducible] def aes_gcm.block.Aes128Dec.decrypt := @_root_.aes_gcm.android.block.Aes128Dec.decrypt
@[reducible] def aes_gcm.block.Aes128Dec.new := @_root_.aes_gcm.android.block.Aes128Dec.new
@[reducible] def aes_gcm.block.Aes128Enc.encrypt := @_root_.aes_gcm.android.block.Aes128Enc.encrypt
@[reducible] def aes_gcm.block.Aes128Enc.new := @_root_.aes_gcm.android.block.Aes128Enc.new
@[reducible] def aes_gcm.ctr.Ctr.apply := @_root_.aes_gcm.android.ctr.Ctr.apply
@[reducible] def aes_gcm.ctr.Ctr.restart := @_root_.aes_gcm.android.ctr.Ctr.restart
@[reducible] def aes_gcm.ctr.Ctr11.new := @_root_.aes_gcm.android.ctr.Ctr11.new
@[reducible] def aes_gcm.ctr.Ctr15.new := @_root_.aes_gcm.android.ctr.Ctr15.new

end anon_rpc_tor.android
