/-
The types the Android aarch64 extraction leaves external. `check.sh` fails when the extraction
needs any other.
- aes-gcm's block ciphers and counter mode are that crate's Android extraction's
  (`AesGcm.Android.Types`): without `aes` at compile time they choose the Armv8 or the bitsliced
  engine at run time. They are bound here under the names the code uses.
- Every other name resolves, inside the namespace `anon_rpc_tor.android`, to the host extraction's
  declaration (`AnonRpcTor.TypesExternal`): POLYVAL and the other crates build the same code for
  Android as for the host.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import AesGcm.Android.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace anon_rpc_tor.android

@[reducible] def aes_gcm.block.Aes128Enc := _root_.aes_gcm.android.block.Aes128Enc
@[reducible] def aes_gcm.block.Aes128Dec := _root_.aes_gcm.android.block.Aes128Dec
@[reducible] def aes_gcm.ctr.Ctr := _root_.aes_gcm.android.ctr.Ctr

end anon_rpc_tor.android
