/-
The types the Wasm32 extraction leaves external. `check.sh` fails when the extraction needs any
other.
- aes-gcm's block ciphers, counter mode and POLYVAL, and ecc-25519's `EdwardsPoint`, are those
  crates' Wasm32 extractions', bound here under the names the code uses.
- ecc-field's DIT guard on a target without DIT is the unit type, as the host's is.
- Every other name resolves, inside the namespace `anon_rpc_tor.wasm32`, to the host extraction's
  declaration (`AnonRpcTor.TypesExternal`): the other crates' Wasm32 extractions share the host's
  types.
-/
module
public import Aeneas
public import AnonRpcTor.Types
public import AesGcm.Wasm32.Types
public import Ecc25519.Wasm32.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace anon_rpc_tor.wasm32

@[reducible] def aes_gcm.block.Aes128Dec := _root_.aes_gcm.wasm32.block.Aes128Dec
@[reducible] def aes_gcm.block.Aes128Enc := _root_.aes_gcm.wasm32.block.Aes128Enc
@[reducible] def aes_gcm.ctr.Ctr := _root_.aes_gcm.wasm32.ctr.Ctr
@[reducible] def aes_gcm.polyval.Uhf := _root_.aes_gcm.wasm32.polyval.Uhf
@[reducible] def ecc_25519.edwards.EdwardsPoint := _root_.ecc_25519.wasm32.edwards.EdwardsPoint

@[rust_type "ecc_field::dit::no_dit::Guard"]
def ecc_field.dit.no_dit.Guard : Type := Unit

end anon_rpc_tor.wasm32
