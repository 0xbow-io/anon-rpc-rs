/-
The types the wasm32 extraction leaves external are aes-gcm's for the same target.

- `aes_gcm.block.Aes256Enc` names aes-gcm's wasm32 extraction's, `aes_gcm.wasm32.block.Aes256Enc`.
- `aes_gcm.polyval.Uhf` names the wasm32 extraction's, `aes_gcm.wasm32.polyval.Uhf`.
-/
module
public import Aeneas
public import AeadCiphers.Types
public import AesGcm.Types
public import AesGcm.Wasm32.Types
@[expose] public section
set_option linter.dupNamespace false

namespace aes_gcm_siv.wasm32

@[reducible] def aes_gcm.block.Aes256Enc := _root_.aes_gcm.wasm32.block.Aes256Enc

@[reducible] def aes_gcm.polyval.Uhf := _root_.aes_gcm.wasm32.polyval.Uhf

end aes_gcm_siv.wasm32
