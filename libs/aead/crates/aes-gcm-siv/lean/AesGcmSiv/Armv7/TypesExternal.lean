/-
The types the 32-bit Arm extraction leaves external are aes-gcm's for the same target.

- `aes_gcm.block.Aes256Enc` names aes-gcm's 32-bit Arm extraction's, `aes_gcm.armv7.block.Aes256Enc`.
- `aes_gcm.polyval.Uhf` names the armv7 extraction's, `aes_gcm.armv7.polyval.Uhf`.
-/
module
public import Aeneas
public import AeadCiphers.Types
public import AesGcm.Types
public import AesGcm.Armv7.Types
@[expose] public section
set_option linter.dupNamespace false

namespace aes_gcm_siv.armv7

@[reducible] def aes_gcm.block.Aes256Enc := _root_.aes_gcm.armv7.block.Aes256Enc

@[reducible] def aes_gcm.polyval.Uhf := _root_.aes_gcm.armv7.polyval.Uhf

end aes_gcm_siv.armv7
