/-
The types the x86_64 extraction leaves external are aes-gcm's for the same target.

- `aes_gcm.block.Aes256Enc` names aes-gcm's x86_64 extraction's, `aes_gcm.x86.block.Aes256Enc`.
- `aes_gcm.polyval.Uhf` names the x86 extraction's, `aes_gcm.x86.polyval.Uhf`.
-/
module
public import Aeneas
public import AeadCiphers.Types
public import AesGcm.Types
public import AesGcm.X86.Types
@[expose] public section
set_option linter.dupNamespace false

namespace aes_gcm_siv.x86

@[reducible] def aes_gcm.block.Aes256Enc := _root_.aes_gcm.x86.block.Aes256Enc

@[reducible] def aes_gcm.polyval.Uhf := _root_.aes_gcm.x86.polyval.Uhf

end aes_gcm_siv.x86
