/-
The types the i686 extraction leaves external are aes-gcm's for the same target.

- `aes_gcm.block.Aes256Enc` names aes-gcm's i686 extraction's, `aes_gcm.i686.block.Aes256Enc`.
- `aes_gcm.polyval.Uhf` names the i686 extraction's, `aes_gcm.i686.polyval.Uhf`.
-/
module
public import Aeneas
public import AeadCiphers.Types
public import AesGcm.Types
public import AesGcm.I686.Types
@[expose] public section
set_option linter.dupNamespace false

namespace aes_gcm_siv.i686

@[reducible] def aes_gcm.block.Aes256Enc := _root_.aes_gcm.i686.block.Aes256Enc

@[reducible] def aes_gcm.polyval.Uhf := _root_.aes_gcm.i686.polyval.Uhf

end aes_gcm_siv.i686
