/-
The types the Android aarch64 extraction leaves external are aes-gcm's for the same target.

- `aes_gcm.block.Aes256Enc` names aes-gcm's Android aarch64 extraction's, `aes_gcm.android.block.Aes256Enc`.
- `aes_gcm.polyval.Uhf` is the host extraction's, which this target runs too: aes-gcm's
  Android extraction has no POLYVAL of its own, so inside the namespace the name resolves there.
-/
module
public import Aeneas
public import AeadCiphers.Types
public import AesGcm.Types
public import AesGcm.Android.Types
@[expose] public section
set_option linter.dupNamespace false

namespace aes_gcm_siv.android

@[reducible] def aes_gcm.block.Aes256Enc := _root_.aes_gcm.android.block.Aes256Enc

end aes_gcm_siv.android
