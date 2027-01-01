/-
The types the extraction leaves external are aes-gcm's, under the same names: inside the namespace
`aes_gcm_siv`, `aes_gcm.block.Aes256Enc` and `aes_gcm.polyval.Uhf` resolve to aes-gcm's extraction,
so its proofs apply to this crate's values unchanged. aead-ciphers' error comes from its extraction
too, and `check.sh` drops its second declaration from Types.lean.
-/
module
public import Aeneas
public import AeadCiphers.Types
public import AesGcm.Types
