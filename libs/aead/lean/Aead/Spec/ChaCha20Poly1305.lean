import Aead.Spec.ChaCha20
import Aead.Spec.Poly1305

/-!
# AEAD_CHACHA20_POLY1305 (RFC 8439 sections 2.6 and 2.8)

The one-time Poly1305 key comes from ChaCha20 block 0 (section 2.6); the plaintext is encrypted
from block 1, and Poly1305 authenticates the padded AAD, the padded ciphertext and both lengths
(section 2.8). Decryption returns `none` when the computed tag differs from the received one.
-/

namespace Aead.Spec.ChaCha20Poly1305

open Aead.Spec

/-- Section 2.6.1's `poly1305_key_gen(key, nonce)`: `block[0..31]` of ChaCha20 block 0, "the
first 256 bits of the serialized state" (section 2.6). -/
def poly1305KeyGen (key : Vector UInt8 32) (nonce : Vector UInt8 12) : Vector UInt8 32 :=
  let b := ChaCha20.block key 0 nonce
  Vector.ofFn fun i => b[i.val]

/-- Section 2.8.1's `pad16(x)`: no octets when `len(x) % 16 = 0`, else `16 - len(x) % 16` zero
octets. -/
def pad16 (x : ByteArray) : ByteArray :=
  if x.size % 16 = 0 then ByteArray.empty else zeros (16 - x.size % 16)

/-- Section 2.8.1's `mac_data`: `aad | pad16(aad) | ciphertext | pad16(ciphertext) |
num_to_8_le_bytes(aad.length) | num_to_8_le_bytes(ciphertext.length)`. -/
def macData (aad ciphertext : ByteArray) : ByteArray :=
  aad ++ pad16 aad ++ ciphertext ++ pad16 ciphertext ++ numToLeBytes aad.size 8 ++
    numToLeBytes ciphertext.size 8

/-- Section 2.8.1: `nonce = constant | iv`, the 32-bit fixed-common part followed by the 64-bit
IV. -/
def nonceOf (constant : Vector UInt8 4) (iv : Vector UInt8 8) : Vector UInt8 12 :=
  constant ++ iv

/-- Section 2.8's `P_MAX`: 274,877,906,880 octets, `(2^32 - 1)` blocks of 64. -/
def pMax : Nat := 274877906880

/-- Section 2.8's `A_MAX`: `2^64 - 1` octets. -/
def aMax : Nat := 2 ^ 64 - 1

/-- Section 2.8.1's `chacha20_aead_encrypt`: the ciphertext and the 16-octet tag, or `none` for a
plaintext longer than `P_MAX` or AAD longer than `A_MAX` (section 2.8's parameter list). -/
def encrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad plaintext : ByteArray) :
    Option (ByteArray × Vector UInt8 16) := do
  if pMax < plaintext.size ∨ aMax < aad.size then none
  let otk := poly1305KeyGen key nonce
  let ciphertext ← ChaCha20.encrypt key 1 nonce plaintext
  pure (ciphertext, Poly1305.mac (macData aad ciphertext) otk)

/-- Section 2.8's decryption: Poly1305 runs on the AAD and the ciphertext; "the calculated tag is
bitwise compared to the received tag" and the plaintext, the ciphertext decrypted with ChaCha20
from block 1, is returned only when they match. `none` for a mismatch, and for a ciphertext longer
than `P_MAX` (section 2.8's `C_MAX` less the tag) or AAD longer than `A_MAX`. -/
def decrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad ciphertext : ByteArray)
    (tag : Vector UInt8 16) : Option ByteArray := do
  if pMax < ciphertext.size ∨ aMax < aad.size then none
  let otk := poly1305KeyGen key nonce
  if Poly1305.mac (macData aad ciphertext) otk ≠ tag then none
  ChaCha20.encrypt key 1 nonce ciphertext

end Aead.Spec.ChaCha20Poly1305
