import Aead.Spec.ChaCha20Poly1305

/-!
# XChaCha20 and AEAD_XChaCha20_Poly1305 (draft-irtf-cfrg-xchacha-03), optional

Not used by TLS 1.3. HChaCha20 derives a subkey from the key and the first 16 octets of a 24-octet
nonce (section 2.2); XChaCha20 and AEAD_XChaCha20_Poly1305 run RFC 8439's ChaCha20 and
AEAD_CHACHA20_POLY1305 with that subkey and the nonce's last 8 octets prefixed by 4 zero octets
(section 2.3).
-/

namespace Aead.Spec.XChaCha20

open Aead.Spec

/-- Section 2.2: the HChaCha20 state, ChaCha20's (RFC 8439 section 2.3) with the block counter and
nonce words replaced by the four little-endian words of the 128-bit nonce. -/
def hInitState (key : Vector UInt8 32) (nonce : Vector UInt8 16) : ChaCha20.State :=
  let k := toBytes key
  let n := toBytes nonce
  Vector.ofFn fun i =>
    if h : i.val < 4 then ChaCha20.constants[i.val]
    else if i.val < 12 then le32At k (4 * (i.val - 4))
    else le32At n (4 * (i.val - 12))

/-- Section 2.2's HChaCha20: after the 20 ChaCha rounds (with no final addition), "the first 128
bits and last 128 bits of the ChaCha state (both little-endian) are concatenated" into the 256-bit
subkey. -/
def hchacha20 (key : Vector UInt8 32) (nonce : Vector UInt8 16) : Vector UInt8 32 :=
  let s := ChaCha20.rounds (hInitState key nonce)
  Vector.ofFn fun i =>
    let w := if i.val < 16 then s[i.val / 4]! else s[12 + (i.val - 16) / 4]!
    (w >>> (8 * (i.val % 4)).toUInt32).toUInt8

/-- Section 2.3 step 1: the subkey from the key and the first 16 octets of the 24-octet nonce. -/
def subkey (key : Vector UInt8 32) (nonce : Vector UInt8 24) : Vector UInt8 32 :=
  hchacha20 key (Vector.ofFn fun i => nonce[i.val])

/-- Section 2.3 step 2: the remaining 8 octets of the nonce "prefixed by 4 NUL bytes". -/
def chachaNonce (nonce : Vector UInt8 24) : Vector UInt8 12 :=
  Vector.ofFn fun i => if i.val < 4 then 0 else nonce[i.val + 12]

/-- Section 2.3.1's XChaCha20 encryption with an initial block counter. -/
def encrypt (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 24)
    (plaintext : ByteArray) : Option ByteArray :=
  ChaCha20.encrypt (subkey key nonce) counter (chachaNonce nonce) plaintext

/-- Section 2.3: AEAD_XChaCha20_Poly1305 encryption, AEAD_CHACHA20_POLY1305 with the subkey and
the shortened nonce. -/
def aeadEncrypt (key : Vector UInt8 32) (nonce : Vector UInt8 24) (aad plaintext : ByteArray) :
    Option (ByteArray × Vector UInt8 16) :=
  ChaCha20Poly1305.encrypt (subkey key nonce) (chachaNonce nonce) aad plaintext

/-- Section 2.3: AEAD_XChaCha20_Poly1305 decryption; `none` on a tag mismatch. -/
def aeadDecrypt (key : Vector UInt8 32) (nonce : Vector UInt8 24) (aad ciphertext : ByteArray)
    (tag : Vector UInt8 16) : Option ByteArray :=
  ChaCha20Poly1305.decrypt (subkey key nonce) (chachaNonce nonce) aad ciphertext tag

end Aead.Spec.XChaCha20
