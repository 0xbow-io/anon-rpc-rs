import Aead.Spec.ChaCha20Poly1305
import Aead.Spec.Gcm

/-!
# The AEAD interface (RFC 5116 sections 2 and 4) and its three TLS 1.3 instances

RFC 5116 section 2 states authenticated encryption and decryption on octet strings: a key `K`, a
nonce `N`, associated data `A`, and a plaintext `P` or ciphertext `C`, where `C` carries the tag.
An input outside the algorithm's admissible lengths "MUST return an error code" (section 2.1),
and decryption returns FAIL when the ciphertext is not authentic (section 2.2); both are `none`.

TLS 1.3 uses AEAD_AES_128_GCM and AEAD_AES_256_GCM (RFC 5116 sections 5.1 and 5.2) and
AEAD_CHACHA20_POLY1305 (RFC 8439 section 2.8), each with a 12-octet nonce and a 16-octet tag.
-/

namespace Aead.Spec.Rfc5116

open Aead.Spec

/-- An AEAD algorithm with its section 4 parameters: `K_LEN`, `N_MIN`, `N_MAX`, `P_MAX`, `A_MAX`
(`C_MAX` is `P_MAX` plus the tag length for these algorithms), its tag length, and its two
operations on octet strings. -/
structure Algorithm where
  kLen : Nat
  nMin : Nat
  nMax : Nat
  pMax : Nat
  aMax : Nat
  tagLen : Nat
  /-- Section 2.1's authenticated encryption, before the length checks of `encrypt`. -/
  sealCore : (K N A P : ByteArray) → Option ByteArray
  /-- Section 2.2's authenticated decryption, before the length checks of `decrypt`. -/
  openCore : (K N A C : ByteArray) → Option ByteArray

/-- Section 2.1's `C = encrypt(K, N, A, P)`, or `none` (the error code) when an input length is
outside the algorithm's parameters (section 4). -/
def Algorithm.encrypt (alg : Algorithm) (K N A P : ByteArray) : Option ByteArray :=
  if K.size ≠ alg.kLen ∨ N.size < alg.nMin ∨ alg.nMax < N.size ∨ alg.pMax < P.size ∨
    alg.aMax < A.size then none
  else alg.sealCore K N A P

/-- Section 2.2's `P = decrypt(K, N, A, C)`, or `none` for FAIL: an inauthentic ciphertext or an
input length outside the parameters (`C` shorter than the tag, or longer than `C_MAX`). -/
def Algorithm.decrypt (alg : Algorithm) (K N A C : ByteArray) : Option ByteArray :=
  if K.size ≠ alg.kLen ∨ N.size < alg.nMin ∨ alg.nMax < N.size ∨ C.size < alg.tagLen ∨
    alg.pMax + alg.tagLen < C.size ∨ alg.aMax < A.size then none
  else alg.openCore K N A C

/-- RFC 8439 section 2.8's AEAD_CHACHA20_POLY1305 as an RFC 5116 algorithm: `K_LEN` 32,
`N_MIN = N_MAX = 12`, `P_MAX` 274,877,906,880, `A_MAX` `2^64 - 1`, and "the concatenation of"
the ciphertext and the 128-bit tag as the output. -/
def chacha20Poly1305 : Algorithm where
  kLen := 32
  nMin := 12
  nMax := 12
  pMax := ChaCha20Poly1305.pMax
  aMax := ChaCha20Poly1305.aMax
  tagLen := 16
  sealCore K N A P := do
    let (C, T) ← ChaCha20Poly1305.encrypt (← toVector? K 32) (← toVector? N 12) A P
    pure (C ++ toBytes T)
  openCore K N A C := do
    let T ← toVector? (slice C (C.size - 16) C.size) 16
    ChaCha20Poly1305.decrypt (← toVector? K 32) (← toVector? N 12) A (slice C 0 (C.size - 16)) T

/-- Sections 5.1 and 5.2's GCM with a 16-octet tag, "formed by appending the authentication tag
provided as an output to the GCM encryption operation to the ciphertext". -/
def gcm (v : Aes.Variant) : Algorithm where
  kLen := 4 * v.Nk
  nMin := 12
  nMax := 12
  pMax := 2 ^ 36 - 31
  aMax := 2 ^ 61 - 1
  tagLen := 16
  sealCore K N A P := do
    let (C, T) ← Gcm.encrypt (Gcm.aesCiph v (← toVector? K (4 * v.Nk))) 128 N P A
    pure (C ++ T)
  openCore K N A C := do
    let ciph := Gcm.aesCiph v (← toVector? K (4 * v.Nk))
    Gcm.decrypt ciph 128 N (slice C 0 (C.size - 16)) A (slice C (C.size - 16) C.size)

/-- Section 5.1's AEAD_AES_128_GCM: AES-128, `K_LEN` 16, `P_MAX = 2^36 - 31`,
`A_MAX = 2^61 - 1`, `N_MIN = N_MAX = 12`, a 16-octet tag. SP 800-38D section 5.2.1.1's bound,
`2^39 - 256` bits, is `2^36 - 32` octets, one fewer than this `P_MAX`; GCM-AE refuses the extra
octet, so the tighter bound holds. -/
def aes128Gcm : Algorithm := gcm Aes.aes128

/-- Section 5.2's AEAD_AES_256_GCM: as AEAD_AES_128_GCM with AES-256 and `K_LEN` 32. -/
def aes256Gcm : Algorithm := gcm Aes.aes256

end Aead.Spec.Rfc5116
