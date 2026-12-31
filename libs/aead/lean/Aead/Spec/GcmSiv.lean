import Aead.Spec.Aes
import Aead.Spec.Polyval

/-!
# AEAD_AES_256_GCM_SIV (RFC 8452)

Section 4's encryption and section 5's decryption with a 32-octet key-generating key, as the
pseudocode of section 4 states them: the per-nonce key derivation, POLYVAL over the padded
additional data, the padded plaintext and the length block, the tag, and AES in counter mode from
the tag with its top bit set. Section 6's limits: `P_MAX = A_MAX = 2^36` octets, and a 12-octet
nonce. The tag is kept apart from the ciphertext, which is section 4's output without its last 16
octets; section 5's bound on that output, `16 ≤ len ≤ 2^36 + 16`, is `C_MAX` on the rest.
-/

namespace Aead.Spec.GcmSiv

open Aead.Spec

/-- A block of AES and of POLYVAL: 16 octets. -/
abbrev Block := Vector UInt8 16

/-- A key-generating key, and a message-encryption key, of AES-256: 32 octets. -/
abbrev Key := Vector UInt8 (4 * Aes.aes256.Nk)

/-- A nonce: `N_MIN = N_MAX = 12` octets (section 6). -/
abbrev Nonce := Vector UInt8 12

/-- Section 6's `P_MAX`, the longest plaintext, in octets. -/
def P_MAX : Nat := 2 ^ 36

/-- Section 6's `A_MAX`, the longest additional data, in octets. -/
def A_MAX : Nat := 2 ^ 36

/-- `AES(key = K, block = B)` with a 32-octet key: FIPS 197's AES-256. -/
def aes (K : Key) (B : Block) : Block := Aes.encrypt Aes.aes256 K B

/-- Section 4's `little_endian_uint32(i) ++ nonce`. -/
def deriveInput (N : Nonce) (i : Nat) : Block :=
  Vector.ofFn fun j => if h : j.val < 4 then UInt8.ofNat (i / 256 ^ j.val) else N[j.val - 4]

/-- Section 4's `message_authentication_key`: the first 8 octets of
`AES(key_generating_key, little_endian_uint32(i) ++ nonce)` for `i = 0` and `1`. -/
def authKey (K : Key) (N : Nonce) : Block :=
  Vector.ofFn fun j => (aes K (deriveInput N (j.val / 8)))[j.val % 8]

/-- Section 4's `message_encryption_key` for a 32-octet key-generating key: the first 8 octets of
`AES(key_generating_key, little_endian_uint32(i) ++ nonce)` for `i = 2` to `5`. -/
def encKey (K : Key) (N : Nonce) : Key :=
  Vector.ofFn fun j => (aes K (deriveInput N (2 + j.val / 8)))[j.val % 8]

/-- Section 4's `length_block`: `little_endian_uint64(bytelen(additional_data) * 8) ++
little_endian_uint64(bytelen(plaintext) * 8)`. -/
def lengthBlock (A P : ByteArray) : Block :=
  Vector.ofFn fun i =>
    if i.val < 8 then UInt8.ofNat (8 * A.size / 256 ^ i.val)
    else UInt8.ofNat (8 * P.size / 256 ^ (i.val - 8))

/-- Section 4's tag:

    S_s = POLYVAL(key = message_authentication_key,
                  input = padded_ad ++ padded_plaintext ++ length_block)
    for i = 0; i < 12; i++ { S_s[i] ^= nonce[i] }
    S_s[15] &= 0x7f
    tag = AES(key = message_encryption_key, block = S_s)

`Polyval.padBlocks` is `right_pad_to_multiple_of_16_bytes` as a list of blocks. -/
def tag (H : Block) (E : Key) (N : Nonce) (A P : ByteArray) : Block :=
  let S := Polyval.polyval H (Polyval.padBlocks A ++ Polyval.padBlocks P ++ [lengthBlock A P])
  aes E (Vector.ofFn fun i =>
    if h : i.val < 12 then S[i] ^^^ N[i.val]
    else if i.val = 15 then S[i] &&& 0x7f else S[i])

/-- Section 4's initial counter block: `counter_block = tag; counter_block[15] |= 0x80`. -/
def counterStart (T : Block) : Block :=
  Vector.ofFn fun i => if i.val = 15 then T[i] ||| 0x80 else T[i]

/-- The counter block of keystream block `j` in section 4's `AES_CTR`: each block replaces the
first four octets with `little_endian_uint32(read_little_endian_uint32(block[0:4]) + 1)`, which
wraps modulo `2^32`, so block `j` holds `read_little_endian_uint32(initial[0:4]) + j mod 2^32`
there and the initial block's other 12 octets. -/
def counterBlock (ICB : Block) (j : Nat) : Block :=
  let c := (leBytesToNum (slice (toBytes ICB) 0 4) + j) % 2 ^ 32
  Vector.ofFn fun i => if i.val < 4 then UInt8.ofNat (c / 256 ^ i.val) else ICB[i]

/-- Section 4's `AES_CTR(key, initial_counter_block, in)` for the block cipher `ciph`, which is
`AES(key = key, block = ·)`: each 16-octet piece of `in`, the last one possibly shorter, XORed
with the leading octets of `ciph(block)` for its counter block. -/
def ctr (ciph : Block → Block) (ICB : Block) (X : ByteArray) : ByteArray :=
  (List.range ((X.size + 15) / 16)).foldl (fun out j =>
    out ++ xorBytes (slice X (16 * j) (16 * j + 16)) (toBytes (ciph (counterBlock ICB j))))
    ByteArray.empty

/-- Section 4's `encrypt(key_generating_key, nonce, plaintext, additional_data)`, which fails
(`none`) when `len(plaintext) > P_MAX` or `len(additional_data) > A_MAX`, as the ciphertext and
the tag that section 4 appends to it. -/
def encrypt (K : Key) (N : Nonce) (P A : ByteArray) : Option (ByteArray × Block) :=
  if P.size > P_MAX ∨ A.size > A_MAX then none
  else
    let E := encKey K N
    let T := tag (authKey K N) E N A P
    some (ctr (aes E) (counterStart T) P, T)

/-- Section 5's `decrypt(key_generating_key, nonce, ciphertext, additional_data)`, with the
ciphertext's last 16 octets given apart as `T`: fails (`none`) when the rest is longer than
`P_MAX` or `len(additional_data) > A_MAX`, or when the tag it recomputes over the plaintext
differs from `T`. -/
def decrypt (K : Key) (N : Nonce) (C A : ByteArray) (T : Block) : Option ByteArray :=
  if C.size > P_MAX ∨ A.size > A_MAX then none
  else
    let E := encKey K N
    let P := ctr (aes E) (counterStart T) C
    if tag (authKey K N) E N A P = T then some P else none

end Aead.Spec.GcmSiv
