import Sha2.Spec.Bytes

/-!
# HMAC (RFC 2104 section 2 and FIPS 198-1 section 4)

HMAC is defined over any iterated hash function `H` with input block size `B` and output size `L`
bytes (FIPS 198-1 section 2.3, RFC 2104 section 2). `HashFunction` packages the three, and the
six FIPS 180-4 hashes are its instances. Keys and data are byte strings, as in RFC 2104; FIPS
198-1 allows a bit-string text, which no consumer here needs.
-/

namespace Sha2.Spec

/-- An iterated hash function for HMAC, HKDF and MGF1: its input block size `B` in bytes, its
output size `L` in bytes (FIPS 198-1 section 2.3; RFC 5869's `HashLen` and RFC 8017's `hLen`), and
the function. -/
structure HashFunction where
  B : Nat
  L : Nat
  hash : ByteArray → ByteArray

namespace HashFunction

/-- SHA-224: `B = 64` (512-bit blocks, FIPS 180-4 section 5.2.1), `L = 28`. -/
def sha224 : HashFunction := ⟨64, 28, Bytes.sha224⟩

/-- SHA-256: `B = 64`, `L = 32`. -/
def sha256 : HashFunction := ⟨64, 32, Bytes.sha256⟩

/-- SHA-384: `B = 128` (1024-bit blocks, FIPS 180-4 section 5.2.2), `L = 48`. -/
def sha384 : HashFunction := ⟨128, 48, Bytes.sha384⟩

/-- SHA-512: `B = 128`, `L = 64`. -/
def sha512 : HashFunction := ⟨128, 64, Bytes.sha512⟩

/-- SHA-512/224: `B = 128`, `L = 28`. -/
def sha512_224 : HashFunction := ⟨128, 28, Bytes.sha512_224⟩

/-- SHA-512/256: `B = 128`, `L = 32`. -/
def sha512_256 : HashFunction := ⟨128, 32, Bytes.sha512_256⟩

end HashFunction

/-- `n` zero bytes. -/
def zeroBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The byte `x` repeated `n` times. -/
def repeatByte (x : UInt8) (n : Nat) : ByteArray := ⟨Array.replicate n x⟩

/-- The bytewise exclusive-or of two byte strings of the same length. -/
def xorBytes (a b : ByteArray) : ByteArray := ⟨Array.zipWith (· ^^^ ·) a.data b.data⟩

/-- `K_0`, the key after FIPS 198-1 Table 1 steps 1 to 3 (RFC 2104 section 2, step (1) and the
rule for keys longer than `B`). Step 1: if `|K| = B`, `K_0 = K`. Step 2: if `|K| > B`,
`K_0 = H(K) || 00…00`, `B - L` zero bytes appended. Step 3: if `|K| < B`, `K` with `B - |K|` zero
bytes appended. -/
def hmacKey (H : HashFunction) (K : ByteArray) : ByteArray :=
  if K.size = H.B then K
  else if K.size > H.B then H.hash K ++ zeroBytes (H.B - H.L)
  else K ++ zeroBytes (H.B - K.size)

/-- `HMAC(K, text) = H((K_0 ⊕ opad) || H((K_0 ⊕ ipad) || text))` (FIPS 198-1 section 4; RFC 2104
section 2), with `ipad` the byte `0x36` and `opad` the byte `0x5c` repeated `B` times (FIPS 198-1
section 2.3). Table 1: steps 1 to 3 are `hmacKey`; step 4, `K_0 ⊕ ipad`; step 5, append `text`;
step 6, apply `H`; step 7, `K_0 ⊕ opad`; step 8, append step 6's result to step 7's; step 9, apply
`H`. RFC 2104's steps (1) to (7) are the same computation. The output is `L` bytes. -/
def hmac (H : HashFunction) (K text : ByteArray) : ByteArray :=
  let K0 := hmacKey H K
  let ipad := repeatByte 0x36 H.B
  let opad := repeatByte 0x5c H.B
  H.hash (xorBytes K0 opad ++ H.hash (xorBytes K0 ipad ++ text))

/-- A truncated MAC (FIPS 198-1 section 5, RFC 2104 section 5): the left-most `t` bytes of the
HMAC output. -/
def hmacTruncated (H : HashFunction) (K text : ByteArray) (t : Nat) : ByteArray :=
  (hmac H K text).extract 0 t

end Sha2.Spec
