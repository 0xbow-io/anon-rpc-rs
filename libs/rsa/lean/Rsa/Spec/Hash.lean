import Sha2

/-!
# Hash functions for the signature schemes (RFC 8017 sections 8, 9 and appendix B.1)

EMSA-PSS and EMSA-PKCS1-v1_5 take a hash function as an option. A `Hash` is the SHA-2 library's
`HashFunction` (its output length `L` is RFC 8017's `hLen`) with the two facts the encodings
also read: the hash's input limit (section 9.1.2 step 1, section 9.2 step 1) and which hash it
is, which names its DigestInfo prefix (section 9.2 note 1) and its object identifier
(appendix B.1). SHA-1 appears as an identifier because RFC 8017 and RFC 4055 still name it (it is
`RSASSA-PSS-params`' default); this package defines no SHA-1 function, since FIPS 180-4 section
6.1 is outside the SHA-2 library. The vector runner supplies one for the published SHA-1 vectors.
-/

namespace Rsa.Spec

/-- The hash functions appendix B.1 lists for RSASSA-PSS and RSASSA-PKCS1-v1_5, other than MD2
and MD5. -/
inductive HashId where
  | sha1
  | sha224
  | sha256
  | sha384
  | sha512
  | sha512_224
  | sha512_256
  deriving Repr, BEq, DecidableEq, Inhabited

namespace HashId

/-- The DER encoding of the DigestInfo value that precedes the hash value `H` in `T`
(section 9.2 note 1, "(0x)… || H"). -/
def digestInfoPrefix : HashId → ByteArray
  | .sha1 => ⟨#[0x30, 0x21, 0x30, 0x09, 0x06, 0x05, 0x2b, 0x0e, 0x03, 0x02, 0x1a, 0x05, 0x00,
      0x04, 0x14]⟩
  | .sha224 => ⟨#[0x30, 0x2d, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x04, 0x05, 0x00, 0x04, 0x1c]⟩
  | .sha256 => ⟨#[0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x01, 0x05, 0x00, 0x04, 0x20]⟩
  | .sha384 => ⟨#[0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x02, 0x05, 0x00, 0x04, 0x30]⟩
  | .sha512 => ⟨#[0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04,
      0x02, 0x03, 0x05, 0x00, 0x04, 0x40]⟩
  | .sha512_224 => ⟨#[0x30, 0x2d, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03,
      0x04, 0x02, 0x05, 0x05, 0x00, 0x04, 0x1c]⟩
  | .sha512_256 => ⟨#[0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03,
      0x04, 0x02, 0x06, 0x05, 0x00, 0x04, 0x20]⟩

/-- The input limit in octets: a message longer than this is "message too long" (section 9.1.2
step 1, "2^61 - 1 octets for SHA-1"). FIPS 180-4 section 1 bounds SHA-1, SHA-224 and SHA-256
messages below `2^64` bits and the SHA-512 family's below `2^128` bits. -/
def maxOctets : HashId → Nat
  | .sha1 | .sha224 | .sha256 => 2 ^ 61 - 1
  | .sha384 | .sha512 | .sha512_224 | .sha512_256 => 2 ^ 125 - 1

end HashId

/-- A hash function as RFC 8017's encodings use it: `fn.hash` is `Hash`, `fn.L` is `hLen`. -/
structure Hash where
  id : HashId
  fn : Sha2.Spec.HashFunction

namespace Hash

/-- `hLen`, the output length in octets. -/
def hLen (H : Hash) : Nat := H.fn.L

/-- SHA-224 (FIPS 180-4 section 6.3). -/
def sha224 : Hash := ⟨.sha224, .sha224⟩

/-- SHA-256 (FIPS 180-4 section 6.2). -/
def sha256 : Hash := ⟨.sha256, .sha256⟩

/-- SHA-384 (FIPS 180-4 section 6.5). -/
def sha384 : Hash := ⟨.sha384, .sha384⟩

/-- SHA-512 (FIPS 180-4 section 6.4). -/
def sha512 : Hash := ⟨.sha512, .sha512⟩

/-- SHA-512/224 (FIPS 180-4 section 6.6). -/
def sha512_224 : Hash := ⟨.sha512_224, .sha512_224⟩

/-- SHA-512/256 (FIPS 180-4 section 6.7). -/
def sha512_256 : Hash := ⟨.sha512_256, .sha512_256⟩

end Hash

/-- The hash this package defines for an identifier; `none` for SHA-1. -/
def HashId.hash? : HashId → Option Hash
  | .sha1 => none
  | .sha224 => some .sha224
  | .sha256 => some .sha256
  | .sha384 => some .sha384
  | .sha512 => some .sha512
  | .sha512_224 => some .sha512_224
  | .sha512_256 => some .sha512_256

end Rsa.Spec
