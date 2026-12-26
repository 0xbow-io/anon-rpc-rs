/-!
# Octet strings and the integers they encode

The three texts read octet strings as integers in two orders: RFC 8439 little-endian (section 2.3's
words, section 2.5's `le_bytes_to_num`), FIPS 197 and SP 800-38D big-endian (FIPS 197 section 3.3,
SP 800-38D section 6.1's `int(X)` and `[x]_s`). Variable-length strings are `ByteArray`;
fixed-length ones (keys, nonces, blocks, tags) are `Vector UInt8 n`.
-/

namespace Aead.Spec

/-- `n` zero octets. -/
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- The octets of a fixed-length string. -/
def toBytes {n : Nat} (v : Vector UInt8 n) : ByteArray := ⟨v.toArray⟩

/-- `b` as a string of fixed length `n`, or `none` when its length is not `n`. -/
def toVector? (b : ByteArray) (n : Nat) : Option (Vector UInt8 n) :=
  if h : b.size = n then some ⟨b.data, h⟩ else none

/-- The octets of `b` from `i` up to `j` (exclusive): RFC 8439's `b[i..j-1]`, clipped to `b`. -/
def slice (b : ByteArray) (i j : Nat) : ByteArray := b.extract i j

/-- Octet-wise exclusive-or of `a` with the first `a.size` octets of `k` (RFC 8439 section 2.4's
`block ^ key_stream`, SP 800-38D section 6.1's `⊕`); `k` is at least as long as `a`. -/
def xorBytes (a k : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := a.size) fun i => a.get i ^^^ k.get! i.val⟩

/-- RFC 8439 section 2.5.1's `le_bytes_to_num`: `b` as a little-endian integer. -/
def leBytesToNum (b : ByteArray) : Nat :=
  b.data.foldr (fun x acc => acc * 256 + x.toNat) 0

/-- The `len` octets of `n mod 256^len`, least significant first: RFC 8439's
`num_to_16_le_bytes` (`len` = 16) and `num_to_8_le_bytes` (`len` = 8). -/
def numToLeBytes (n len : Nat) : ByteArray :=
  ⟨Array.ofFn (n := len) fun i => UInt8.ofNat (n / 256 ^ i.val)⟩

/-- `b` as a big-endian integer: FIPS 197 section 3.3's byte order with section 3.2's bit order,
and SP 800-38D section 6.1's `int(X)` for a string of whole octets. -/
def beBytesToNum (b : ByteArray) : Nat :=
  b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- The `len` octets of `n mod 256^len`, most significant first: SP 800-38D section 6.1's
`[x]_s` for `s = 8 · len`. -/
def numToBeBytes (n len : Nat) : ByteArray :=
  ⟨Array.ofFn (n := len) fun i => UInt8.ofNat (n / 256 ^ (len - 1 - i.val))⟩

/-- RFC 8439 section 2.3: four octets at `i` as a little-endian 32-bit integer. -/
def le32At (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 ||| ((b.get! (i + 1)).toUInt32 <<< 8) |||
    ((b.get! (i + 2)).toUInt32 <<< 16) ||| ((b.get! (i + 3)).toUInt32 <<< 24)

end Aead.Spec
