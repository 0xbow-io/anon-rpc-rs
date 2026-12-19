import Sha2.Spec.Words

/-!
# Padding and parsing the message (FIPS 180-4 sections 5.1 and 5.2)

Sections 5.1.1 and 5.1.2 differ only in the block size `m` (512 or 1024 bits) and the width of
the length field (64 or 128 bits), so `padding` takes both. The message length `ℓ` must be below
`2^64` (SHA-224, SHA-256) or `2^128` (the SHA-512 family; sections 6.2 to 6.7); outside that
bound the length field holds `ℓ` modulo `2^64` or `2^128`, a value the standard leaves undefined.
-/

namespace Sha2.Spec

open Bits (zeros)

/-- The `k` of sections 5.1.1 and 5.1.2: the smallest non-negative solution to
`ℓ + 1 + k ≡ m - f (mod m)`, where `m - f` is 448 for `m = 512, f = 64` and 896 for
`m = 1024, f = 128`. -/
def padZeros (m f ℓ : Nat) : Nat := ((m - f) + m - (ℓ + 1) % m) % m

/-- What sections 5.1.1 and 5.1.2 append to an `ℓ`-bit message: the bit "1", `k` zero bits
(`padZeros`), then the `f`-bit block equal to `ℓ` in binary. -/
def padding (m f ℓ : Nat) : Bits := #[true] ++ zeros (padZeros m f ℓ) ++ Bits.ofNat f ℓ

/-- Section 5.1.1 (SHA-1, SHA-224 and SHA-256): `M` followed by its padding, `m = 512`, a 64-bit
length. -/
def pad512 (M : Bits) : Bits := M ++ padding 512 64 M.size

/-- Section 5.1.2 (SHA-384, SHA-512, SHA-512/224 and SHA-512/256): `M` followed by its padding,
`m = 1024`, a 128-bit length. -/
def pad1024 (M : Bits) : Bits := M ++ padding 1024 128 M.size

/-- A message block of sixteen 32-bit words `M_0^(i), …, M_15^(i)` (section 5.2.1). -/
abbrev Block32 := Vector UInt32 16

/-- A message block of sixteen 64-bit words `M_0^(i), …, M_15^(i)` (section 5.2.2). -/
abbrev Block64 := Vector UInt64 16

/-- Section 5.2.1: the padded message as `N` 512-bit blocks `M^(1), …, M^(N)`; the first 32 bits
of block `i` are `M_0^(i)`, the next 32 bits `M_1^(i)`, and so on up to `M_15^(i)`. Element `i`
of the array is `M^(i+1)`. -/
def parse512 (P : Bits) : Array Block32 :=
  Array.ofFn (n := P.size / 512) fun i => Vector.ofFn fun j => Bits.word32 P (16 * i.val + j.val)

/-- Section 5.2.2: the padded message as `N` 1024-bit blocks `M^(1), …, M^(N)`; the first 64 bits
of block `i` are `M_0^(i)`, the next 64 bits `M_1^(i)`, and so on up to `M_15^(i)`. Element `i`
of the array is `M^(i+1)`. -/
def parse1024 (P : Bits) : Array Block64 :=
  Array.ofFn (n := P.size / 1024) fun i => Vector.ofFn fun j => Bits.word64 P (16 * i.val + j.val)

end Sha2.Spec
