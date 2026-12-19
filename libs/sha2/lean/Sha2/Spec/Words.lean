import Sha2.Spec.Bits

/-!
# Operations on words (FIPS 180-4 sections 2.2.2 and 3.2)

A `w`-bit word is a `UInt32` (`w = 32`, SHA-224 and SHA-256) or a `UInt64` (`w = 64`, SHA-384,
SHA-512, SHA-512/224 and SHA-512/256). Section 3.2's addition modulo `2^w` is `UInt32`'s and
`UInt64`'s `+`; `∧`, `∨`, `⊕` and `¬` are `&&&`, `|||`, `^^^` and `~~~`. Lean reduces a shift
amount modulo `w`, which never matters here: section 2.2.2 takes `0 ≤ n < w`, and `w - n` is `w`
only for `n = 0`, where `x << w` and `x << 0` both leave `(x >> 0) ∨ (x << w - n) = x`.
-/

namespace Sha2.Spec

/-- `ROTR^n(x) = (x >> n) ∨ (x << w - n)` (section 2.2.2 and section 3.2 item 4), `w = 32`. -/
def rotr32 (n : UInt32) (x : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- `SHR^n(x) = x >> n` (section 2.2.2 and section 3.2 item 3), `w = 32`. -/
def shr32 (n : UInt32) (x : UInt32) : UInt32 := x >>> n

/-- `ROTR^n(x) = (x >> n) ∨ (x << w - n)` (section 2.2.2 and section 3.2 item 4), `w = 64`. -/
def rotr64 (n : UInt64) (x : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- `SHR^n(x) = x >> n` (section 2.2.2 and section 3.2 item 3), `w = 64`. -/
def shr64 (n : UInt64) (x : UInt64) : UInt64 := x >>> n

namespace Bits

/-- The bits of a 32-bit word, most significant first (section 3.1 item 2). -/
def ofWord32 (x : UInt32) : Bits := ofNat 32 x.toNat

/-- The bits of a 64-bit word, most significant first (section 3.1 item 2). -/
def ofWord64 (x : UInt64) : Bits := ofNat 64 x.toNat

/-- The 32-bit word whose bits are bits `32j` to `32j + 31` of `b`. -/
def word32 (b : Bits) (j : Nat) : UInt32 := UInt32.ofNat (toNat (b.extract (32 * j) (32 * j + 32)))

/-- The 64-bit word whose bits are bits `64j` to `64j + 63` of `b`. -/
def word64 (b : Bits) (j : Nat) : UInt64 := UInt64.ofNat (toNat (b.extract (64 * j) (64 * j + 64)))

end Bits

end Sha2.Spec
