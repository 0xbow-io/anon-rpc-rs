import Aead.Spec.Bytes

/-!
# POLYVAL (RFC 8452 section 3)

POLYVAL works in GF(2^128) modulo `x^128 + x^127 + x^126 + x^121 + 1`. A 16-octet string is a
field element in little-endian order: the least significant bit of octet 0 is the coefficient of
`x^0`, and the most significant bit of octet 15 the coefficient of `x^127`. A polynomial here is a
natural number whose bit `i` is the coefficient of `x^i`, so octet strings become polynomials
through `leBytesToNum`, and addition is exclusive-or.

`dot(a, b) = a * b * x^-128`. The product `a * b` (degree below 255) is multiplied by `x^-1` 128
times: a polynomial with a zero constant term is divided by `x`; otherwise the modulus, whose
constant term is 1, is added first, which keeps the residue and makes the division exact. Each
step that starts from degree 128 or more lowers the degree by one, so after 128 steps the degree is
below 128 and the value is the reduced field element.
-/

namespace Aead.Spec.Polyval

open Aead.Spec

/-- A block: 16 octets, one field element. -/
abbrev Block := Vector UInt8 16

/-- Section 3's modulus `x^128 + x^127 + x^126 + x^121 + 1`. -/
def P : Nat := 2 ^ 128 + 2 ^ 127 + 2 ^ 126 + 2 ^ 121 + 1

/-- A block as its polynomial (section 3's little-endian order). -/
def int (X : Block) : Nat := leBytesToNum (toBytes X)

/-- The block of a polynomial of degree below 128. -/
def ofInt (x : Nat) : Block := Vector.ofFn fun i => UInt8.ofNat (x / 256 ^ i.val)

/-- The carry-less product of `a` and `b`, for `a < 2^128`. -/
def clmul (a b : Nat) : Nat :=
  (List.range 128).foldl (fun z i => if a.testBit i then z ^^^ (b <<< i) else z) 0

/-- `v * x^-1` modulo `P`, as a polynomial no longer than `v` or of degree below 128. -/
def divX (v : Nat) : Nat := if v % 2 = 0 then v / 2 else (v ^^^ P) / 2

/-- Section 3's `dot(a, b) = a * b * x^-128`. -/
def dot (a b : Block) : Block := ofInt (Nat.repeat divX 128 (clmul (int a) (int b)))

/-- Section 3's `POLYVAL(H, X_1, ..., X_s)`: `S_0 = 0`, `S_j = dot(S_{j-1} + X_j, H)`, the
result `S_s`. -/
def polyval (H : Block) (X : List Block) : Block :=
  X.foldl (fun S Xj => dot (Vector.zipWith (· ^^^ ·) S Xj) H) (ofInt 0)

/-- Section 4's padding of an octet string "with zeros to a multiple of 16 bytes", as its
blocks. -/
def padBlocks (X : ByteArray) : List Block :=
  (List.range ((X.size + 15) / 16)).map fun i =>
    Vector.ofFn fun j => if 16 * i + j.val < X.size then X.get! (16 * i + j.val) else 0

end Aead.Spec.Polyval
