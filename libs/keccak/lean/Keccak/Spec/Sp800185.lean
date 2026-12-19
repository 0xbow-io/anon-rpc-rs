import Keccak.Spec.Bytes

/-!
# cSHAKE, KMAC and their encodings (NIST SP 800-185)

SP 800-185 numbers no algorithms, so each definition cites its section. Its bit-ordering follows
FIPS 202 Appendix B.1 (SP 800-185 section 2), and a character string such as "KMAC" is the bit
string of its ASCII bytes in that order.

Every function carries the standard's validity conditions (integers below `2^2040`, `w > 0`) as
documentation only: outside them these definitions return a value the standard leaves undefined.
-/

namespace Keccak.Spec

open Bits (zeros)

/-- `enc8(i)` (SP 800-185 section 2.2): for `0 ≤ i ≤ 255`, the byte encoding of `i` with bit 0
the low-order bit of the byte. -/
def enc8 (i : Nat) : Bits := Array.ofFn (n := 8) fun j => i.testBit j.val

/-- The base-256 digits `x_1, …, x_n` of `x` with `x = Σ 2^(8(n-i))·x_i`, for the smallest
positive `n` with `2^(8n) > x` (SP 800-185 section 2.3.1, steps 1 and 2): one digit for `x < 256`,
else the digits of `⌊x / 256⌋` followed by `x mod 256`. -/
def base256 (x : Nat) : List Nat :=
  if x < 256 then [x] else base256 (x / 256) ++ [x % 256]
termination_by x
decreasing_by omega

/-- `left_encode(x)` (SP 800-185 section 2.3.1). Steps 1 and 2 are `base256`.
Step 3: `O_i = enc8(x_i)` for `i` from 1 to `n`. Step 4: `O_0 = enc8(n)`.
Step 5: return `O = O_0 || O_1 || … || O_n`. -/
def leftEncode (x : Nat) : Bits :=
  let xs := base256 x
  enc8 xs.length ++ (xs.map enc8).foldl (· ++ ·) #[]

/-- `right_encode(x)` (SP 800-185 section 2.3.1). Steps 1 and 2 are `base256`.
Step 3: `O_i = enc8(x_i)` for `i` from 1 to `n`. Step 4: `O_{n+1} = enc8(n)`.
Step 5: return `O = O_1 || O_2 || … || O_n || O_{n+1}`. -/
def rightEncode (x : Nat) : Bits :=
  let xs := base256 x
  (xs.map enc8).foldl (· ++ ·) #[] ++ enc8 xs.length

/-- `encode_string(S)` (SP 800-185 section 2.3.2). Step 1: return `left_encode(len(S)) || S`. -/
def encodeString (S : Bits) : Bits := leftEncode S.size ++ S

/-- `bytepad(X, w)` (SP 800-185 section 2.3.3). Step 1: `z = left_encode(w) || X`.
Step 2: while `len(z) mod 8 ≠ 0`, `z = z || 0`, which appends `-len(z) mod 8` zeros.
Step 3: while `(len(z)/8) mod w ≠ 0`, `z = z || 00000000`, which appends `-(len(z)/8) mod w`
zero bytes. Step 4: return `z`. -/
def bytepad (X : Bits) (w : Nat) : Bits :=
  let z := leftEncode w ++ X
  let z := z ++ zeros ((-(z.size : Int)) % 8).toNat
  let z := z ++ zeros (8 * ((-((z.size / 8 : Nat) : Int)) % (w : Int)).toNat)
  z

/-- The bit string of a character string (SP 800-185 section 2): its ASCII bytes in FIPS 202
Appendix B.1's bit order. -/
def ascii (s : String) : Bits := h2b s.toUTF8 (8 * s.toUTF8.size)

/-- `cSHAKE128(X, L, N, S)` (SP 800-185 section 3.3). Step 1: if `N = ""` and `S = ""`, return
`SHAKE128(X, L)`. Step 2: else return
`KECCAK[256](bytepad(encode_string(N) || encode_string(S), 168) || X || 00, L)`. -/
def cshake128 (X : Bits) (L : Nat) (N S : Bits) : Bits :=
  if N.isEmpty && S.isEmpty then shake128 X L
  else keccakC 256 (bytepad (encodeString N ++ encodeString S) 168 ++ X ++ #[false, false]) L

/-- `cSHAKE256(X, L, N, S)` (SP 800-185 section 3.3). Step 1: if `N = ""` and `S = ""`, return
`SHAKE256(X, L)`. Step 2: else return
`KECCAK[512](bytepad(encode_string(N) || encode_string(S), 136) || X || 00, L)`. -/
def cshake256 (X : Bits) (L : Nat) (N S : Bits) : Bits :=
  if N.isEmpty && S.isEmpty then shake256 X L
  else keccakC 512 (bytepad (encodeString N ++ encodeString S) 136 ++ X ++ #[false, false]) L

/-- `KMAC128(K, X, L, S)` (SP 800-185 section 4.3).
Step 1: `newX = bytepad(encode_string(K), 168) || X || right_encode(L)`.
Step 2: return `cSHAKE128(newX, L, "KMAC", S)`. -/
def kmac128 (K X : Bits) (L : Nat) (S : Bits) : Bits :=
  let newX := bytepad (encodeString K) 168 ++ X ++ rightEncode L
  cshake128 newX L (ascii "KMAC") S

/-- `KMAC256(K, X, L, S)` (SP 800-185 section 4.3).
Step 1: `newX = bytepad(encode_string(K), 136) || X || right_encode(L)`.
Step 2: return `cSHAKE256(newX, L, "KMAC", S)`. -/
def kmac256 (K X : Bits) (L : Nat) (S : Bits) : Bits :=
  let newX := bytepad (encodeString K) 136 ++ X ++ rightEncode L
  cshake256 newX L (ascii "KMAC") S

/-- `KMACXOF128(K, X, L, S)` (SP 800-185 section 4.3.1).
Step 1: `newX = bytepad(encode_string(K), 168) || X || right_encode(0)`.
Step 2: return `cSHAKE128(newX, L, "KMAC", S)`. -/
def kmacxof128 (K X : Bits) (L : Nat) (S : Bits) : Bits :=
  let newX := bytepad (encodeString K) 168 ++ X ++ rightEncode 0
  cshake128 newX L (ascii "KMAC") S

/-- `KMACXOF256(K, X, L, S)` (SP 800-185 section 4.3.1).
Step 1: `newX = bytepad(encode_string(K), 136) || X || right_encode(0)`.
Step 2: return `cSHAKE256(newX, L, "KMAC", S)`. -/
def kmacxof256 (K X : Bits) (L : Nat) (S : Bits) : Bits :=
  let newX := bytepad (encodeString K) 136 ++ X ++ rightEncode 0
  cshake256 newX L (ascii "KMAC") S

/-- The encodings' examples in SP 800-185 section 2.3: `left_encode(0) = 10000000 00000000`,
`right_encode(0) = 00000000 10000000`, and `encode_string("") = 10000000 00000000`. -/
theorem encode_examples :
    leftEncode 0 = #[true, false, false, false, false, false, false, false,
                     false, false, false, false, false, false, false, false] ∧
    rightEncode 0 = #[false, false, false, false, false, false, false, false,
                      true, false, false, false, false, false, false, false] ∧
    encodeString #[] = #[true, false, false, false, false, false, false, false,
                         false, false, false, false, false, false, false, false] := by
  decide +kernel

/-- SP 800-185 section 4.3: `"KMAC" = 11010010 10110010 10000010 11000010`. -/
theorem ascii_kmac :
    ascii "KMAC" = #[true, true, false, true, false, false, true, false,
                     true, false, true, true, false, false, true, false,
                     true, false, false, false, false, false, true, false,
                     true, true, false, false, false, false, true, false] := by
  decide +kernel

namespace Bytes

/-- cSHAKE128 on byte strings with an output of `outLen` bytes. -/
def cshake128 (X : ByteArray) (outLen : Nat) (N S : ByteArray) : ByteArray :=
  b2h (Spec.cshake128 (toBits X) (8 * outLen) (toBits N) (toBits S))

/-- cSHAKE256 on byte strings with an output of `outLen` bytes. -/
def cshake256 (X : ByteArray) (outLen : Nat) (N S : ByteArray) : ByteArray :=
  b2h (Spec.cshake256 (toBits X) (8 * outLen) (toBits N) (toBits S))

/-- KMAC128 on byte strings with an output of `outLen` bytes. -/
def kmac128 (K X : ByteArray) (outLen : Nat) (S : ByteArray) : ByteArray :=
  b2h (Spec.kmac128 (toBits K) (toBits X) (8 * outLen) (toBits S))

/-- KMAC256 on byte strings with an output of `outLen` bytes. -/
def kmac256 (K X : ByteArray) (outLen : Nat) (S : ByteArray) : ByteArray :=
  b2h (Spec.kmac256 (toBits K) (toBits X) (8 * outLen) (toBits S))

/-- KMACXOF128 on byte strings with an output of `outLen` bytes. -/
def kmacxof128 (K X : ByteArray) (outLen : Nat) (S : ByteArray) : ByteArray :=
  b2h (Spec.kmacxof128 (toBits K) (toBits X) (8 * outLen) (toBits S))

/-- KMACXOF256 on byte strings with an output of `outLen` bytes. -/
def kmacxof256 (K X : ByteArray) (outLen : Nat) (S : ByteArray) : ByteArray :=
  b2h (Spec.kmacxof256 (toBits K) (toBits X) (8 * outLen) (toBits S))

end Bytes

end Keccak.Spec
