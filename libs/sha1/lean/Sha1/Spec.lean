import Sha2.Spec.Preprocessing

/-!
# SHA-1 (FIPS 180-4 sections 4.1.1, 4.2.1, 5.3.1 and 6.1)

SHA-1 shares its bit strings, words, padding (section 5.1.1) and parsing (section 5.2.1) with
SHA-256, so this file takes them from `libs/sha2/lean` (`Sha2.Spec.Preprocessing`) and states the
rest as section 6.1 does. Words are 32 bits and addition is modulo `2^32` (section 6.1.2).
`compress` is one pass of section 6.1.2's steps 1 to 4 over one block; `hashBlocks` runs it over
every block.
-/

namespace Sha1.Spec

open Sha2.Spec

/-- `ROTL^n(x) = (x << n) ∨ (x >> w - n)` (section 2.2.2 and section 3.2 item 5), `w = 32`. Lean
reduces a shift amount modulo 32, which never matters here: section 2.2.2 takes `0 ≤ n < w`. -/
def rotl32 (n : UInt32) (x : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- A hash value `H^(i)`: the five 32-bit words `H_0^(i), …, H_4^(i)`. -/
abbrev HashValue := Vector UInt32 5

/-- `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`, equation 4.1 for `0 ≤ t ≤ 19`. -/
def Ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)

/-- `Parity(x, y, z) = x ⊕ y ⊕ z`, equation 4.1 for `20 ≤ t ≤ 39` and `60 ≤ t ≤ 79`. -/
def Parity (x y z : UInt32) : UInt32 := x ^^^ y ^^^ z

/-- `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`, equation 4.1 for `40 ≤ t ≤ 59`. -/
def Maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The function `f_t` of section 4.1.1 (equation 4.1), for `0 ≤ t ≤ 79`. -/
def f (t : Nat) (x y z : UInt32) : UInt32 :=
  if t ≤ 19 then Ch x y z
  else if t ≤ 39 then Parity x y z
  else if t ≤ 59 then Maj x y z
  else Parity x y z

/-- The constant `K_t` of section 4.2.1, for `0 ≤ t ≤ 79`. -/
def K (t : Nat) : UInt32 :=
  if t ≤ 19 then 0x5a827999
  else if t ≤ 39 then 0x6ed9eba1
  else if t ≤ 59 then 0x8f1bbcdc
  else 0xca62c1d6

/-- SHA-1's initial hash value `H^(0)` (section 5.3.1). -/
def H0 : HashValue := #v[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-- Section 6.1.2 step 1, the message schedule `{W_t}`: `W_t = M_t^(i)` for `0 ≤ t ≤ 15`, and
`W_t = ROTL^1(W_{t-3} ⊕ W_{t-8} ⊕ W_{t-14} ⊕ W_{t-16})` for `16 ≤ t ≤ 79`, written in increasing
`t` (iteration `j` sets `t = j + 16`). -/
def schedule (M : Block32) : Vector UInt32 80 :=
  let W : Vector UInt32 80 := Vector.ofFn fun t => if h : t.val < 16 then M[t.val] else 0
  (List.finRange 64).foldl
    (fun W j =>
      W.set (j.val + 16)
        (rotl32 1 (W[j.val + 16 - 3] ^^^ W[j.val + 16 - 8] ^^^ W[j.val + 16 - 14] ^^^
          W[j.val + 16 - 16])))
    W

/-- The five working variables `a, b, c, d, e` of section 6.1. -/
structure Vars where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Section 6.1.2 step 2: the working variables set to the `(i-1)`st hash value,
`a = H_0^(i-1)` through `e = H_4^(i-1)`. -/
def Vars.ofHash (H : HashValue) : Vars := ⟨H[0], H[1], H[2], H[3], H[4]⟩

/-- Section 6.1.2 step 3, the body for one `t` with `Wt = W_t`:
`T = ROTL^5(a) + f_t(b, c, d) + e + K_t + W_t`, `e = d`, `d = c`, `c = ROTL^30(b)`, `b = a`,
`a = T`. -/
def round (t : Nat) (v : Vars) (Wt : UInt32) : Vars :=
  let T := rotl32 5 v.a + f t v.b v.c v.d + v.e + K t + Wt
  { e := v.d, d := v.c, c := rotl32 30 v.b, b := v.a, a := T }

/-- The working variables after section 6.1.2 step 3's iterations `t = 0, …, n - 1` (`n ≤ 80`),
from step 2's values; `rounds 80` is the whole of step 3. -/
def rounds (n : Nat) (H : HashValue) (M : Block32) : Vars :=
  let W := schedule M
  ((List.finRange 80).take n).foldl (fun v t => round t.val v W[t]) (Vars.ofHash H)

/-- The SHA-1 compression function: section 6.1.2 steps 1 to 4 for one block `M = M^(i)` and
`H = H^(i-1)`, returning `H^(i)`. Step 4: `H_0^(i) = a + H_0^(i-1)`, …,
`H_4^(i) = e + H_4^(i-1)`. -/
def compress (H : HashValue) (M : Block32) : HashValue :=
  let v := rounds 80 H M
  #v[v.a + H[0], v.b + H[1], v.c + H[2], v.d + H[3], v.e + H[4]]

/-- Section 6.1.2 over the blocks `M^(1), …, M^(N)` in order from `H^(0) = H`, returning `H^(N)`.
-/
def hashBlocks (H : HashValue) (blocks : Array Block32) : HashValue :=
  blocks.foldl compress H

/-- The bit string `H_0 || H_1 || … || H_4` of a hash value. -/
def HashValue.toBits (H : HashValue) : Bits :=
  H.toArray.foldl (fun acc x => acc ++ Bits.ofWord32 x) #[]

/-- The final hash value `H^(N)` of section 6.1: preprocessing (section 6.1.1: padding and
parsing by section 5, with `H^(0)` from section 5.3.1) and the hash computation
(section 6.1.2). `M` is a message of `ℓ < 2^64` bits. -/
def finalHash (M : Bits) : HashValue := hashBlocks H0 (parse512 (pad512 M))

/-- SHA-1 (section 6.1): the 160-bit message digest `H_0^(N) || H_1^(N) || … || H_4^(N)`. -/
def sha1 (M : Bits) : Bits := (finalHash M).toBits

namespace Bytes

/-- SHA-1 of a byte string: 20 bytes. A byte string's bits are its bytes', each most significant
bit first (section 3.1). -/
def sha1 (M : ByteArray) : ByteArray := Bits.toBytes (Spec.sha1 (Bits.ofBytes M))

/-- The SHA-1 compression function (`compress`, section 6.1.2 steps 1 to 4) on bytes: `state` is
the 20 bytes `H_0 || … || H_4` and `block` the 64-byte block, both read as big-endian words
(section 3.1); the result is the 20 bytes of the new hash value. Inputs of other sizes are
outside this definition. -/
def sha1Compress (state block : ByteArray) : ByteArray :=
  let S := Bits.ofBytes state
  let B := Bits.ofBytes block
  Bits.toBytes (HashValue.toBits
    (compress (Vector.ofFn fun j => Bits.word32 S j.val) (Vector.ofFn fun j => Bits.word32 B j.val)))

end Bytes

end Sha1.Spec
