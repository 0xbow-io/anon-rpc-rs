import Sha2.Spec.Preprocessing

/-!
# SHA-224 and SHA-256 (FIPS 180-4 sections 4.1.2, 4.2.2, 5.3.2, 5.3.3, 6.2 and 6.3)

Words are 32 bits and addition is modulo `2^32` (section 6.2.2). `compress` is one pass of
section 6.2.2's steps 1 to 4 over one block, the bare compression function FIPS 205's SHA-2
parameter sets and the v3 spike build on; `hashBlocks` runs it over every block.
-/

namespace Sha2.Spec.Sha256

open Sha2.Spec

/-- A hash value `H^(i)`: the eight 32-bit words `H_0^(i), …, H_7^(i)`. -/
abbrev HashValue := Vector UInt32 8

/-- `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)` (equation 4.2). -/
def Ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)

/-- `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)` (equation 4.3). -/
def Maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- `Σ_0^{256}(x) = ROTR^2(x) ⊕ ROTR^13(x) ⊕ ROTR^22(x)` (equation 4.4). -/
def Sigma0 (x : UInt32) : UInt32 := rotr32 2 x ^^^ rotr32 13 x ^^^ rotr32 22 x

/-- `Σ_1^{256}(x) = ROTR^6(x) ⊕ ROTR^11(x) ⊕ ROTR^25(x)` (equation 4.5). -/
def Sigma1 (x : UInt32) : UInt32 := rotr32 6 x ^^^ rotr32 11 x ^^^ rotr32 25 x

/-- `σ_0^{256}(x) = ROTR^7(x) ⊕ ROTR^18(x) ⊕ SHR^3(x)` (equation 4.6). -/
def sigma0 (x : UInt32) : UInt32 := rotr32 7 x ^^^ rotr32 18 x ^^^ shr32 3 x

/-- `σ_1^{256}(x) = ROTR^17(x) ⊕ ROTR^19(x) ⊕ SHR^10(x)` (equation 4.7). -/
def sigma1 (x : UInt32) : UInt32 := rotr32 17 x ^^^ rotr32 19 x ^^^ shr32 10 x

/-- The constants `K_0^{256}, …, K_63^{256}` of section 4.2.2, as printed there (left to right).
`Sha2.Spec.Tables.K_eq_cubeRoots` checks them against the text's derivation. -/
def K : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- SHA-224's initial hash value `H^(0)` (section 5.3.2). -/
def H0_224 : HashValue := #v[
  0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939, 0xffc00b31, 0x68581511, 0x64f98fa7, 0xbefa4fa4]

/-- SHA-256's initial hash value `H^(0)` (section 5.3.3). -/
def H0_256 : HashValue := #v[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Section 6.2.2 step 1, the message schedule `{W_t}`: `W_t = M_t^(i)` for `0 ≤ t ≤ 15`, and
`W_t = σ_1^{256}(W_{t-2}) + W_{t-7} + σ_0^{256}(W_{t-15}) + W_{t-16}` for `16 ≤ t ≤ 63`, written
in increasing `t` (iteration `j` sets `t = j + 16`). -/
def schedule (M : Block32) : Vector UInt32 64 :=
  let W : Vector UInt32 64 := Vector.ofFn fun t => if h : t.val < 16 then M[t.val] else 0
  (List.finRange 48).foldl
    (fun W j =>
      W.set (j.val + 16)
        (sigma1 W[j.val + 16 - 2] + W[j.val + 16 - 7] + sigma0 W[j.val + 16 - 15] +
          W[j.val + 16 - 16]))
    W

/-- The eight working variables `a, b, c, d, e, f, g, h` of section 6.2. -/
structure Vars where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Section 6.2.2 step 2: the working variables set to the `(i-1)`st hash value,
`a = H_0^(i-1)` through `h = H_7^(i-1)`. -/
def Vars.ofHash (H : HashValue) : Vars :=
  ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩

/-- Section 6.2.2 step 3, the body for one `t` with `Kt = K_t^{256}` and `Wt = W_t`:
`T_1 = h + Σ_1^{256}(e) + Ch(e, f, g) + K_t^{256} + W_t`,
`T_2 = Σ_0^{256}(a) + Maj(a, b, c)`, `h = g`, `g = f`, `f = e`, `e = d + T_1`, `d = c`,
`c = b`, `b = a`, `a = T_1 + T_2`. -/
def round (v : Vars) (Kt Wt : UInt32) : Vars :=
  let T1 := v.h + Sigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T2 := Sigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- The working variables after section 6.2.2 step 3's iterations `t = 0, …, n - 1` (`n ≤ 64`),
from step 2's values; `rounds 64` is the whole of step 3. -/
def rounds (n : Nat) (H : HashValue) (M : Block32) : Vars :=
  let W := schedule M
  ((List.finRange 64).take n).foldl (fun v t => round v K[t] W[t]) (Vars.ofHash H)

/-- The SHA-256 compression function: section 6.2.2 steps 1 to 4 for one block `M = M^(i)` and
`H = H^(i-1)`, returning `H^(i)`. Step 4: `H_0^(i) = a + H_0^(i-1)`, …,
`H_7^(i) = h + H_7^(i-1)`. -/
def compress (H : HashValue) (M : Block32) : HashValue :=
  let v := rounds 64 H M
  #v[v.a + H[0], v.b + H[1], v.c + H[2], v.d + H[3], v.e + H[4], v.f + H[5], v.g + H[6],
    v.h + H[7]]

/-- Section 6.2.2 over the blocks `M^(1), …, M^(N)` in order from `H^(0) = H`, returning `H^(N)`.
-/
def hashBlocks (H : HashValue) (blocks : Array Block32) : HashValue :=
  blocks.foldl compress H

/-- The bit string `H_0 || H_1 || … || H_7` of a hash value. -/
def HashValue.toBits (H : HashValue) : Bits :=
  H.toArray.foldl (fun acc x => acc ++ Bits.ofWord32 x) #[]

/-- The final hash value `H^(N)` of section 6.2 for the initial hash value `H0`: preprocessing
(section 6.2.1: padding and parsing by section 5) and the hash computation (section 6.2.2).
`M` is a message of `ℓ < 2^64` bits. -/
def finalHash (H0 : HashValue) (M : Bits) : HashValue := hashBlocks H0 (parse512 (pad512 M))

/-- SHA-256 (section 6.2): `H^(0)` from section 5.3.3, and the 256-bit message digest
`H_0^(N) || H_1^(N) || … || H_7^(N)`. -/
def sha256 (M : Bits) : Bits := (finalHash H0_256 M).toBits

/-- SHA-224 (section 6.3): SHA-256 with `H^(0)` from section 5.3.2, its final hash value
truncated to the left-most 224 bits. -/
def sha224 (M : Bits) : Bits := Bits.leftmost 224 (finalHash H0_224 M).toBits

end Sha2.Spec.Sha256
