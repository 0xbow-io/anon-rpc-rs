import Sha2.Spec.Preprocessing

/-!
# SHA-384, SHA-512, SHA-512/224 and SHA-512/256 (FIPS 180-4 sections 4.1.3, 4.2.3, 5.3.4 to
5.3.6, and 6.4 to 6.7)

Words are 64 bits and addition is modulo `2^64` (section 6.4.2). `compress` is one pass of
section 6.4.2's steps 1 to 4 over one block, the bare compression function FIPS 205's SHA-2
parameter sets build on; `hashBlocks` runs it over every block.
-/

namespace Sha2.Spec.Sha512

open Sha2.Spec

/-- A hash value `H^(i)`: the eight 64-bit words `H_0^(i), …, H_7^(i)`. -/
abbrev HashValue := Vector UInt64 8

/-- `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)` (equation 4.8). -/
def Ch (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (~~~x &&& z)

/-- `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)` (equation 4.9). -/
def Maj (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- `Σ_0^{512}(x) = ROTR^28(x) ⊕ ROTR^34(x) ⊕ ROTR^39(x)` (equation 4.10). -/
def Sigma0 (x : UInt64) : UInt64 := rotr64 28 x ^^^ rotr64 34 x ^^^ rotr64 39 x

/-- `Σ_1^{512}(x) = ROTR^14(x) ⊕ ROTR^18(x) ⊕ ROTR^41(x)` (equation 4.11). -/
def Sigma1 (x : UInt64) : UInt64 := rotr64 14 x ^^^ rotr64 18 x ^^^ rotr64 41 x

/-- `σ_0^{512}(x) = ROTR^1(x) ⊕ ROTR^8(x) ⊕ SHR^7(x)` (equation 4.12). -/
def sigma0 (x : UInt64) : UInt64 := rotr64 1 x ^^^ rotr64 8 x ^^^ shr64 7 x

/-- `σ_1^{512}(x) = ROTR^19(x) ⊕ ROTR^61(x) ⊕ SHR^6(x)` (equation 4.13). -/
def sigma1 (x : UInt64) : UInt64 := rotr64 19 x ^^^ rotr64 61 x ^^^ shr64 6 x

/-- The constants `K_0^{512}, …, K_79^{512}` of section 4.2.3, as printed there (left to right).
`Sha2.Spec.Tables.K512_eq_cubeRoots` checks them against the text's derivation. -/
def K : Vector UInt64 80 := #v[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- SHA-384's initial hash value `H^(0)` (section 5.3.4). -/
def H0_384 : HashValue := #v[
  0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
  0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]

/-- SHA-512's initial hash value `H^(0)` (section 5.3.5). -/
def H0_512 : HashValue := #v[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- SHA-512/224's initial hash value `H^(0)` (section 5.3.6.1).
`Sha2.Spec.Tables.H0_512_224_eq_ivGen` checks it against section 5.3.6's IV generation. -/
def H0_512_224 : HashValue := #v[
  0x8C3D37C819544DA2, 0x73E1996689DCD4D6, 0x1DFAB7AE32FF9C82, 0x679DD514582F9FCF,
  0x0F6D2B697BD44DA8, 0x77E36F7304C48942, 0x3F9D85A86A1D36C8, 0x1112E6AD91D692A1]

/-- SHA-512/256's initial hash value `H^(0)` (section 5.3.6.2).
`Sha2.Spec.Tables.H0_512_256_eq_ivGen` checks it against section 5.3.6's IV generation. -/
def H0_512_256 : HashValue := #v[
  0x22312194FC2BF72C, 0x9F555FA3C84C64C2, 0x2393B86B6F53B151, 0x963877195940EABD,
  0x96283EE2A88EFFE3, 0xBE5E1E2553863992, 0x2B0199FC2C85B8AA, 0x0EB72DDC81C52CA2]

/-- Section 6.4.2 step 1, the message schedule `{W_t}`: `W_t = M_t^(i)` for `0 ≤ t ≤ 15`, and
`W_t = σ_1^{512}(W_{t-2}) + W_{t-7} + σ_0^{512}(W_{t-15}) + W_{t-16}` for `16 ≤ t ≤ 79`, written
in increasing `t` (iteration `j` sets `t = j + 16`). -/
def schedule (M : Block64) : Vector UInt64 80 :=
  let W : Vector UInt64 80 := Vector.ofFn fun t => if h : t.val < 16 then M[t.val] else 0
  (List.finRange 64).foldl
    (fun W j =>
      W.set (j.val + 16)
        (sigma1 W[j.val + 16 - 2] + W[j.val + 16 - 7] + sigma0 W[j.val + 16 - 15] +
          W[j.val + 16 - 16]))
    W

/-- The eight working variables `a, b, c, d, e, f, g, h` of section 6.4. -/
structure Vars where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Section 6.4.2 step 2: the working variables set to the `(i-1)`st hash value,
`a = H_0^(i-1)` through `h = H_7^(i-1)`. -/
def Vars.ofHash (H : HashValue) : Vars :=
  ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩

/-- Section 6.4.2 step 3, the body for one `t` with `Kt = K_t^{512}` and `Wt = W_t`:
`T_1 = h + Σ_1^{512}(e) + Ch(e, f, g) + K_t^{512} + W_t`,
`T_2 = Σ_0^{512}(a) + Maj(a, b, c)`, `h = g`, `g = f`, `f = e`, `e = d + T_1`, `d = c`,
`c = b`, `b = a`, `a = T_1 + T_2`. -/
def round (v : Vars) (Kt Wt : UInt64) : Vars :=
  let T1 := v.h + Sigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T2 := Sigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- The working variables after section 6.4.2 step 3's iterations `t = 0, …, n - 1` (`n ≤ 80`),
from step 2's values; `rounds 80` is the whole of step 3. -/
def rounds (n : Nat) (H : HashValue) (M : Block64) : Vars :=
  let W := schedule M
  ((List.finRange 80).take n).foldl (fun v t => round v K[t] W[t]) (Vars.ofHash H)

/-- The SHA-512 compression function: section 6.4.2 steps 1 to 4 for one block `M = M^(i)` and
`H = H^(i-1)`, returning `H^(i)`. Step 4: `H_0^(i) = a + H_0^(i-1)`, …,
`H_7^(i) = h + H_7^(i-1)`. -/
def compress (H : HashValue) (M : Block64) : HashValue :=
  let v := rounds 80 H M
  #v[v.a + H[0], v.b + H[1], v.c + H[2], v.d + H[3], v.e + H[4], v.f + H[5], v.g + H[6],
    v.h + H[7]]

/-- Section 6.4.2 over the blocks `M^(1), …, M^(N)` in order from `H^(0) = H`, returning `H^(N)`.
-/
def hashBlocks (H : HashValue) (blocks : Array Block64) : HashValue :=
  blocks.foldl compress H

/-- The bit string `H_0 || H_1 || … || H_7` of a hash value. -/
def HashValue.toBits (H : HashValue) : Bits :=
  H.toArray.foldl (fun acc x => acc ++ Bits.ofWord64 x) #[]

/-- The final hash value `H^(N)` of section 6.4 for the initial hash value `H0`: preprocessing
(section 6.4.1: padding and parsing by section 5) and the hash computation (section 6.4.2).
`M` is a message of `ℓ < 2^128` bits. -/
def finalHash (H0 : HashValue) (M : Bits) : HashValue := hashBlocks H0 (parse1024 (pad1024 M))

/-- SHA-512 (section 6.4): `H^(0)` from section 5.3.5, and the 512-bit message digest
`H_0^(N) || H_1^(N) || … || H_7^(N)`. -/
def sha512 (M : Bits) : Bits := (finalHash H0_512 M).toBits

/-- SHA-384 (section 6.5): SHA-512 with `H^(0)` from section 5.3.4, its final hash value
truncated to the left-most 384 bits. -/
def sha384 (M : Bits) : Bits := Bits.leftmost 384 (finalHash H0_384 M).toBits

/-- SHA-512/224 (section 6.6): SHA-512 with `H^(0)` from section 5.3.6.1, its final hash value
truncated to the left-most 224 bits. -/
def sha512_224 (M : Bits) : Bits := Bits.leftmost 224 (finalHash H0_512_224 M).toBits

/-- SHA-512/256 (section 6.7): SHA-512 with `H^(0)` from section 5.3.6.2, its final hash value
truncated to the left-most 256 bits. -/
def sha512_256 (M : Bits) : Bits := Bits.leftmost 256 (finalHash H0_512_256 M).toBits

/-- The decimal digits of `t` without a leading zero, as ASCII bits (section 5.3.6: "t is 256,
but not 0256"). -/
def decimalBits (t : Nat) : Bits :=
  (Nat.toDigits 10 t).foldl (fun acc c => acc ++ Bits.ofNat 8 c.toNat) #[]

/-- The ASCII string "SHA-512/t" for the truncation length `t` (section 5.3.6), e.g. for
`t = 256` the 11 bytes `53 48 41 2D 35 31 32 2F 32 35 36`. -/
def ivName (t : Nat) : Bits :=
  #[0x53, 0x48, 0x41, 0x2D, 0x35, 0x31, 0x32, 0x2F].foldl
    (fun acc (c : Nat) => acc ++ Bits.ofNat 8 c) #[] ++ decimalBits t

/-- The SHA-512/t IV Generation Function (section 5.3.6). With `H^(0)′` SHA-512's initial hash
value (section 5.3.5): for `i = 0` to 7, `H_i^(0)″ = H_i^(0)′ ⊕ a5a5a5a5a5a5a5a5`; then
`H^(0) = SHA-512("SHA-512/t")` using `H^(0)″` as the IV. -/
def ivGen (t : Nat) : HashValue :=
  finalHash (H0_512.map (· ^^^ 0xa5a5a5a5a5a5a5a5)) (ivName t)

/-- SHA-512/t (section 5.3.6) for `0 < t < 512`, `t ≠ 384`: SHA-512 with `H^(0) = ivGen t`, its
final hash value truncated to the left-most `t` bits (as sections 6.6 and 6.7 do for 224 and
256). -/
def sha512t (t : Nat) (M : Bits) : Bits := Bits.leftmost t (finalHash (ivGen t) M).toBits

end Sha2.Spec.Sha512
