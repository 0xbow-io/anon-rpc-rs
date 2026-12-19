import Sha2
import Rsa.Spec.Hash

/-!
# SHA-1 for the published vectors (FIPS 180-4 sections 4.1.1, 4.2.1, 5.3.1 and 6.1)

RSA Laboratories' `pss-vect.txt` and part of ring's RSASSA-PKCS1-v1_5 set use SHA-1, which the
SHA-2 library doesn't define. This module transcribes it for the vector runner only; the spec
(`Rsa.Spec`) never imports it. Padding and parsing are FIPS 180-4 section 5.1.1 and 5.2.1, which
SHA-1 shares with SHA-256, so they come from the SHA-2 library.
-/

namespace Rsa.Vectors.Sha1

open Sha2.Spec

/-- `ROTL^n(x) = (x << n) ∨ (x >> w - n)` (section 2.2.2 and section 3.2 item 5), `w = 32`. -/
def rotl (n : UInt32) (x : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- `f_t(x, y, z)` (section 4.1.1): `Ch` for `0 ≤ t ≤ 19`, `Parity` for `20 ≤ t ≤ 39` and
`60 ≤ t ≤ 79`, `Maj` for `40 ≤ t ≤ 59`. -/
def f (t : Nat) (x y z : UInt32) : UInt32 :=
  if t ≤ 19 then (x &&& y) ^^^ (~~~x &&& z)
  else if t ≤ 39 then x ^^^ y ^^^ z
  else if t ≤ 59 then (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
  else x ^^^ y ^^^ z

/-- `K_t` (section 4.2.1). -/
def K (t : Nat) : UInt32 :=
  if t ≤ 19 then 0x5a827999
  else if t ≤ 39 then 0x6ed9eba1
  else if t ≤ 59 then 0x8f1bbcdc
  else 0xca62c1d6

/-- `H^(0)` (section 5.3.1). -/
def H0 : Vector UInt32 5 := #v[0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-- Section 6.1.2 step 1, the message schedule: `W_t = M_t^(i)` for `0 ≤ t ≤ 15` and
`W_t = ROTL^1(W_{t-3} ⊕ W_{t-8} ⊕ W_{t-14} ⊕ W_{t-16})` for `16 ≤ t ≤ 79`. -/
def schedule (M : Block32) : Array UInt32 :=
  (List.range 64).foldl
    (fun W i => let t := i + 16; W.push (rotl 1 (W[t - 3]! ^^^ W[t - 8]! ^^^ W[t - 14]! ^^^ W[t - 16]!)))
    M.toArray

/-- Section 6.1.2 steps 2 to 4 for one block. Step 2: `a, b, c, d, e` are `H_0^(i-1)` to
`H_4^(i-1)`. Step 3, for `t = 0` to 79: `T = ROTL^5(a) + f_t(b, c, d) + e + K_t + W_t`,
`e = d`, `d = c`, `c = ROTL^30(b)`, `b = a`, `a = T`. Step 4: `H_j^(i) = H_j^(i-1)` plus the
matching working variable. -/
def compress (H : Vector UInt32 5) (M : Block32) : Vector UInt32 5 :=
  let W := schedule M
  let (a, b, c, d, e) := (List.range 80).foldl
    (fun (a, b, c, d, e) t =>
      let T := rotl 5 a + f t b c d + e + K t + W[t]!
      (T, a, rotl 30 b, c, d))
    (H[0], H[1], H[2], H[3], H[4])
  #v[a + H[0], b + H[1], c + H[2], d + H[3], e + H[4]]

/-- SHA-1 (section 6.1) of a byte string: preprocessing by sections 5.1.1, 5.2.1 and 5.3.1, the
hash computation of section 6.1.2, and the 160-bit digest `H_0^(N) || … || H_4^(N)`. -/
def sha1 (M : ByteArray) : ByteArray :=
  let H := (parse512 (pad512 (Bits.ofBytes M))).foldl compress H0
  Bits.toBytes (H.toArray.foldl (fun acc x => acc ++ Bits.ofWord32 x) #[])

/-- SHA-1 as an RSA hash: `B = 64`, `hLen = 20`. -/
def hash : Rsa.Spec.Hash := ⟨.sha1, ⟨64, 20, sha1⟩⟩

end Rsa.Vectors.Sha1
