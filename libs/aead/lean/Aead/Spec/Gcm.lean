import Aead.Spec.Bytes
import Aead.Spec.Aes

/-!
# GCM (NIST SP 800-38D)

GHASH over GF(2^128) (section 6.3 and 6.4), GCTR (section 6.5), and the authenticated encryption
and decryption functions GCM-AE and GCM-AD (sections 7.1 and 7.2), for any IV length and the tag
lengths of section 5.2.1.2.

GCM is defined on bit strings, but "the bit lengths of the plaintext, the AAD, and the IV shall all
be multiples of 8" (section 5.2.1.1), so strings here are octet strings, a block is 16 octets, and
a string's bits are its octets' bits, most significant first. The bit lengths the text compares
(`len(IV) = 96`, `len(T) = t`) are eight times the octet lengths.
-/

namespace Aead.Spec.Gcm

open Aead.Spec

/-- A block: 128 bits (section 5.1), as 16 octets. -/
abbrev Block := Vector UInt8 16

/-- Section 6.1's `int(X)` for a block. -/
def int (X : Block) : Nat := beBytesToNum (toBytes X)

/-- Section 6.1's `[x]_128`, for `x < 2^128`. -/
def ofInt (x : Nat) : Block := Vector.ofFn fun i => UInt8.ofNat (x / 256 ^ (15 - i.val))

/-- Section 6.3's `R = 11100001 || 0^120`, as `int(R)`. -/
def R : Nat := 0xe1 <<< 120

/-- Section 6.3, Algorithm 1, `X • Y`. With blocks read through `int`, the bit `x_i` (the `i`-th
from the left) is bit `127 - i` of `int(X)`, `V >> 1` (drop the rightmost bit, prepend a 0) is
`int(V) / 2`, and `LSB_1(V)` is `int(V) mod 2`.

    Z_0 = 0^128, V_0 = Y
    for i = 0 to 127:
      Z_{i+1} = Z_i            if x_i = 0;   Z_i ⊕ V_i        if x_i = 1
      V_{i+1} = V_i >> 1       if LSB_1(V_i) = 0;   (V_i >> 1) ⊕ R   if LSB_1(V_i) = 1
    return Z_128 -/
def mul (X Y : Block) : Block :=
  let x := int X
  let (z, _) := (List.range 128).foldl (fun (z, v) i =>
    let z := if x.testBit (127 - i) then z ^^^ v else z
    let v := if v % 2 = 0 then v >>> 1 else (v >>> 1) ^^^ R
    (z, v)) (0, int Y)
  ofInt z

/-- Section 6.4, Algorithm 2, `GHASH_H(X)` for `X = X_1 || … || X_m`, given as its blocks:
`Y_0 = 0^128`, `Y_i = (Y_{i-1} ⊕ X_i) • H`, return `Y_m`. -/
def ghashBlocks (H : Block) (X : List Block) : Block :=
  X.foldl (fun Y Xi => mul (Vector.zipWith (· ^^^ ·) Y Xi) H) (ofInt 0)

/-- Step 1 of Algorithm 2: "the unique sequence of blocks such that `X = X_1 || … || X_m`". -/
def blocksOf (X : ByteArray) : List Block :=
  (List.range (X.size / 16)).map fun i => Vector.ofFn fun j => X.get! (16 * i + j.val)

/-- Section 6.4, Algorithm 2, `GHASH_H(X)` for "`X` such that `len(X) = 128m` for some positive
integer `m`"; `none` for any other `X`. -/
def ghash (H : Block) (X : ByteArray) : Option Block :=
  if X.size = 0 ∨ X.size % 16 ≠ 0 then none else some (ghashBlocks H (blocksOf X))

/-- Section 6.2's `inc_32(X)`: `MSB_96(X) || [int(LSB_32(X)) + 1 mod 2^32]_32`. -/
def inc32 (X : Block) : Block :=
  let ctr := (beBytesToNum (slice (toBytes X) 12 16) + 1) % 2 ^ 32
  Vector.ofFn fun i => if i.val < 12 then X[i] else UInt8.ofNat (ctr / 256 ^ (15 - i.val))

/-- Section 6.5, Algorithm 3, `GCTR_K(ICB, X)` for the forward cipher `CIPH_K`:

    1. If X is the empty string, return the empty string.
    2. n = ⌈len(X)/128⌉.
    3. X = X_1 || … || X_{n-1} || X_n*, with X_1 … X_{n-1} complete blocks.
    4. CB_1 = ICB.
    5. For i = 2 to n, CB_i = inc_32(CB_{i-1}).
    6. For i = 1 to n - 1, Y_i = X_i ⊕ CIPH_K(CB_i).
    7. Y_n* = X_n* ⊕ MSB_len(X_n*)(CIPH_K(CB_n)).
    8. Y = Y_1 || … || Y_{n-1} || Y_n*.

Steps 6 and 7 are one rule here: `xorBytes` XORs each (partial) block with the leading octets of
`CIPH_K(CB_i)`. -/
def gctr (ciph : Block → Block) (ICB : Block) (X : ByteArray) : ByteArray :=
  if X.size = 0 then ByteArray.empty
  else
    let n := (X.size + 15) / 16
    let (Y, _) := (List.range n).foldl (fun (Y, CB) i =>
      (Y ++ xorBytes (slice X (16 * i) (16 * i + 16)) (toBytes (ciph CB)), inc32 CB))
      (ByteArray.empty, ICB)
    Y

/-- Section 5.2.1.2: the tag lengths `t` an implementation may support, in bits: 128, 120, 112,
104, 96, and, for the applications of Appendix C, 64 and 32. -/
def tagLengths : List Nat := [128, 120, 112, 104, 96, 64, 32]

/-- Section 5.2.1.1's input bounds, in bits: `len(P) ≤ 2^39 - 256`, `len(A) ≤ 2^64 - 1`,
`1 ≤ len(IV) ≤ 2^64 - 1`. -/
def supported (IV P A : ByteArray) : Bool :=
  8 * P.size ≤ 2 ^ 39 - 256 && 8 * A.size ≤ 2 ^ 64 - 1 && 1 ≤ 8 * IV.size &&
    8 * IV.size ≤ 2 ^ 64 - 1

/-- Sections 7.1 step 2 and 7.2 step 3, the pre-counter block `J_0`: `IV || 0^31 || 1` when
`len(IV) = 96`; otherwise, with `s = 128 ⌈len(IV)/128⌉ - len(IV)`,
`GHASH_H(IV || 0^(s+64) || [len(IV)]_64)`. -/
def j0 (H : Block) (IV : ByteArray) : Option Block :=
  if IV.size = 12 then some (Vector.ofFn fun i => if i.val < 12 then IV.get! i.val
    else if i.val = 15 then 1 else 0)
  else
    let s := 128 * ((8 * IV.size + 127) / 128) - 8 * IV.size
    ghash H (IV ++ zeros ((s + 64) / 8) ++ numToBeBytes (8 * IV.size) 8)

/-- Sections 7.1 steps 4 and 5 and 7.2 steps 5 and 6: with `u` and `v` the bits that pad `C` and
`A` to whole blocks, `S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64)`. -/
def S (H : Block) (A C : ByteArray) : Option Block :=
  let u := 128 * ((8 * C.size + 127) / 128) - 8 * C.size
  let v := 128 * ((8 * A.size + 127) / 128) - 8 * A.size
  ghash H (A ++ zeros (v / 8) ++ C ++ zeros (u / 8) ++ numToBeBytes (8 * A.size) 8 ++
    numToBeBytes (8 * C.size) 8)

/-- Section 7.1, Algorithm 4, `GCM-AE_K(IV, P, A)` with tag length `t`:

    1. H = CIPH_K(0^128).
    2. J_0 from IV.
    3. C = GCTR_K(inc_32(J_0), P).
    4, 5. S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64).
    6. T = MSB_t(GCTR_K(J_0, S)).
    7. Return (C, T).

The prerequisites and inputs "shall meet the requirements in Sec. 5": `none` when `t` is not one
of section 5.2.1.2's lengths or a length is outside section 5.2.1.1's bounds. -/
def encrypt (ciph : Block → Block) (t : Nat) (IV P A : ByteArray) :
    Option (ByteArray × ByteArray) := do
  if t ∉ tagLengths ∨ !supported IV P A then none
  let H := ciph (ofInt 0)
  let J0 ← j0 H IV
  let C := gctr ciph (inc32 J0) P
  let S ← S H A C
  let T := slice (gctr ciph J0 (toBytes S)) 0 (t / 8)
  pure (C, T)

/-- Section 7.2, Algorithm 5, `GCM-AD_K(IV, C, A, T)` with tag length `t`:

    1. If the bit lengths of IV, A or C are not supported, or if len(T) ≠ t, return FAIL.
    2. H = CIPH_K(0^128).
    3. J_0 from IV.
    4. P = GCTR_K(inc_32(J_0), C).
    5, 6. S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64 || [len(C)]_64).
    7. T' = MSB_t(GCTR_K(J_0, S)).
    8. If T = T', return P; else return FAIL.

`FAIL` is `none`. Section 5.2.2: the supported lengths of `C` are those of `P`. -/
def decrypt (ciph : Block → Block) (t : Nat) (IV C A T : ByteArray) : Option ByteArray := do
  if t ∉ tagLengths ∨ !supported IV C A ∨ 8 * T.size ≠ t then none
  let H := ciph (ofInt 0)
  let J0 ← j0 H IV
  let P := gctr ciph (inc32 J0) C
  let S ← S H A C
  let T' := slice (gctr ciph J0 (toBytes S)) 0 (t / 8)
  if T.data = T'.data then pure P else none

/-- The forward cipher `CIPH_K` of AES (FIPS 197 equation 5.1) on a block, for SP 800-38D
section 5.1's approved block cipher with a 128-bit block. -/
def aesCiph (v : Aes.Variant) (key : Vector UInt8 (4 * v.Nk)) : Block → Block :=
  Aes.encrypt v key

end Aead.Spec.Gcm
