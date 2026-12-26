import Aead.Spec.Gcm

/-!
# The Counter mode (NIST SP 800-38A)

CTR encryption and decryption (section 6.5) with the standard incrementing function of appendix
B.1 applied to the whole block, `m = b = 128`: the counter block is one 128-bit integer that
increments modulo `2^128`. Strings are octet strings and a block is 16 octets, as in `Gcm`, and
`int(X)` and `[x]_128` are `Gcm.int` and `Gcm.ofInt`.
-/

namespace Aead.Spec.Ctr

open Aead.Spec Aead.Spec.Gcm

/-- Appendix B.1's standard incrementing function on the `m = 128` rightmost bits of a 128-bit
block, which are all of them: `[int(X) + 1 mod 2^128]_128`. -/
def inc (X : Block) : Block := ofInt ((int X + 1) % 2 ^ 128)

/-- Appendix B.1: the counter blocks from the initial block `T_1` are `T_{j+1} = inc(T_j)`.
`counter T1 j` is `T_{j+1}`, counting from 0. -/
def counter (T1 : Block) : Nat → Block
  | 0 => T1
  | j + 1 => inc (counter T1 j)

/-- Section 6.5: the output blocks `O_j = CIPH_K(T_j)` in order form the keystream, and
`keystream ciph T1 i` is its octet `i`, counting from 0. -/
def keystream (ciph : Block → Block) (T1 : Block) (i : Nat) : UInt8 :=
  (ciph (counter T1 (i / 16)))[i % 16]'(Nat.mod_lt _ (by decide))

/-- Section 6.5, CTR encryption of `P = P_1 || … || P_{n-1} || P_n*` from the initial counter
block `T_1`:

    O_j = CIPH_K(T_j) for j = 1, 2, …, n
    C_j = P_j ⊕ O_j for j = 1, 2, …, n - 1
    C_n* = P_n* ⊕ MSB_u(O_n)

`xorBytes` XORs each (partial) block with the leading octets of its output block. CTR decryption
(`P_j = C_j ⊕ O_j`, `P_n* = C_n* ⊕ MSB_u(O_n)`) is the same function of `C`. -/
def encrypt (ciph : Block → Block) (T1 : Block) (P : ByteArray) : ByteArray :=
  (List.range ((P.size + 15) / 16)).foldl (fun C j =>
    C ++ xorBytes (slice P (16 * j) (16 * j + 16)) (toBytes (ciph (counter T1 j))))
    ByteArray.empty

end Aead.Spec.Ctr
