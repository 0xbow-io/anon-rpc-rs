/-!
# Bit strings (FIPS 202 section 2.3) and their byte form (FIPS 202 Appendix B.1)

FIPS 202 specifies every function on bit strings. Appendix B.1 fixes how a byte string becomes a
bit string: byte `i` supplies bits `8i` to `8i+7`, least significant bit first.
-/

namespace Keccak.Spec

/-- A bit string (FIPS 202 section 2.3): element `i` is the string's bit `S[i]`, so `len(S)` is
`S.size` and `X || Y` is `X ++ Y`. -/
abbrev Bits := Array Bool

namespace Bits

/-- `0^s`, the string of `s` zeros (FIPS 202 section 2.3). -/
def zeros (s : Nat) : Bits := Array.replicate s false

/-- `Trunc_s(X)`, the first `s` bits of `X` (FIPS 202 section 2.3). The standard uses it only for
`s ≤ len(X)`. -/
def trunc (s : Nat) (X : Bits) : Bits := X.extract 0 s

end Bits

/-- FIPS 202 Algorithm 10, `h2b(H, n)`, from step 2b on: `H` is given as its bytes
`h_0, …, h_{m-1}`, the values steps 1 and 2a read from the hexadecimal digits. Step 2b writes
`h_i = Σ_j b_ij·2^j`, step 3 sets `T[8i+j] = b_ij`, and step 4 returns `Trunc_n(T)`. -/
def h2b (H : ByteArray) (n : Nat) : Bits :=
  let T : Bits := Array.ofFn (n := 8 * H.size) fun k =>
    (H[k.val / 8]'(by have := k.isLt; omega)).toNat.testBit (k.val % 8)
  Bits.trunc n T

/-- FIPS 202 Algorithm 11, `b2h(S)`, up to the bytes that step 4b writes as hexadecimal digits:
step 1 sets `n = len(S)`, step 2 sets `T = S || 0^(-n mod 8)` and `m = ⌈n/8⌉`, and steps 3 and 4a
set `h_i = Σ_j T[8i+j]·2^j`. -/
def b2h (S : Bits) : ByteArray :=
  let n := S.size
  let T := S ++ Bits.zeros ((-(n : Int)) % 8).toNat
  let m := T.size / 8
  ByteArray.mk <| Array.ofFn (n := m) fun i =>
    UInt8.ofNat <| (List.range 8).foldl
      (fun acc j => acc + if T.getD (8 * i.val + j) false then 2 ^ j else 0) 0

end Keccak.Spec
