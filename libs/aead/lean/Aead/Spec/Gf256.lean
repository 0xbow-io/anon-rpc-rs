/-!
# The finite field GF(2^8) of FIPS 197 section 4

A byte `{b7 … b0}` is the polynomial `b7 x^7 + … + b1 x + b0` over GF(2) (equation 4.1), and a
`UInt8`'s bit `i` is the coefficient `b_i` (section 3.2's indices, decreasing left to right).
Multiplication is the product of the polynomials reduced modulo `m(x) = x^8 + x^4 + x^3 + x + 1`
(section 4.2), computed here on `Nat` as carry-less arithmetic.
-/

namespace Aead.Spec.Gf256

/-- Section 4.1: addition is the exclusive-or of the coefficients. -/
def add (a b : UInt8) : UInt8 := a ^^^ b

/-- The product of two polynomials over GF(2) of degree below 8, each a `Nat` whose bit `i` is the
coefficient of `x^i`: the exclusive-or of `a · x^i` over the set bits `i` of `b` (section 4.2 step
1, with "the individual coefficients ... reduced modulo 2"). -/
def clmul (a b : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => if b.testBit i then acc ^^^ (a <<< i) else acc) 0

/-- Equation 4.3's `m(x) = x^8 + x^4 + x^3 + x + 1`, the bits `1 0001 1011`. -/
def m : Nat := 0x11b

/-- The remainder of a polynomial of degree below 15 modulo `m(x)`: cancel each set coefficient
of `x^d`, `d` from 14 down to 8, with `m(x) · x^(d - 8)` (section 4.2 step 2). -/
def reduce (p : Nat) : Nat :=
  (List.range 7).foldl (fun acc k =>
    let d := 14 - k
    if acc.testBit d then acc ^^^ (m <<< (d - 8)) else acc) p

/-- Section 4.2's `b • c`: `b(x) c(x) mod m(x)` (equation 4.4). -/
def mul (b c : UInt8) : UInt8 := UInt8.ofNat (reduce (clmul b.toNat c.toNat))

/-- Section 4.2's `XTIMES(b)` (equation 4.5): `{b6 … b0 0}`, exclusive-or `{00011011}` when
`b7 = 1`. `Tables.xtimes_eq_mul` checks it is `b • {02}`. -/
def xtimes (b : UInt8) : UInt8 := if b >>> 7 = 0 then b <<< 1 else (b <<< 1) ^^^ 0x1b

/-- `b^n` under `•` for `n < 2^8`, by square-and-multiply over the bits of `n`. -/
def pow (b : UInt8) (n : Nat) : UInt8 :=
  ((List.range 8).foldl (fun (acc, sq) i => (if n.testBit i then mul acc sq else acc, mul sq sq))
    ((1 : UInt8), b)).1

/-- Section 4.4's multiplicative inverse, `b^{-1} = b^{254}` (equation 4.11). `{00}` has no
inverse; `b^{254}` of `{00}` is `{00}`. `Tables.mul_inv` checks equation 4.10, `b • b^{-1} = {01}`,
for every nonzero `b`. -/
def inv (b : UInt8) : UInt8 := pow b 254

end Aead.Spec.Gf256
