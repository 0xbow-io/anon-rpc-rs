import Mathlib.Tactic

/-!
# Carry-less multiplication on natural numbers

A natural number stands for the polynomial over GF(2) whose coefficient of `x^i` is its bit `i`.
`clmul n a b` is the product of the polynomials of `a mod 2^n` and `b`: the exclusive-or of
`b · x^i` over the set bits `i < n` of `a`. GHASH's soft and PMULL backends and the x86-64
PCLMULQDQ backend all compute this product on 64-bit halves, and SP 800-38D's multiplication
(section 6.3) is this product reduced modulo `x^128 + x^7 + x^2 + x + 1` in reflected bit order.
-/

namespace AesGcm.Clmul

/-- The carry-less product of the low `n` bits of `a` with `b`. -/
def clmul (n a b : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if a.testBit i then acc ^^^ (b <<< i) else acc) 0

end AesGcm.Clmul
