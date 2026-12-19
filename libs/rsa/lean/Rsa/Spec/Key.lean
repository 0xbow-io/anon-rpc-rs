/-!
# The RSA public key (RFC 8017 section 3.1)

Verification needs only the public key. Section 3.1 states what makes a public key valid: the
modulus `n` is a product of `u ≥ 2` distinct odd primes, and the public exponent `e` is an
integer with `3 ≤ e ≤ n - 1` and `GCD(e, λ(n)) = 1`. A verifier holding only `(n, e)` can't test
primality or `λ(n)`, so `PublicKey.check` tests what the public values decide: `n` is odd (a
product of odd primes), `3 ≤ e ≤ n - 1`, and `e` is odd (`λ(n)` is the least common multiple of
the even numbers `r_i - 1`, so a `GCD` of 1 needs an odd `e`).
-/

namespace Rsa.Spec

/-- An RSA public key `(n, e)` (section 3.1): the RSA modulus `n` and the RSA public exponent
`e`, both nonnegative integers. -/
structure PublicKey where
  n : Nat
  e : Nat
  deriving Repr, BEq, DecidableEq

/-- The length in bits of a nonnegative integer: 0 for 0, otherwise the position of its most
significant one bit plus one. -/
def bitLength (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

namespace PublicKey

/-- `modBits`, the length in bits of the modulus `n` (sections 8.1.2 and 8.2.2). -/
def modBits (K : PublicKey) : Nat := bitLength K.n

/-- `k`, the length in octets of the modulus `n` (section 2's notation; sections 8.1.2 and
8.2.2, "where k is the length in octets of the RSA modulus n"). -/
def k (K : PublicKey) : Nat := (K.modBits + 7) / 8

end PublicKey

/-- Why a public key fails section 3.1's checks on `(n, e)`. -/
inductive KeyError where
  /-- `n` is even, so it isn't a product of odd primes. -/
  | modulusEven
  /-- `e < 3`. -/
  | exponentTooSmall
  /-- `e > n - 1`. -/
  | exponentTooLarge
  /-- `e` is even, so `GCD(e, λ(n)) ≠ 1`. -/
  | exponentEven
  deriving Repr, BEq, DecidableEq

/-- Section 3.1's conditions that `(n, e)` alone decides, checked in this order: `n` odd,
`3 ≤ e`, `e ≤ n - 1`, `e` odd. -/
def PublicKey.check (K : PublicKey) : Except KeyError Unit := do
  if K.n % 2 = 0 then throw .modulusEven
  if K.e < 3 then throw .exponentTooSmall
  if K.e > K.n - 1 then throw .exponentTooLarge
  if K.e % 2 = 0 then throw .exponentEven
  pure ()

end Rsa.Spec
