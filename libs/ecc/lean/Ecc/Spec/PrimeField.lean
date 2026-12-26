import Ecc.Spec.Bytes

/-!
# The prime field `F_p`, generic over its modulus

SEC 1 v2.0 §2.1.1 represents `F_p` by the integers `{0, 1, …, p − 1}` with addition and
multiplication modulo `p`, and defines the negative, the inverse, subtraction and division from
them. Every curve's base field and scalar field is `Fp` at that curve's modulus.

The modulus is a parameter, not a hypothesis: `inv` and `sqrt?` meet SEC 1's definitions only for
an odd prime `p` (and `sqrt?` only for `p ≡ 3 (mod 4)`), which each curve instance states.
-/

namespace Ecc.Spec

/-- An element of `F_p`: SEC 1 v2.0 §2.1.1's integer in `[0, p − 1]`. -/
structure Fp (p : Nat) where
  val : Nat
  isLt : val < p
  deriving DecidableEq

namespace Fp

variable {p : Nat} [NeZero p]

/-- The element congruent to the integer `a` modulo `p` (SEC 1 v2.0 §2.1.1: "the remainder when
the integer is divided by `p`"). -/
def ofNat (a : Nat) : Fp p := ⟨a % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p))⟩

instance : OfNat (Fp p) n := ⟨ofNat n⟩

/-- SEC 1 v2.0 §2.1.1 Addition: the remainder of `a + b` divided by `p`. -/
def add (a b : Fp p) : Fp p := ofNat (a.val + b.val)

/-- SEC 1 v2.0 §2.1.1 Multiplication: the remainder of `ab` divided by `p`. -/
def mul (a b : Fp p) : Fp p := ofNat (a.val * b.val)

/-- SEC 1 v2.0 §2.1.1 Additive inverse: the unique `x` with `a + x ≡ 0 (mod p)`. -/
def neg (a : Fp p) : Fp p := ofNat (p - a.val)

/-- SEC 1 v2.0 §2.1.1: `a − b` is `a + (−b) mod p`. -/
def sub (a b : Fp p) : Fp p := add a (neg b)

instance : Add (Fp p) := ⟨add⟩
instance : Mul (Fp p) := ⟨mul⟩
instance : Neg (Fp p) := ⟨neg⟩
instance : Sub (Fp p) := ⟨sub⟩

/-- `a ^ e` by squaring: `a^(2k) = (a^k)^2` and `a^(2k+1) = (a^k)^2 a`, with `a^0 = 1`. -/
def pow (a : Fp p) (e : Nat) : Fp p :=
  if e = 0 then 1
  else
    let half := pow a (e / 2)
    let sq := half * half
    if e % 2 = 1 then sq * a else sq
termination_by e
decreasing_by omega

/-- The extended Euclidean algorithm on `(r, r')`, started from `(p, a)` with `(s, s') = (0, 1)`,
keeping only the coefficients of `a` and keeping them modulo `p`. Every step preserves
`s a ≡ r` and `s' a ≡ r' (mod p)`, so once `r'` reaches `0`, `r = gcd(p, a)` and `s a ≡ r`. -/
def euclid (p r r' s s' : Nat) : Nat :=
  if _h : r' = 0 then s
  else euclid p r' (r % r') s' ((s + p - r / r' * s' % p) % p)
termination_by r'
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- SEC 1 v2.0 §2.1.1 Multiplicative inverse: the unique `x` with `ax ≡ 1 (mod p)` for `a ≠ 0`,
"calculated using the extended Euclidean algorithm" as SEC 1 suggests. For prime `p` and `a ≠ 0`
the gcd is `1`. SEC 1 leaves the inverse of `0` undefined, and this form returns `0` for it. -/
def inv (a : Fp p) : Fp p := ofNat (euclid p p a.val 0 1)

/-- SEC 1 v2.0 §2.1.1: `a / b` is `a (b⁻¹) mod p`. -/
def div (a b : Fp p) : Fp p := a * inv b

/-- A square root of `a`, as SEC 1 v2.0 §2.3.4 action 2.4.1 asks for: some `β` with
`β² ≡ a (mod p)`, or `none` when `a` has no square root modulo `p`. For a prime `p ≡ 3 (mod 4)`
the candidate `a^((p+1)/4)` squares to `a` exactly when `a` is a square, so checking the candidate
decides both cases. -/
def sqrt? (a : Fp p) : Option (Fp p) :=
  let β := pow a ((p + 1) / 4)
  if β * β = a then some β else none

/-- The octet length of an element: SEC 1 v2.0 §2.3.5's `mlen = ⌈(log₂ p)/8⌉`. For `p` not a
power of two, `⌈log₂ p⌉` is `p`'s bit length `⌊log₂ p⌋ + 1`, and `(bits + 7) / 8` rounds its
eighth up. -/
def byteLen (p : Nat) : Nat := (Nat.log2 p + 1 + 7) / 8

/-- SEC 1 v2.0 §2.3.5 Field-Element-to-Octet-String Conversion, action 1 (`q = p` odd prime):
§2.3.7 applied to the integer `a` with `mlen = byteLen p`. SP 800-56A Rev. 3 Appendix C.2 is the
same conversion. -/
def toOctets (a : Fp p) : Bytes := integerToOctets a.val (byteLen p)

/-- SEC 1 v2.0 §2.3.9 Field-Element-to-Integer Conversion, action 1: for `q = p` the element is
already the integer. SP 800-56A Rev. 3 Appendix C.3 is the same conversion. -/
def toInteger (a : Fp p) : Nat := a.val

/-- SEC 1 v2.0 §2.3.6 Octet-String-to-Field-Element Conversion, action 1: §2.3.8's integer,
"invalid" (`none`) unless it lies in `[0, p − 1]`. SEC 1's input is `mlen` octets long, which the
caller has checked. -/
def ofOctets? (M : Bytes) : Option (Fp p) :=
  let a := octetsToInteger M
  if h : a < p then some ⟨a, h⟩ else none

end Fp

end Ecc.Spec
