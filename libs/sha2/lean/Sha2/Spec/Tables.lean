import Sha2.Spec.Sha256
import Sha2.Spec.Sha512

/-!
# The printed tables against the text's own derivations

FIPS 180-4 says where each printed constant comes from. These theorems recompute them and check
the printed tables, by `decide` in the kernel:

- section 4.2.2: `K^{256}` is "the first thirty-two bits of the fractional parts of the cube roots
  of the first sixty-four prime numbers";
- section 4.2.3: `K^{512}` is "the first sixty-four bits of the fractional parts of the cube roots
  of the first eighty prime numbers";
- section 5.3.3: SHA-256's `H^(0)` is the first 32 bits of the fractional parts of the square roots
  of the first eight primes; section 5.3.5: SHA-512's, the first 64 bits of the same;
- section 5.3.4: SHA-384's `H^(0)` is the first 64 bits of the fractional parts of the square roots
  of the ninth through sixteenth primes;
- section 5.3.6's example: "SHA-512/256" is the bytes `53 48 41 2D 35 31 32 2F 32 35 36`.

Two more of the text's statements are checked by the compiled vector runner instead, because the
kernel's evaluation of `Array` concatenation over a 512- or 1024-bit padded message needs more
than 4 GB: that section 5.3.6's IV generation function gives the IVs printed in sections 5.3.6.1
and 5.3.6.2 (`vectors/fips180-text.txt`, `sha512-iv` lines), and section 5.1's padding of "abc"
(the NIST examples' block contents, `vectors/fips180-examples.txt`, `*-blocks` lines).

The first `b` bits of the fractional part of a real `r` are `⌊r · 2^b⌋ mod 2^b`, and for a prime
`p`, `⌊∛p · 2^b⌋ = ⌊∛(p · 2^{3b})⌋` and `⌊√p · 2^b⌋ = ⌊√(p · 2^{2b})⌋`, integer roots.
SHA-224's `H^(0)` (section 5.3.2) states no derivation, so it has no check here.
-/

namespace Sha2.Spec.Tables

open Sha2.Spec

/-- `n` is prime: at least 2 and no divisor in `[2, n)`. -/
def isPrime (n : Nat) : Bool := 2 ≤ n && (List.range' 2 (n - 2)).all (n % · ≠ 0)

/-- The primes below 410, in increasing order: the first eighty primes (the 80th is 409). -/
def primes : List Nat := (List.range 410).filter isPrime

/-- `⌊n^(1/k)⌋` for `n < 2^(k · bits)`, found bit by bit from bit `bits - 1` down: `r` is the
root's bits chosen so far, and bit `i` is set when the root with it still has `k`-th power at most
`n`. -/
def rootBits (k n : Nat) : (i : Nat) → (r : Nat) → Nat
  | 0, r => r
  | i + 1, r => if (r + 2 ^ i) ^ k ≤ n then rootBits k n i (r + 2 ^ i) else rootBits k n i r

/-- The integer `k`-th root `⌊n^(1/k)⌋`. -/
def iroot (k n : Nat) : Nat := rootBits k n (n.log2 / k + 1) 0

/-- The first `b` bits of the fractional part of the `k`-th root of `p`. -/
def fracRootBits (k b p : Nat) : Nat := iroot k (p * 2 ^ (k * b)) % 2 ^ b

theorem primes_length : primes.length = 80 := by decide +kernel

/-- Section 4.2.2. -/
theorem K256_eq_cubeRoots :
    Sha256.K = Vector.ofFn fun t => UInt32.ofNat (fracRootBits 3 32 (primes.getD t.val 0)) := by
  decide +kernel

/-- Section 4.2.3. -/
theorem K512_eq_cubeRoots :
    Sha512.K = Vector.ofFn fun t => UInt64.ofNat (fracRootBits 3 64 (primes.getD t.val 0)) := by
  decide +kernel

/-- Section 5.3.3. -/
theorem H0_256_eq_squareRoots :
    Sha256.H0_256 =
      Vector.ofFn fun i => UInt32.ofNat (fracRootBits 2 32 (primes.getD i.val 0)) := by
  decide +kernel

/-- Section 5.3.5. -/
theorem H0_512_eq_squareRoots :
    Sha512.H0_512 =
      Vector.ofFn fun i => UInt64.ofNat (fracRootBits 2 64 (primes.getD i.val 0)) := by
  decide +kernel

/-- Section 5.3.4. -/
theorem H0_384_eq_squareRoots :
    Sha512.H0_384 =
      Vector.ofFn fun i => UInt64.ofNat (fracRootBits 2 64 (primes.getD (i.val + 8) 0)) := by
  decide +kernel

/-- Section 5.3.6's example: "SHA-512/256" is `53 48 41 2D 35 31 32 2F 32 35 36`. -/
theorem ivName_256 :
    Sha512.ivName 256 = Bits.ofBytes ⟨#[0x53, 0x48, 0x41, 0x2D, 0x35, 0x31, 0x32, 0x2F, 0x32,
      0x35, 0x36]⟩ := by
  decide +kernel

end Sha2.Spec.Tables
