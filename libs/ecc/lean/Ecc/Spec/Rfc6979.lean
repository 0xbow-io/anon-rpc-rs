import Ecc.Spec.Ecdsa

/-!
# Deterministic ECDSA nonces (RFC 6979)

RFC 6979 §3.2, the HMAC_DRBG-based generation of `k` from the private key `x` and the message
hash `h1`, which FIPS 186-5 §6.3.2 adopts as Appendix A.3.3. HMAC is a parameter (`hmac K m`,
key first) with output length `hlen` octets; RFC 6979 and FIPS 186-5 use HMAC with the hash that
hashed the message.

`q` is the order of the base point (FIPS 186-5's `n`) and `qlen = len(q)`.
-/

namespace Ecc.Spec.Rfc6979

open Ecdsa (bitLen bitsToInt)

/-- RFC 6979 §2.3.3 `int2octets`: `x` as `rlen = 8⌈qlen/8⌉` bits, big-endian. FIPS 186-5
Appendix B.2.3 is the same conversion. -/
def int2octets (q x : Nat) : Bytes := integerToOctets x ((bitLen q + 7) / 8)

/-- RFC 6979 §2.3.4 `bits2octets(b) = int2octets(bits2int(b) mod q)`. FIPS 186-5 Appendix B.2.4
"with modulus n" is the same conversion. -/
def bits2octets (q : Nat) (b : Bytes) : Bytes := int2octets q (bitsToInt q b % q)

/-- The bound on step h's candidates. RFC 6979 §3.2 loops until a candidate lies in `[1, q − 1]`,
and §3.4 continues the same loop when a candidate gives `r = 0` or `s = 0`. A uniform `qlen`-bit
candidate misses `[1, q − 1]` with probability at most `1/2` (`q ≥ 2^(qlen−1)`): about `2^−32`
for P-256 and below `2^−128` for P-384 and secp256k1. `r = 0` or `s = 0` has probability about
`2/q`, about `2^−256` a draw on secp256k1 and P-256. 64 failed draws in a row are therefore
unreachable in practice on those curves, and at the bound the generation returns `none`. -/
def maxCandidates : Nat := 64

/-- RFC 6979 §3.2 step h.2: `V = HMAC_K(V)` and `T = T ∥ V` until `T` has at least `qlen` bits.
The count of blocks is `⌈qlen / (8 hlen)⌉`, fixed by `q` and `hlen`. -/
def fillT (hmac : Bytes → Bytes → Bytes) (K : Bytes) : Nat → Bytes → Bytes → Bytes × Bytes
  | 0, V, T => (V, T)
  | blocks + 1, V, T =>
    let V := hmac K V
    fillT hmac K blocks V (T ++ V)

/-- RFC 6979 §3.2 step h: up to `fuel` candidates from the state `(K, V)`:
1. `T` empty;
2. `fillT`;
3. `k = bits2int(T)`. If `k ∈ [1, q − 1]` and `use k` has a result (for ECDSA, a signature with
   `r ≠ 0` and `s ≠ 0`, §3.4), that is the result. Otherwise `K = HMAC_K(V ∥ 0x00)`,
   `V = HMAC_K(V)` and loop. -/
def candidates {α : Type} (hmac : Bytes → Bytes → Bytes) (hlen q : Nat) (use : Nat → Option α) :
    Nat → Bytes → Bytes → Option α
  | 0, _, _ => none
  | fuel + 1, K, V =>
    let (V, T) := fillT hmac K ((bitLen q + 8 * hlen - 1) / (8 * hlen)) V []
    let k := bitsToInt q T
    match (if 1 ≤ k ∧ k < q then use k else none) with
    | some a => some a
    | none =>
      let K := hmac K (V ++ [0x00])
      let V := hmac K V
      candidates hmac hlen q use fuel K V

/-- RFC 6979 §3.2 for private key `x` and message hash `h1` (step a's output), with the first
candidate `k` that `use` accepts as the result:
* b. `V = 0x01 0x01 … 0x01`, `hlen` octets;
* c. `K = 0x00 0x00 … 0x00`, `hlen` octets;
* d. `K = HMAC_K(V ∥ 0x00 ∥ int2octets(x) ∥ bits2octets(h1))`;
* e. `V = HMAC_K(V)`;
* f. `K = HMAC_K(V ∥ 0x01 ∥ int2octets(x) ∥ bits2octets(h1))`;
* g. `V = HMAC_K(V)`;
* h. `candidates`.
No additional data `k'` (§3.6) is taken. `none` for `hlen = 0`, where step h never ends, and at
`maxCandidates`. -/
def generate {α : Type} (hmac : Bytes → Bytes → Bytes) (hlen q x : Nat) (h1 : Bytes)
    (use : Nat → Option α) : Option α :=
  if hlen = 0 then none
  else
    let seed := int2octets q x ++ bits2octets q h1
    let V := List.replicate hlen (0x01 : UInt8)
    let K := List.replicate hlen (0x00 : UInt8)
    let K := hmac K (V ++ [0x00] ++ seed)
    let V := hmac K V
    let K := hmac K (V ++ [0x01] ++ seed)
    let V := hmac K V
    candidates hmac hlen q use maxCandidates K V

/-- RFC 6979 §3.2's first `k`, the first candidate in `[1, q − 1]`. -/
def generateK (hmac : Bytes → Bytes → Bytes) (hlen q x : Nat) (h1 : Bytes) : Option Nat :=
  generate hmac hlen q x h1 some

end Ecc.Spec.Rfc6979

namespace Ecc.Spec.Ecdsa

/-- Deterministic ECDSA (FIPS 186-5 §6.3.2 and §6.4.1, RFC 6979 §3.2 and §3.4): HMAC over the
same hash that hashes the message, and the first RFC 6979 candidate `k` for which
`signDigestWith` gives a signature. A `k` that gives `r = 0` or `s = 0` continues RFC 6979's loop
(§3.4), as FIPS 186-5 §6.3.2 defers to RFC 6979. `none` for `d` outside `[1, n − 1]`, and at
`Rfc6979.maxCandidates`. -/
def signDeterministic (C : Curve) (hash : Bytes → Bytes) (hmac : Bytes → Bytes → Bytes)
    (hlen d : Nat) (M : Bytes) : Option Signature :=
  if d = 0 ∨ d ≥ C.n then none
  else
    let H := hash M
    Rfc6979.generate hmac hlen C.n d H (signDigestWith C d · H)

end Ecc.Spec.Ecdsa
