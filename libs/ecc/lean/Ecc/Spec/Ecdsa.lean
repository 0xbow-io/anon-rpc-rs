import Ecc.Spec.Ecdh

/-!
# ECDSA

FIPS 186-5 §6.4: ECDSA signature generation (§6.4.1) and verification (§6.4.2) over any
short Weierstrass curve with a prime-order base point, with the hash function a parameter. A hash
is a function from the message octets to `hashlen / 8` octets; FIPS 186-5's messages are bit
strings, and every caller here signs octet strings.

The per-message secret `k` is an input (§6.3): `signWith` takes it, and
`Ecc.Spec.Rfc6979` derives it deterministically (§6.3.2, Appendix A.3.3).
-/

namespace Ecc.Spec.Ecdsa

/-- `len(n)`: the bit length of a positive integer (FIPS 186-5 §2.2's `len`). -/
def bitLen (n : Nat) : Nat := Nat.log2 n + 1

/-- The inverse of `a` modulo `n` (FIPS 186-5 Appendix B.1, here by the extended Euclidean
algorithm that `Fp.inv` uses). `0` has no inverse, and this form returns `0` for it. -/
def invMod (n a : Nat) : Nat := Fp.euclid n n (a % n) 0 1 % n

/-- FIPS 186-5 §6.4.1 step 2 and §6.4.2 step 3, the integer `e` from the hash `H`: if
`len(n) ≥ hashlen`, `E = H`, otherwise `E` is the leftmost `len(n)` bits of `H`; then
Appendix B.2.1 converts `E` to an integer. RFC 6979 §2.3.2 `bits2int` is the same map. -/
def bitsToInt (n : Nat) (H : Bytes) : Nat :=
  let hashlen := 8 * H.length
  if bitLen n ≥ hashlen then octetsToInteger H
  else octetsToInteger H / 2 ^ (hashlen - bitLen n)

/-- An ECDSA signature `(r, s)`, FIPS 186-5 §6.4.1's output: two integers in `[1, n − 1]`. -/
structure Signature where
  /-- The integer `r`. -/
  r : Nat
  /-- The integer `s`. -/
  s : Nat
  deriving DecidableEq, Repr

variable (C : Curve)

/-- FIPS 186-5 §6.4.1 from step 4 on, given the hash `H` of the message and the per-message secret
`k`. `none` where the algorithm has no output: `d` or `k` outside `[1, n − 1]` (the inputs' and
§6.3's conditions), or `r = 0` or `s = 0` (step 11). A caller with a random `k` draws again;
`signDeterministic` takes RFC 6979's next candidate.
4. `k⁻¹ mod n`;
5. `R = [k]G`;
6–8. `r = x_R mod n`, the x-coordinate as an integer (SP 800-186 Appendix F.1);
9. `s = k⁻¹ (e + r d) mod n`. -/
def signDigestWith (d k : Nat) (H : Bytes) : Option Signature :=
  if d = 0 ∨ d ≥ C.n ∨ k = 0 ∨ k ≥ C.n then none
  else
    let e := bitsToInt C.n H
    match C.smul k C.g with
    | .infinity => none
    | .affine xR _ =>
      let r := xR.toInteger % C.n
      let s := invMod C.n k * (e + r * d) % C.n
      if r = 0 ∨ s = 0 then none else some ⟨r, s⟩

/-- FIPS 186-5 §6.4.1 with the hash function `hash`: step 1 computes `H = Hash(M)`, the rest is
`signDigestWith`. -/
def signWith (hash : Bytes → Bytes) (d k : Nat) (M : Bytes) : Option Signature :=
  signDigestWith C d k (hash M)

/-- FIPS 186-5 §6.4.2 ECDSA signature verification, given the hash `H` of the message and a
public key `Q` already validated as a point of `E(F_p)` (§6.4.2's precondition; SP 800-186
Appendix D.1, here `Curve.fullPublicKeyValidation`):
1. reject unless `r` and `s` lie in `[1, n − 1]`;
3. `e` from `H`;
4. `s⁻¹ mod n`;
5. `u = e s⁻¹ mod n` and `v = r s⁻¹ mod n`;
6. `R₁ = [u]G + [v]Q`, rejecting the identity;
7–9. accept exactly when `r = x_R mod n`. -/
def verifyDigest (Q : Point C.F) (H : Bytes) (sig : Signature) : Bool :=
  if sig.r = 0 ∨ sig.r ≥ C.n ∨ sig.s = 0 ∨ sig.s ≥ C.n then false
  else
    let e := bitsToInt C.n H
    let w := invMod C.n sig.s
    let u := e * w % C.n
    let v := sig.r * w % C.n
    match C.add (C.smul u C.g) (C.smul v Q) with
    | .infinity => false
    | .affine xR _ => sig.r == xR.toInteger % C.n

/-- FIPS 186-5 §6.4.2 with the hash function `hash`: step 2 computes `H = Hash(M)`. -/
def verify (hash : Bytes → Bytes) (Q : Point C.F) (M : Bytes) (sig : Signature) : Bool :=
  verifyDigest C Q (hash M) sig

/-- Verification with the public key as a SEC 1 octet string (SEC 1 v2.0 §4.1.4 step 1, the
form X.509 and TLS carry): §2.3.4 decoding, then SP 800-56A Rev. 3 §5.6.2.3.3 full public-key
validation, which FIPS 186-5 §6.4.2 says "should" precede verification, then `verify`. A key that
fails to decode or validate rejects the signature. -/
def verifyEncoded (hash : Bytes → Bytes) (key : Bytes) (M : Bytes) (sig : Signature) : Bool :=
  match C.decodePoint? key with
  | none => false
  | some P =>
    match C.fullPublicKeyValidation P.toCandidate with
    | none => false
    | some Q => verify C hash Q M sig

/-- SEC 1 v2.0 §4.1.3 step 7 and IEEE P1363's fixed-length form: `r ∥ s`, each as `⌈len(n)/8⌉`
octets (FIPS 186-5 Appendix B.2.3). -/
def encodeFixed (sig : Signature) : Bytes :=
  let l := (bitLen C.n + 7) / 8
  integerToOctets sig.r l ++ integerToOctets sig.s l

/-- The inverse of `encodeFixed`: exactly `2⌈len(n)/8⌉` octets, split in half. Range checks are
`verifyDigest`'s. -/
def decodeFixed? (b : Bytes) : Option Signature :=
  let l := (bitLen C.n + 7) / 8
  if b.length = 2 * l then some ⟨octetsToInteger (b.take l), octetsToInteger (b.drop l)⟩
  else none

end Ecc.Spec.Ecdsa
