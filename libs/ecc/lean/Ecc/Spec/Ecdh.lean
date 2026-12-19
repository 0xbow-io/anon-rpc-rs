import Ecc.Spec.Sec1

/-!
# Public-key validation and the ECC CDH primitive

SP 800-56A Rev. 3 §5.6.2.3.3 (full) and §5.6.2.3.4 (partial) public-key validation, which
SEC 1 v2.0 §3.2.2.1 states in the same four steps, and the ECC CDH primitive of SP 800-56A Rev. 3
§5.7.1.2 (SEC 1 v2.0 §3.3.1 is the same primitive for `h = 1`, and §3.3.2 with `h` for any `h`).
Key pairs are SEC 1 v2.0 §3.2.1's: a private key `d ∈ [1, n − 1]` and `Q = dG`.
-/

namespace Ecc.Spec

/-- A point of `E(F_p)` as a candidate public key with integer coordinates (SEC 1 v2.0 §2.3.9
Field-Element-to-Integer), for the validation routines. -/
def Point.toCandidate {p : Nat} [NeZero p] : Point (Fp p) → Point Nat
  | .infinity => .infinity
  | .affine x y => .affine x.toInteger y.toInteger

namespace Curve

variable (C : Curve)

/-- SEC 1 v2.0 §3.2.1 Elliptic Curve Key Pair Generation Primitive, action 2: `Q = dG`. -/
def publicKey (d : Nat) : Point C.F := C.smul d C.g

/-- SP 800-56A Rev. 3 §5.6.2.3.4 ECC Partial Public-Key Validation Routine, on a candidate key
whose coordinates are integers:
1. `Q` is not the identity element `O`;
2. `x_Q` and `y_Q` lie in `[0, p − 1]`;
3. `(y_Q)² = ((x_Q)³ + a x_Q + b) mod p`.
On success the result is `Q` as a point of `E(F_p)`, otherwise `none`. -/
def partialPublicKeyValidation : Point Nat → Option (Point C.F)
  | .infinity => none
  | .affine x y =>
    if hx : x < C.p then
      if hy : y < C.p then
        if C.satisfiesEquation ⟨x, hx⟩ ⟨y, hy⟩ then some (.affine ⟨x, hx⟩ ⟨y, hy⟩) else none
      else none
    else none

/-- SP 800-56A Rev. 3 §5.6.2.3.3 ECC Full Public-Key Validation Routine (SEC 1 v2.0 §3.2.2.1):
steps 1 to 3 of `partialPublicKeyValidation`, then step 4, `nQ = O`. SEC 1 notes that step 4
follows from steps 1 to 3 when `h = 1`; it is computed here regardless. -/
def fullPublicKeyValidation (Q : Point Nat) : Option (Point C.F) :=
  match C.partialPublicKeyValidation Q with
  | none => none
  | some P => if C.smul C.n P = .infinity then some P else none

/-- SP 800-56A Rev. 3 §5.7.1.2 ECC CDH primitive, own private key `d_A` and the other party's
public key `Q_B`:
1. `P = h d_A Q_B`;
2. if `P = O`, output an error (`none`);
3. otherwise `z = x_P`, converted to the byte string `Z` by Appendix C.2 (`Fp.toOctets`).
The primitive assumes `Q_B` has been validated (§5.6.2.3.3), as `ecdh?` does. -/
def cdh? (dA : Nat) (QB : Point C.F) : Option Bytes :=
  match C.smul (C.h * dA) QB with
  | .infinity => none
  | .affine x _ => some (Fp.toOctets x)

/-- ECDH with a peer public key received as a SEC 1 octet string: SEC 1 v2.0 §2.3.4 decoding
(`decodePoint?`), SP 800-56A Rev. 3 §5.6.2.3.3 full validation of the decoded key, then the
§5.7.1.2 CDH primitive. `none` is "invalid" or the primitive's error. -/
def ecdh? (dA : Nat) (QB : Bytes) : Option Bytes :=
  match C.decodePoint? QB with
  | none => none
  | some P =>
    match C.fullPublicKeyValidation P.toCandidate with
    | none => none
    | some Q => C.cdh? dA Q

end Curve

end Ecc.Spec
