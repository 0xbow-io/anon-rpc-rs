import XwingMlkem.Spec.MlKem.KPke

/-!
# ML-KEM

FIPS 203 §6, the internal algorithms, and §7, the input checks that ML-KEM.Encaps and
ML-KEM.Decaps require. The randomized wrappers ML-KEM.KeyGen and ML-KEM.Encaps (Algorithms 19
and 20) differ from the internal algorithms only in drawing `d`, `z` and `m` from an approved
RBG, so this spec takes that randomness as input.
-/

namespace XwingMlkem.Spec.MlKem

open XwingMlkem.Spec

/-- FIPS 203 Algorithm 16 ML-KEM.KeyGen_internal(d, z): the encapsulation key `ek` of
`384k + 32` bytes and the decapsulation key `dk = dk_PKE‖ek‖H(ek)‖z` of `768k + 96` bytes, from
two 32-byte seeds. -/
def KeyGen_internal (P : ParamSet) (d z : Bytes) : Option (Bytes × Bytes) := do
  let (ekPKE, dkPKE) ← KPKE.KeyGen P d
  let ek := ekPKE
  let dk := dkPKE ++ ek ++ H ek ++ z
  return (ek, dk)

/-- FIPS 203 Algorithm 17 ML-KEM.Encaps_internal(ek, m): the 32-byte shared secret `K` and the
ciphertext `c`, from the encapsulation key and 32 bytes of randomness. -/
def Encaps_internal (P : ParamSet) (ek m : Bytes) : Option (Bytes × Bytes) := do
  let (K, r) := G (m ++ H ek)
  let c ← KPKE.Encrypt P ek m r
  return (K, c)

/-- FIPS 203 Algorithm 18 ML-KEM.Decaps_internal(dk, c): the 32-byte shared secret. Decrypts,
re-encrypts, and on a ciphertext mismatch returns the implicit-rejection key `K̄ = J(z‖c)`. -/
def Decaps_internal (P : ParamSet) (dk c : Bytes) : Option Bytes := do
  let dkPKE := slice dk 0 (384 * P.k)
  let ekPKE := slice dk (384 * P.k) (768 * P.k + 32)
  let h := slice dk (768 * P.k + 32) (768 * P.k + 64)
  let z := slice dk (768 * P.k + 64) (768 * P.k + 96)
  let m' := KPKE.Decrypt P dkPKE c
  let (K', r') := G (m' ++ h)
  let Kbar := J (z ++ c)
  let c' ← KPKE.Encrypt P ekPKE m' r'
  return if c != c' then Kbar else K'

/-- FIPS 203 §7.2 encapsulation key check: the type check (`ek` has `384k + 32` bytes) and the
modulus check (7.1), `ByteEncode₁₂(ByteDecode₁₂(ek[0 : 384k])) = ek[0 : 384k]`, which holds
exactly when every encoded coefficient is below `q`. -/
def encapsKeyCheck (P : ParamSet) (ek : Bytes) : Bool :=
  ek.length == P.ekLen &&
    let test := ByteEncode12Vec (ByteDecode12Vec P.k (slice ek 0 (384 * P.k)))
    test == slice ek 0 (384 * P.k)

/-- FIPS 203 §7.3 checks 2 and 3 on the decapsulation key alone: the type check (`dk` has
`768k + 96` bytes) and the hash check (7.2), `H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]`.
§7.3 lets this part be done once per key rather than per decapsulation. -/
def decapsKeyCheck (P : ParamSet) (dk : Bytes) : Bool :=
  dk.length == P.dkLen &&
    let test := H (slice dk (384 * P.k) (768 * P.k + 32))
    test == slice dk (768 * P.k + 32) (768 * P.k + 64)

/-- FIPS 203 §7.3 decapsulation input check: the ciphertext type check (`c` has
`32(d_u k + d_v)` bytes) and `decapsKeyCheck`. -/
def decapsInputCheck (P : ParamSet) (dk c : Bytes) : Bool :=
  c.length == P.ctLen && decapsKeyCheck P dk

/-- FIPS 203 Algorithm 20 ML-KEM.Encaps(ek) with its randomness `m` as input, run only on an
encapsulation key that passes the §7.2 check: `none` when the check fails. -/
def Encaps (P : ParamSet) (ek m : Bytes) : Option (Bytes × Bytes) :=
  if encapsKeyCheck P ek then Encaps_internal P ek m else none

/-- FIPS 203 Algorithm 21 ML-KEM.Decaps(dk, c), run only on inputs that pass the §7.3 check:
`none` when the check fails. -/
def Decaps (P : ParamSet) (dk c : Bytes) : Option Bytes :=
  if decapsInputCheck P dk c then Decaps_internal P dk c else none

end XwingMlkem.Spec.MlKem
