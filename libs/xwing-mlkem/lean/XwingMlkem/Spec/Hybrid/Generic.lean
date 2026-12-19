import XwingMlkem.Spec.Bytes

/-!
# Generic hybrid KEM frameworks

`draft-irtf-cfrg-hybrid-kems-12`, the framework that `draft-irtf-cfrg-concrete-hybrid-kems-04`
instantiates (its [HYBRID-KEMS] reference): the component interfaces of §4, the nominal-group
subroutines of §5.1.1, the combiners of §5.1.3, the CG framework of §5.5, and the deterministic
encapsulation of Appendix A, which the test vectors use.

Every algorithm returns `Option`: `none` is the drafts' error, raised by `split` on a wrong
length (§3), by a nominal group's `Exp` on an invalid element (§4.2), by `RandomScalar`'s
rejection sampling running out of seed (concrete draft §3.1.1), by `ElementToSharedSecret` on
an element without one, or by a component KEM.
-/

namespace XwingMlkem.Spec.Hybrid

open XwingMlkem.Spec

/-- §4.1: a KEM's deterministic algorithms and its constants, with Appendix A's derandomized
encapsulation. -/
structure Kem where
  /-- Seed length. -/
  Nseed : Nat
  /-- Encapsulation key length. -/
  Nek : Nat
  /-- Decapsulation key length. -/
  Ndk : Nat
  /-- Ciphertext length. -/
  Nct : Nat
  /-- Shared secret length. -/
  Nss : Nat
  /-- Appendix A: the randomness length of `EncapsDerand`. -/
  Nrandom : Nat
  /-- `DeriveKeyPair(seed) -> (dk, ek)`. -/
  DeriveKeyPair : Bytes → Option (Bytes × Bytes)
  /-- Appendix A `EncapsDerand(ek, randomness) -> (shared_secret, ct)`. -/
  EncapsDerand : Bytes → Bytes → Option (Bytes × Bytes)
  /-- `Decaps(dk, ct) -> ss`. -/
  Decaps : Bytes → Bytes → Option Bytes

/-- §4.2: a nominal group. Scalars are byte strings of `Nscalar` bytes, in the representation
the concrete group fixes (concrete draft §3.1: big-endian integers for the NIST curves, the
X25519 scalar bytes for Curve25519). -/
structure NominalGroup where
  /-- Seed length, the input of `RandomScalar`. -/
  Nseed : Nat
  /-- Scalar length. -/
  Nscalar : Nat
  /-- Serialized element length. -/
  Nelem : Nat
  /-- Shared secret length. -/
  Nss : Nat
  /-- The basis element `g`. -/
  g : Bytes
  /-- `Exp(p, x) -> q`, an error on an invalid element `p`. -/
  Exp : Bytes → Bytes → Option Bytes
  /-- `RandomScalar(seed) -> k`. -/
  RandomScalar : Bytes → Option Bytes
  /-- `ElementToSharedSecret(P) -> ss`, an error where `P` has no shared secret (for the NIST
  curves, a byte string that is not a valid element). -/
  ElementToSharedSecret : Bytes → Option Bytes

/-- §3 `split(N1, N2, x)`: the first `N1` and last `N2` bytes of `x`, an error unless `x` has
exactly `N1 + N2` bytes. -/
def split (N1 N2 : Nat) (x : Bytes) : Option (Bytes × Bytes) :=
  if x.length == N1 + N2 then some (x.take N1, x.drop N1) else none

/-- §5: the components of a hybrid KEM built on a nominal group, with the PRG of §4.3 (output
`KEM_PQ.Nseed + Group_T.Nseed` bytes), the KDF of §4.4 and the label. -/
structure GroupHybrid where
  KEM_PQ : Kem
  Group_T : NominalGroup
  /-- `PRG(seed) -> output`, of `PRG.Nout = KEM_PQ.Nseed + Group_T.Nseed` bytes. -/
  PRG : Bytes → Bytes
  /-- `KDF(input) -> output`. -/
  KDF : Bytes → Bytes
  Label : Bytes

namespace GroupHybrid

variable (H : GroupHybrid)

/-- §5: `KEM_H.Nek = KEM_PQ.Nek + Group_T.Nelem`. -/
def Nek : Nat := H.KEM_PQ.Nek + H.Group_T.Nelem

/-- §5: `KEM_H.Nct = KEM_PQ.Nct + Group_T.Nelem`. -/
def Nct : Nat := H.KEM_PQ.Nct + H.Group_T.Nelem

/-- The expanded decapsulation key, in §5.1.1's order `(ek_PQ, ek_T, dk_PQ, dk_T)`. -/
structure Expanded where
  ek_PQ : Bytes
  ek_T : Bytes
  dk_PQ : Bytes
  dk_T : Bytes

/-- §5.1.1 `expandDecapsKeyG(seed)`. -/
def expandDecapsKeyG (seed : Bytes) : Option Expanded := do
  let seed_full := H.PRG seed
  let (seed_PQ, seed_T) ← split H.KEM_PQ.Nseed H.Group_T.Nseed seed_full
  let (dk_PQ, ek_PQ) ← H.KEM_PQ.DeriveKeyPair seed_PQ
  let dk_T ← H.Group_T.RandomScalar seed_T
  let ek_T ← H.Group_T.Exp H.Group_T.g dk_T
  return { ek_PQ, ek_T, dk_PQ, dk_T }

/-- §5.1.1 `prepareEncapsG(ek_PQ, ek_T)` derandomized as Appendix A says: the PQ KEM's
`EncapsDerand` takes the first `KEM_PQ.Nrandom` bytes of `randomness`, and `RandomScalar` takes
the final `Group_T.Nseed` bytes in place of `random(Group_T.Nseed)`. Returns
`(ss_PQ, ss_T, ct_PQ, ct_T)`. -/
def prepareEncapsGDerand (ek_PQ ek_T randomness : Bytes) :
    Option (Bytes × Bytes × Bytes × Bytes) := do
  let (rand_PQ, rand_T) ← split H.KEM_PQ.Nrandom H.Group_T.Nseed randomness
  let (ss_PQ, ct_PQ) ← H.KEM_PQ.EncapsDerand ek_PQ rand_PQ
  let sk_E ← H.Group_T.RandomScalar rand_T
  let ct_T ← H.Group_T.Exp H.Group_T.g sk_E
  let ss_T ← H.Group_T.ElementToSharedSecret (← H.Group_T.Exp ek_T sk_E)
  return (ss_PQ, ss_T, ct_PQ, ct_T)

/-- §5.1.1 `prepareDecapsG(ct_PQ, ct_T, dk_PQ, dk_T)`. -/
def prepareDecapsG (ct_PQ ct_T dk_PQ dk_T : Bytes) : Option (Bytes × Bytes) := do
  let ss_PQ ← H.KEM_PQ.Decaps dk_PQ ct_PQ
  let ss_T ← H.Group_T.ElementToSharedSecret (← H.Group_T.Exp ct_T dk_T)
  return (ss_PQ, ss_T)

/-- §5.1.3 `UniversalCombiner(ss_PQ, ss_T, ct_PQ, ct_T, ek_PQ, ek_T, label)`. -/
def UniversalCombiner (ss_PQ ss_T ct_PQ ct_T ek_PQ ek_T label : Bytes) : Bytes :=
  H.KDF (ss_PQ ++ ss_T ++ ct_PQ ++ ct_T ++ ek_PQ ++ ek_T ++ label)

/-- §5.1.3 `C2PRICombiner(ss_PQ, ss_T, ct_T, ek_T, label)`. -/
def C2PRICombiner (ss_PQ ss_T ct_T ek_T label : Bytes) : Bytes :=
  H.KDF (ss_PQ ++ ss_T ++ ct_T ++ ek_T ++ label)

/-- §5.5 CG `DeriveKeyPair(seed)`: the decapsulation key is the seed itself (§5, `Ndk = Nseed`)
and the encapsulation key is `ek_PQ‖ek_T`. -/
def CG.DeriveKeyPair (seed : Bytes) : Option (Bytes × Bytes) := do
  let e ← H.expandDecapsKeyG seed
  return (seed, e.ek_PQ ++ e.ek_T)

/-- §5.5 CG `Encaps(ek)` derandomized per Appendix A: `(ss_H, ct_H)` with `ct_H = ct_PQ‖ct_T`. -/
def CG.EncapsDerand (ek randomness : Bytes) : Option (Bytes × Bytes) := do
  let (ek_PQ, ek_T) ← split H.KEM_PQ.Nek H.Group_T.Nelem ek
  let (ss_PQ, ss_T, ct_PQ, ct_T) ← H.prepareEncapsGDerand ek_PQ ek_T randomness
  let ss_H := H.C2PRICombiner ss_PQ ss_T ct_T ek_T H.Label
  let ct_H := ct_PQ ++ ct_T
  return (ss_H, ct_H)

/-- §5.5 CG `Decaps(dk, ct)`. -/
def CG.Decaps (dk ct : Bytes) : Option Bytes := do
  let (ct_PQ, ct_T) ← split H.KEM_PQ.Nct H.Group_T.Nelem ct
  let e ← H.expandDecapsKeyG dk
  let (ss_PQ, ss_T) ← H.prepareDecapsG ct_PQ ct_T e.dk_PQ e.dk_T
  let ss_H := H.C2PRICombiner ss_PQ ss_T ct_T e.ek_T H.Label
  return ss_H

end GroupHybrid

end XwingMlkem.Spec.Hybrid
