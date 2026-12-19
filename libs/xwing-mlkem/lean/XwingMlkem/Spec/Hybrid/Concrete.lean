import XwingMlkem.Spec.Hybrid.Generic
import XwingMlkem.Spec.MlKem.Kem
import Ecc.Spec.Montgomery

/-!
# Concrete hybrid KEMs

`draft-irtf-cfrg-concrete-hybrid-kems-04`: the ML-KEM instances of §3.2.1, the Curve25519
nominal group of §3.1.2, the SHAKE256 PRG of §3.3.1, the SHA3-256 KDF of §3.4.1, and the CG
instance MLKEM768-X25519 of §4.2. MLKEM1024-P384 (§4.3) is in `Hybrid/MlKem1024P384.lean`, over
the P-384 nominal group of §3.1.1.
-/

namespace XwingMlkem.Spec.Hybrid

open XwingMlkem.Spec XwingMlkem.Spec.MlKem

/-- §3.2.1: ML-KEM with parameter set `P` as a KEM of [HYBRID-KEMS] §4.1, with a decapsulation
key in FIPS 203 §7.1's 64-byte seed format `d‖z`.
- `DeriveKeyPair(seed)` is `KeyGen_internal(seed[0:32], seed[32:64])`; its `dk` is the seed.
- `EncapsDerand` is `Encaps_internal`, as concrete Appendix A states, with `Nrandom = 32`.
- `Decaps(dk, ct)` is §7.3's ML-KEM.Decaps on the expanded key that `KeyGen_internal` rebuilds
  from the seed, after a type check that `dk` has 64 bytes.

The draft is inconsistent on the key format: §3.2.1's mapping and Appendix B's prose describe
KeyGen_internal's expanded `dk` of `768k + 96` bytes, while §3.2.1's `Ndk: 64` and every
Appendix B `decapsulation_key_pq` value are the 64-byte seed. The spec follows the constant and
the vectors. The shared secrets, keys and ciphertexts the hybrid KEM outputs are the same under
either reading. -/
def mlkemKem (P : ParamSet) : Kem where
  Nseed := 64
  Nek := P.ekLen
  Ndk := 64
  Nct := P.ctLen
  Nss := 32
  Nrandom := 32
  DeriveKeyPair seed := do
    let (ek, _) ← KeyGen_internal P (slice seed 0 32) (slice seed 32 64)
    return (seed, ek)
  EncapsDerand ek m := Encaps_internal P ek m
  Decaps dk ct := do
    if dk.length != 64 then none
    let (_, dkExpanded) ← KeyGen_internal P (slice dk 0 32) (slice dk 32 64)
    MlKem.Decaps P dkExpanded ct

/-- §3.2.1: ML-KEM-768. -/
def MLKEM768Kem : Kem := mlkemKem MLKEM768

/-- §3.2.1: ML-KEM-1024. -/
def MLKEM1024Kem : Kem := mlkemKem MLKEM1024

/-- §3.1.2: the Curve25519 nominal group. `g` is 9 as 32 little-endian bytes, `Exp(p, x)` is
`X25519(x, p)` (RFC 7748), and `RandomScalar` and `ElementToSharedSecret` are the identity. -/
def Curve25519Group : NominalGroup where
  Nseed := 32
  Nscalar := 32
  Nelem := 32
  Nss := 32
  g := Ecc.Spec.X25519.basePoint
  Exp p x := some (Ecc.Spec.X25519.x25519 x p)
  RandomScalar seed := some seed
  ElementToSharedSecret P := some P

/-- §3.3.1: SHAKE256 as a PRG with `Nout` output bytes. -/
def shake256Prg (Nout : Nat) (seed : Bytes) : Bytes := SHAKE256 seed Nout

/-- §3.4.1: SHA3-256 as a KDF with 32 output bytes. -/
def sha3_256Kdf (input : Bytes) : Bytes := SHA3_256 input

/-- §4.2: MLKEM768-X25519, the CG framework over ML-KEM-768 and Curve25519 with label `\.//^\`
(hex `5c2e2f2f5e5c`); the draft states it is identical to X-Wing. The PRG output is
`KEM_PQ.Nseed + Group_T.Nseed = 96` bytes. -/
def MLKEM768_X25519 : GroupHybrid where
  KEM_PQ := MLKEM768Kem
  Group_T := Curve25519Group
  PRG := shake256Prg (64 + 32)
  KDF := sha3_256Kdf
  Label := [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]

end XwingMlkem.Spec.Hybrid
