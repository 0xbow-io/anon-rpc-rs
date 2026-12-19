import XwingMlkem.Spec.Hybrid.Concrete
import Ecc.Spec.NominalGroup

/-!
# MLKEM1024-P384

`draft-irtf-cfrg-concrete-hybrid-kems-04` §4.3: the CG framework over ML-KEM-1024 and the P-384
nominal group of §3.1.1, with SHAKE256 as the PRG and SHA3-256 as the KDF. The P-384 group is the
ECC library's specification (`libs/ecc/lean`, `Ecc.Spec.P384.nominalGroup`).
-/

namespace XwingMlkem.Spec.Hybrid

open XwingMlkem.Spec

/-- The ECC library's nominal group with scalars as byte strings: §3.1.1 represents a scalar as
an `Nscalar`-byte big-endian integer, so `Exp` decodes one with OS2IP and `RandomScalar` encodes
its result with I2OSP. -/
def ofEccGroup (G : Ecc.Spec.NominalGroup) : NominalGroup where
  Nseed := G.Nseed
  Nscalar := G.Nscalar
  Nelem := G.Nelem
  Nss := G.Nss
  g := G.g
  Exp p x := G.exp p (Ecc.Spec.octetsToInteger x)
  RandomScalar seed := (G.randomScalar seed).map fun k => Ecc.Spec.integerToOctets k G.Nscalar
  ElementToSharedSecret P := G.elementToSharedSecret P

/-- §3.1.1: the P-384 nominal group, `Nseed = Nscalar = Nss = 48`, `Nelem = 97`. -/
def P384Group : NominalGroup := ofEccGroup Ecc.Spec.P384.nominalGroup

/-- §4.3: MLKEM1024-P384, label `MLKEM1024-P384` (hex `4d4c4b454d313032342d50333834`). The PRG
output is `KEM_PQ.Nseed + Group_T.Nseed = 64 + 48 = 112` bytes; the encapsulation key and the
ciphertext are `1568 + 97 = 1665` bytes. -/
def MLKEM1024_P384 : GroupHybrid where
  KEM_PQ := MLKEM1024Kem
  Group_T := P384Group
  PRG := shake256Prg (64 + 48)
  KDF := sha3_256Kdf
  Label := "MLKEM1024-P384".toUTF8.data.toList

end XwingMlkem.Spec.Hybrid
