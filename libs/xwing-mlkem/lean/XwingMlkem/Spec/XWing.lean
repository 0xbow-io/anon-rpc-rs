import XwingMlkem.Spec.MlKem.Kem
import Ecc.Spec.Montgomery

/-!
# X-Wing

`draft-connolly-cfrg-xwing-kem-11` §5: X-Wing combines ML-KEM-768 and X25519 with SHA3-256 and
SHAKE256. This is the revision xwing-mlkem implements (its `xwing::DRAFT` constant and
`tests/data/xwing_draft11.txt`).
-/

namespace XwingMlkem.Spec.XWing

open XwingMlkem.Spec XwingMlkem.Spec.MlKem

/-- §4: X25519_BASE, `09` followed by 31 zero bytes. -/
def X25519_BASE : Bytes := Ecc.Spec.X25519.basePoint

/-- §5.3: XWingLabel, the six ASCII bytes `\./` `/^\`, hex `5c2e2f2f5e5c`. -/
def XWingLabel : Bytes := [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]

/-- The components of an expanded decapsulation key, in §5.2's order. -/
structure Expanded where
  sk_M : Bytes
  sk_X : Bytes
  pk_M : Bytes
  pk_X : Bytes

/-- §5.2 `expandDecapsulationKey(sk)`: SHAKE256 expands the 32-byte seed to 96 bytes, the first
64 seed ML-KEM-768.KeyGen_internal and the last 32 are the X25519 private key. -/
def expandDecapsulationKey (sk : Bytes) : Option Expanded := do
  let expanded := SHAKE256 sk 96
  let (pk_M, sk_M) ← KeyGen_internal MLKEM768 (slice expanded 0 32) (slice expanded 32 64)
  let sk_X := slice expanded 64 96
  let pk_X := Ecc.Spec.X25519.x25519 sk_X X25519_BASE
  return { sk_M, sk_X, pk_M, pk_X }

/-- §5.2.1 `GenerateKeyPairDerand(sk)`: the 32-byte decapsulation key `sk` and the 1216-byte
encapsulation key `pk_M‖pk_X`. -/
def GenerateKeyPairDerand (sk : Bytes) : Option (Bytes × Bytes) := do
  let e ← expandDecapsulationKey sk
  return (sk, e.pk_M ++ e.pk_X)

/-- §5.3 `Combiner(ss_M, ss_X, ct_X, pk_X)`: SHA3-256 of the four values and XWingLabel. -/
def Combiner (ss_M ss_X ct_X pk_X : Bytes) : Bytes :=
  SHA3_256 (ss_M ++ ss_X ++ ct_X ++ pk_X ++ XWingLabel)

/-- §5.4.1 `EncapsulateDerand(pk, eseed)`: the shared secret and the 1120-byte ciphertext
`ct_M‖ct_X`. ML-KEM-768's encapsulation runs the §7.2 encapsulation key check, which §4 requires
("MUST perform the encapsulation key check of [MLKEM] §7.2 and raise an error if it fails"), so
`none` is that error. -/
def EncapsulateDerand (pk eseed : Bytes) : Option (Bytes × Bytes) := do
  let pk_M := slice pk 0 1184
  let pk_X := slice pk 1184 1216
  let ek_X := slice eseed 32 64
  let ct_X := Ecc.Spec.X25519.x25519 ek_X X25519_BASE
  let ss_X := Ecc.Spec.X25519.x25519 ek_X pk_X
  let (ss_M, ct_M) ← MlKem.Encaps MLKEM768 pk_M (slice eseed 0 32)
  let ss := Combiner ss_M ss_X ct_X pk_X
  let ct := ct_M ++ ct_X
  return (ss, ct)

/-- §5.5 `Decapsulate(ct, sk)`: re-expands the key and combines the two shared secrets. §4 does
not require the §7.3 decapsulation key check, and the key comes from the seed, so this calls
Decaps_internal. -/
def Decapsulate (ct sk : Bytes) : Option Bytes := do
  let e ← expandDecapsulationKey sk
  let ct_M := slice ct 0 1088
  let ct_X := slice ct 1088 1120
  let ss_M ← Decaps_internal MLKEM768 e.sk_M ct_M
  let ss_X := Ecc.Spec.X25519.x25519 e.sk_X ct_X
  return Combiner ss_M ss_X ct_X e.pk_X

end XwingMlkem.Spec.XWing
