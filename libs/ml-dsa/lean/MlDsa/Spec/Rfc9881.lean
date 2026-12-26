import MlDsa.Spec.External

/-!
# The seed-only private key format of RFC 9881

RFC 9881 §6 defines `ML-DSA-44-PrivateKey`, `ML-DSA-65-PrivateKey` and `ML-DSA-87-PrivateKey` as
a CHOICE of `seed [0] OCTET STRING (SIZE (32))`, `expandedKey OCTET STRING` and `both SEQUENCE`.
This specification covers the seed format, the 34-octet DER encoding `80 20 ‖ ξ` (context tag
`[0]`, implicit, primitive; length 32), from which ML-DSA.KeyGen_internal(ξ) derives both keys
(RFC 9881 §6). The `expandedKey` and `both` forms, and the PKCS #8 and SubjectPublicKeyInfo
wrappers, belong to the X.509 layer.

RFC 9881 §2 gives the algorithm identifiers id-ml-dsa-44, -65 and -87 (sigAlgs 17, 18 and 19
under 2.16.840.1.101.3.4.3); their DER encodings are below.
-/

namespace MlDsa.Spec.Rfc9881

open MlDsa.Spec

/-- RFC 9881 §2: the DER encoding of the parameter set's OID, 2.16.840.1.101.3.4.3.17, .18 or
.19. -/
def oid (P : ParamSet) : Option Bytes :=
  let arc : Option UInt8 :=
    if P = MLDSA44 then some 17 else if P = MLDSA65 then some 18
    else if P = MLDSA87 then some 19 else none
  arc.map fun a => [0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x03, a]

/-- RFC 9881 §6: the DER encoding of the private key's `seed [0]` choice, `80 20 ‖ ξ`. -/
def encodeSeed (ξ : Bytes) : Bytes := [0x80, 0x20] ++ ξ

/-- RFC 9881 §6: the seed `ξ` of a private key in the seed format, or `none` for any other
octets (another CHOICE alternative, a different length, or trailing octets). -/
def decodeSeed (priv : Bytes) : Option Bytes :=
  match priv with
  | 0x80 :: 0x20 :: ξ => if ξ.length = 32 then some ξ else none
  | _ => none

/-- RFC 9881 §6: the public and expanded private keys of a seed-format private key, by
ML-DSA.KeyGen_internal(ξ). -/
def expandSeed (P : ParamSet) (priv : Bytes) : Option (Bytes × Bytes) := do
  let ξ ← decodeSeed priv
  KeyGen_internal P ξ

end MlDsa.Spec.Rfc9881
