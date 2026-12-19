import X509.Spec.Certificate
import Sha2
import Ecc
import Rsa
import MlDsa

/-!
# Signature verification by algorithm identifier

The schemes a TLS 1.3 client verifies on certificates, each dispatched to the staged
specification's verification:

* ECDSA on P-256 and P-384 with SHA-256 or SHA-384 (RFC 5758 §3.2, RFC 5480 §2): `Ecc.Spec.Ecdsa`;
* Ed25519 (RFC 8410 §3, §6): `Ecc.Spec.Ed25519.verify`, RFC 8032 §5.1.7;
* RSASSA-PSS (RFC 4055 §3) and RSASSA-PKCS1-v1_5 (RFC 4055 §5, RFC 8017 §8.2):
  `Rsa.Spec.rsassaPssVerify` and `Rsa.Spec.rsassaPkcs1v15Verify`, with `Rsa.Spec.X509`'s
  RFC 4055 identifier rules;
* ML-DSA-44, -65 and -87 (RFC 9881 §2 to §5): `MlDsa.Spec.VerifyWith` with the empty context and
  the profile's limits on the sampling loops, which FIPS 204 Appendix C allows.

An algorithm outside this list is refused with `unsupportedAlgorithm`.
-/

namespace X509.Spec

open Der

/-! ## Object identifiers -/

/-- `id-ecPublicKey` (RFC 5480 §2.1.1): `1.2.840.10045.2.1`. -/
def idEcPublicKey : List Nat := [1, 2, 840, 10045, 2, 1]
/-- `secp256r1` (RFC 5480 §2.1.1.1): `1.2.840.10045.3.1.7`. -/
def secp256r1 : List Nat := [1, 2, 840, 10045, 3, 1, 7]
/-- `secp384r1` (RFC 5480 §2.1.1.1): `1.3.132.0.34`. -/
def secp384r1 : List Nat := [1, 3, 132, 0, 34]
/-- `ecdsa-with-SHA256` (RFC 5758 §3.2): `1.2.840.10045.4.3.2`. -/
def ecdsaWithSha256 : List Nat := [1, 2, 840, 10045, 4, 3, 2]
/-- `ecdsa-with-SHA384` (RFC 5758 §3.2): `1.2.840.10045.4.3.3`. -/
def ecdsaWithSha384 : List Nat := [1, 2, 840, 10045, 4, 3, 3]
/-- `id-Ed25519` (RFC 8410 §3): `1.3.101.112`. -/
def idEd25519 : List Nat := [1, 3, 101, 112]
/-- `sigAlgs` (RFC 9881 §2): `2.16.840.1.101.3.4.3`. -/
def sigAlgs : List Nat := [2, 16, 840, 1, 101, 3, 4, 3]
/-- `id-ml-dsa-44`, `-65` and `-87` (RFC 9881 §2): `sigAlgs` 17, 18 and 19. -/
def idMlDsa44 : List Nat := sigAlgs ++ [17]
def idMlDsa65 : List Nat := sigAlgs ++ [18]
def idMlDsa87 : List Nat := sigAlgs ++ [19]

/-! ## Byte conversions -/

def toByteArray (b : Bytes) : ByteArray := ⟨b.toArray⟩
def ofByteArray (b : ByteArray) : Bytes := b.data.toList

/-- SHA-2 on byte lists (FIPS 180-4 through `Sha2.Spec.Bytes`). -/
def sha256 (m : Bytes) : Bytes := ofByteArray (Sha2.Spec.Bytes.sha256 (toByteArray m))
def sha384 (m : Bytes) : Bytes := ofByteArray (Sha2.Spec.Bytes.sha384 (toByteArray m))
def sha512 (m : Bytes) : Bytes := ofByteArray (Sha2.Spec.Bytes.sha512 (toByteArray m))

/-! ## Public keys (RFC 5280 §4.1.2.7) -/

/-- An ECDSA curve this profile accepts. -/
inductive EcCurve where
  | p256
  | p384
  deriving DecidableEq, Repr

def EcCurve.curve : EcCurve → Ecc.Spec.Curve
  | .p256 => Ecc.Spec.P256.curve
  | .p384 => Ecc.Spec.P384.curve

/-- An ML-DSA parameter set (FIPS 204 Table 1). -/
inductive MlDsaSet where
  | mlDsa44
  | mlDsa65
  | mlDsa87
  deriving DecidableEq, Repr

def MlDsaSet.params : MlDsaSet → MlDsa.Spec.ParamSet
  | .mlDsa44 => MlDsa.Spec.MLDSA44
  | .mlDsa65 => MlDsa.Spec.MLDSA65
  | .mlDsa87 => MlDsa.Spec.MLDSA87

def mlDsaSetOf (o : List Nat) : Option MlDsaSet :=
  if o = idMlDsa44 then some .mlDsa44 else if o = idMlDsa65 then some .mlDsa65
  else if o = idMlDsa87 then some .mlDsa87 else none

/-- A subject public key this profile accepts. -/
inductive PublicKey where
  /-- An uncompressed SEC 1 point on the curve (RFC 5480 §2.2). -/
  | ec (curve : EcCurve) (point : Bytes)
  /-- A 32-octet Ed25519 public key (RFC 8410 §4). -/
  | ed25519 (key : Bytes)
  /-- An RSA key and what RFC 4055 §1.2 lets it sign with. -/
  | rsa (use : Rsa.Spec.X509.KeyAlgorithm) (key : Rsa.Spec.PublicKey)
  /-- An ML-DSA public key, `pkEncode`'s octets (RFC 9881 §4). -/
  | mlDsa (set : MlDsaSet) (key : Bytes)

/-- A `HashAlgorithm` (RFC 4055 §2.1) inside the element `t`: an identifier with absent, `NULL`
or other parameters, as `Rsa.Spec.Asn1` reads them. -/
def rsaHashAlgorithm (t : Tlv) : Except Error Rsa.Spec.Asn1.HashAlgorithm := do
  parseAll (do
    let s ← element tagSequence
    StateT.lift <| parseAll (do
      let o ← oid
      match ← peekTag with
      | none => pure ⟨o, .absent⟩
      | some _ => do
        let p ← fun input => liftDer (readTlv input)
        if p.tag = tagNull then
          StateT.lift (liftDer (decodeNull p.contents))
          pure ⟨o, .null⟩
        else
          discard <| StateT.lift (decodeElement p)
          pure ⟨o, .other ⟨p.encoding.toArray⟩⟩) s.contents) t.contents

/-- `MaskGenAlgorithm` (RFC 4055 §2.2): `id-mgf1` with a `HashAlgorithm`, or another
identifier whose parameters this profile doesn't read. -/
def rsaMaskGen (t : Tlv) : Except Error Rsa.Spec.Asn1.MaskGenAlgorithm := do
  parseAll (do
    let s ← element tagSequence
    StateT.lift <| parseAll (do
      let o ← oid
      match ← peekTag with
      | none => pure ⟨o, .absent⟩
      | some _ => do
        let h ← fun input => liftDer (readTlv input)
        if o = Rsa.Spec.Asn1.idMgf1 ∧ h.tag = tagSequence then
          let ha ← StateT.lift (rsaHashAlgorithm ⟨tagSequence, h.encoding, h.encoding⟩)
          pure ⟨o, .hashAlgorithm ha⟩
        else pure ⟨o, .other ⟨h.encoding.toArray⟩⟩) s.contents) t.contents

/-- `RSASSA-PSS-params` (RFC 4055 §3.1, an EXPLICIT TAGS module): each field `[n]` is optional
and its DEFAULT value is omitted (X.690 §11.5), so an explicit `saltLength` of 20,
`trailerField` of 1, or SHA-1 `hashAlgorithm` or `mgf1SHA1` with NULL parameters is refused. -/
def rsaPssParams (t : Tlv) : Except Error Rsa.Spec.Asn1.RsassaPssParams := do
  if t.tag ≠ tagSequence then throw .algorithmParameters
  parseAll (do
    let h ← optionalElement (ctxC 0)
    let m ← optionalElement (ctxC 1)
    let s ← optionalElement (ctxC 2)
    let tr ← optionalElement (ctxC 3)
    let hashAlgorithm ← StateT.lift (h.mapM rsaHashAlgorithm)
    let maskGen ← StateT.lift (m.mapM rsaMaskGen)
    let salt ← StateT.lift (s.mapM fun s => parseAll integer s.contents)
    let trailer ← StateT.lift (tr.mapM fun t => parseAll integer t.contents)
    let sha1Null := fun (h : Rsa.Spec.Asn1.HashAlgorithm) =>
      h.algorithm == Rsa.Spec.Asn1.idSha1 && (match h.parameters with | .null => true | _ => false)
    if hashAlgorithm.any sha1Null ∨ salt = some 20 ∨ trailer = some 1 then
      throw (.der .explicitDefault)
    if let some mg := maskGen then
      if mg.algorithm = Rsa.Spec.Asn1.idMgf1 then
        if let .hashAlgorithm ha := mg.parameters then
          if sha1Null ha then throw (.der .explicitDefault)
    pure ⟨hashAlgorithm, maskGen, salt, trailer⟩) t.contents

/-- An RSA `AlgorithmIdentifier` as `Rsa.Spec.Asn1` reads it: absent, `NULL`, `RSASSA-PSS-params`
for `id-RSASSA-PSS`, or any other element. -/
def rsaAlgorithm (a : AlgorithmIdentifier) : Except Error Rsa.Spec.Asn1.AlgorithmIdentifier := do
  let params ← match a.parameters with
    | none => pure .absent
    | some p =>
      if p.tag = tagNull then (fun _ => .null) <$> liftDer (decodeNull p.contents)
      else if a.algorithm = Rsa.Spec.Asn1.idRsassaPss then .rsassaPss <$> rsaPssParams p
      else pure (.other ⟨p.encoding.toArray⟩)
  pure ⟨a.algorithm, params⟩

/-- RSA key policy: a modulus of 2048 to 8192 bits and a public exponent at most 2^33 - 1, as
ring and rustls-webpki enforce (the RSA lane's findings); the RSA specification's RFC 8017 §3.1
checks come after, in verification. -/
def rsaKeyAllowed (k : Rsa.Spec.PublicKey) : Bool :=
  2048 ≤ k.modBits ∧ k.modBits ≤ 8192 ∧ k.e ≤ 2 ^ 33 - 1

/-- `RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }` (RFC 8017 A.1.1). -/
def rsaPublicKey (b : Bytes) : Except Error Rsa.Spec.PublicKey := do
  let (n, e) ← parseAll (do
    let s ← element tagSequence
    StateT.lift <| parseAll (do pure (← integer, ← integer)) s.contents) b
  match (Rsa.Spec.Asn1.RSAPublicKey.mk n e).toPublicKey with
  | some k => pure k
  | none => throw .publicKeyEncoding

/-- The parameters must be absent (RFC 5758 §3.2, RFC 8410 §3, RFC 9881 §2). -/
def requireAbsent (a : AlgorithmIdentifier) : Except Error Unit :=
  if a.parameters.isSome then throw .algorithmParameters else pure ()

/-- The subject public key of a `SubjectPublicKeyInfo`: its algorithm, parameters and key
octets checked for the key type. The key is a whole number of octets (no unused bits). -/
def PublicKey.decode (s : Spki) : Except Error PublicKey := do
  let a := s.algorithm
  let some key := s.publicKey.octets? | throw .publicKeyEncoding
  if a.algorithm = idEcPublicKey then
    -- RFC 5480 §2.1.1: the parameters are a namedCurve; implicitCurve and specifiedCurve
    -- "MUST NOT be used".
    let some p := a.parameters | throw .algorithmParameters
    if p.tag ≠ tagOid then throw .algorithmParameters
    let c ← liftDer (decodeOid p.contents)
    let curve ← if c = secp256r1 then pure EcCurve.p256
      else if c = secp384r1 then pure .p384 else throw .unsupportedAlgorithm
    -- RFC 5480 §2.2: "The uncompressed form MUST be supported"; the compressed form is
    -- refused, as ring and rustls-webpki refuse it.
    if key.length ≠ 2 * curve.curve.fieldLen + 1 ∨ key.head? ≠ some 0x04 then
      throw .publicKeyEncoding
    pure (.ec curve key)
  else if a.algorithm = idEd25519 then
    requireAbsent a
    if key.length ≠ 32 then throw .publicKeyEncoding
    pure (.ed25519 key)
  else if let some set := mlDsaSetOf a.algorithm then
    requireAbsent a
    if key.length ≠ set.params.pkLen then throw .publicKeyEncoding
    pure (.mlDsa set key)
  else if a.algorithm = Rsa.Spec.Asn1.rsaEncryption ∨ a.algorithm = Rsa.Spec.Asn1.idRsassaPss then
    let use ← (Rsa.Spec.X509.keyAlgorithm (← rsaAlgorithm a)).mapError .rsaAlgorithm
    let k ← rsaPublicKey key
    if !rsaKeyAllowed k then throw .rsaKeyPolicy
    pure (.rsa use k)
  else throw .unsupportedAlgorithm

/-! ## Signature algorithms -/

/-- A signature algorithm this profile accepts. -/
inductive SignatureAlgorithm where
  | ecdsa (hash : Nat)
  | ed25519
  | rsa (alg : Rsa.Spec.X509.SignatureAlgorithm)
  | mlDsa (set : MlDsaSet)

/-- Hashes the profile accepts for RSA: SHA-256, SHA-384 and SHA-512, as TLS 1.3's
`rsa_pss_*` and `rsa_pkcs1_*` schemes name them (RFC 8446 §4.2.3). -/
def rsaHashAllowed (h : Rsa.Spec.HashId) : Bool := h = .sha256 ∨ h = .sha384 ∨ h = .sha512

/-- The digest length of an RSA hash. -/
def rsaHashLen : Rsa.Spec.HashId → Nat
  | .sha256 => 32 | .sha384 => 48 | .sha512 => 64 | _ => 0

/-- A `signatureAlgorithm`. RSASSA-PSS is accepted with the hash, MGF1 with the same hash and a
salt of the hash's length, the three parameter sets of RFC 8446 §4.2.3's `rsa_pss_*` schemes. -/
def SignatureAlgorithm.decode (a : AlgorithmIdentifier) : Except Error SignatureAlgorithm := do
  if a.algorithm = ecdsaWithSha256 then requireAbsent a; pure (.ecdsa 256)
  else if a.algorithm = ecdsaWithSha384 then requireAbsent a; pure (.ecdsa 384)
  else if a.algorithm = idEd25519 then requireAbsent a; pure .ed25519
  else if let some set := mlDsaSetOf a.algorithm then requireAbsent a; pure (.mlDsa set)
  else if a.algorithm = Rsa.Spec.Asn1.idRsassaPss ∨
      (Rsa.Spec.X509.pkcs1v15HashOf a.algorithm).isSome then
    let s ← (Rsa.Spec.X509.signatureAlgorithm (← rsaAlgorithm a)).mapError .rsaAlgorithm
    match s with
    | .pkcs1v15 h => if rsaHashAllowed h then pure (.rsa s) else throw .unsupportedAlgorithm
    | .pss p =>
      if rsaHashAllowed p.hash ∧ p.mgfHash = p.hash ∧ p.sLen = rsaHashLen p.hash then pure (.rsa s)
      else throw .unsupportedAlgorithm
  else throw .unsupportedAlgorithm

/-- Whether `sig` is a valid ML-DSA signature on `message` with the empty context (FIPS 204
Algorithm 3). `MlDsa.Spec.Bounds.profile` limits the sampling loops, as Appendix C allows, so
verification ends on every input; a signature whose sampling reaches a limit is refused. -/
def mlDsaVerify (set : MlDsaSet) (pk message sig : Bytes) : Bool :=
  match (MlDsa.Spec.VerifyWith .profile set.params pk message sig []).run with
  | some (.ok valid) => valid
  | _ => false

/-- Verifies `signature` on `message` under `key` with the algorithm `alg`
(RFC 5280 §6.1.3 a 1). The signature value is a BIT STRING of whole octets: an ECDSA
`Ecdsa-Sig-Value` in DER (RFC 5758 §3.2, X.690 through `Ecc.Spec.Der.decodeSignature?`), 64
octets for Ed25519 (RFC 8410 §6), the RSA signature octets (RFC 4055 §3, RFC 8017 §8), or the
ML-DSA signature octets (RFC 9881 §3). -/
def verifySignature (key : PublicKey) (alg : AlgorithmIdentifier) (message : Bytes)
    (signature : BitString) : Except Error Unit := do
  let s ← SignatureAlgorithm.decode alg
  let some sig := signature.octets? | throw .badSignature
  let ok ← match key, s with
    | .ec curve point, .ecdsa h =>
      match Ecc.Spec.Der.decodeSignature? sig with
      | none => pure false
      | some rs =>
        pure (Ecc.Spec.Ecdsa.verifyEncoded curve.curve (if h = 256 then sha256 else sha384)
          point message rs)
    | .ed25519 pk, .ed25519 => pure (Ecc.Spec.Ed25519.verify sha512 pk message sig)
    | .mlDsa ks pk, .mlDsa ss =>
      if ks ≠ ss then throw .algorithmMismatch
      pure (mlDsaVerify ss pk message sig)
    | .rsa use k, .rsa sa => do
      (Rsa.Spec.X509.signatureAllowed use sa).mapError Error.rsaUse
      let M := toByteArray message
      let S := toByteArray sig
      let r := match sa with
        | .pss p => match Rsa.Spec.X509.PssParamsId.toParams Rsa.Spec.HashId.hash? p with
          | some P => Rsa.Spec.rsassaPssVerify P k M S
          | none => .error .messageTooLong
        | .pkcs1v15 h => match h.hash? with
          | some H => Rsa.Spec.rsassaPkcs1v15Verify H k M S
          | none => .error .messageTooLong
      pure (match r with | .ok () => true | .error _ => false)
    | _, _ => throw .algorithmMismatch
  if !ok then throw .badSignature

end X509.Spec
