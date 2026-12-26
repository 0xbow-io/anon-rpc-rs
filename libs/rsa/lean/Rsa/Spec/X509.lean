import Rsa.Spec.Asn1
import Rsa.Spec.Hash
import Rsa.Spec.Pss

/-!
# Algorithm identifier constraints for RSA in X.509 (RFC 4055 sections 1.2, 2, 3 and 5; RFC 8017
appendices A.2.1, A.2.3, A.2.4 and B.1)

`keyAlgorithm` reads a `subjectPublicKeyInfo` algorithm, `signatureAlgorithm` a signature's, and
`signatureAllowed` states RFC 4055 section 3.3's check of one against the other. Hash
identifiers resolve to a `HashId`; which hashes a verifier accepts (TLS 1.3 uses SHA-256,
SHA-384 and SHA-512) is the caller's policy, applied through `HashId.hash?` or its own table.
-/

namespace Rsa.Spec.X509

open Asn1

/-- The hash an identifier names: one of `OAEP-PSSDigestAlgorithms` (appendix A.2.1; RFC 4055
section 2.1 lists SHA-1, SHA-224, SHA-256, SHA-384 and SHA-512). -/
def hashIdOf (o : Oid) : Option HashId :=
  if o = idSha1 then some .sha1
  else if o = idSha224 then some .sha224
  else if o = idSha256 then some .sha256
  else if o = idSha384 then some .sha384
  else if o = idSha512 then some .sha512
  else if o = idSha512_224 then some .sha512_224
  else if o = idSha512_256 then some .sha512_256
  else none

/-- Why `RSASSA-PSS-params` don't resolve. -/
inductive ParamsError where
  /-- A hash identifier outside `OAEP-PSSDigestAlgorithms` (RFC 4055 section 3.1: "MUST be one
  of the algorithm identifiers listed in Section 2.1"). -/
  | hashUnknown
  /-- Hash parameters other than absent or `NULL` (appendix B.1; RFC 4055 section 2.1 accepts
  both as equivalent encodings). -/
  | hashParameters
  /-- A mask generation function other than `id-mgf1` (appendix A.2.1, `PKCS1MGFAlgorithms`). -/
  | maskGenUnknown
  /-- `id-mgf1` whose parameters aren't a `HashAlgorithm` (RFC 4055 section 2.2: they "MUST
  have a hashAlgorithm value"). -/
  | maskGenParameters
  /-- A negative `saltLength`; it is a length in octets (appendix A.2.3). -/
  | saltLengthNegative
  /-- A `trailerField` other than 1 (appendix A.2.3; RFC 4055 section 3.1: "The value MUST be
  1"). -/
  | trailerField
  deriving Repr, BEq, DecidableEq

/-- Resolved `RSASSA-PSS-params`: the hash, MGF1's hash and the salt length in octets. The
trailer field is always `0xbc` once resolved. -/
structure PssParamsId where
  hash : HashId
  mgfHash : HashId
  sLen : Nat
  deriving Repr, BEq, DecidableEq

/-- A `HashAlgorithm`'s hash: a listed identifier with absent or `NULL` parameters. -/
def _root_.Rsa.Spec.Asn1.HashAlgorithm.resolve (h : HashAlgorithm) : Except ParamsError HashId := do
  let some id := hashIdOf h.algorithm | throw .hashUnknown
  match h.parameters with
  | .absent | .null => pure id
  | .other _ => throw .hashParameters

/-- `RSASSA-PSS-params` with each omitted field replaced by its `DEFAULT` (appendix A.2.3):
`sha1`, `mgf1SHA1`, 20 and `trailerFieldBC`. -/
def _root_.Rsa.Spec.Asn1.RsassaPssParams.resolve (p : RsassaPssParams) : Except ParamsError PssParamsId := do
  let hash ← (p.hashAlgorithm.getD sha1).resolve
  let mg := p.maskGenAlgorithm.getD mgf1SHA1
  if mg.algorithm ≠ idMgf1 then throw .maskGenUnknown
  let mgfHash ← match mg.parameters with
    | .hashAlgorithm h => h.resolve
    | .absent | .other _ => throw .maskGenParameters
  let sLen := p.saltLength.getD defaultSaltLength
  if sLen < 0 then throw .saltLengthNegative
  if p.trailerField.getD trailerFieldBC ≠ trailerFieldBC then throw .trailerField
  pure ⟨hash, mgfHash, sLen.toNat⟩

/-- Why an algorithm identifier is refused. -/
inductive AlgorithmError where
  /-- An object identifier this package doesn't define for the role. -/
  | unknownAlgorithm
  /-- Parameters of the wrong kind for the identifier. -/
  | parameters
  /-- `RSASSA-PSS-params` that don't resolve. -/
  | pss (e : ParamsError)
  deriving Repr, BEq, DecidableEq

/-- What a subject public key may be used for (RFC 4055 section 1.2). -/
inductive KeyAlgorithm where
  /-- `rsaEncryption`: the owner didn't restrict the key to one scheme. -/
  | rsaEncryption
  /-- `id-RSASSA-PSS`: RSASSA-PSS only ("the certificate user MUST only use the certified RSA
  public key for RSASSA-PSS operations"), with the parameters' restriction when present. -/
  | rsassaPss (restriction : Option PssParamsId)
  deriving Repr, BEq, DecidableEq

/-- A `subjectPublicKeyInfo.algorithm` for an RSA key. `rsaEncryption`'s parameters "MUST contain
NULL" (RFC 4055 section 1.2). `id-RSASSA-PSS`'s "may be either absent or present when used as
subject public key information" (section 3.1), and present ones "MUST contain
RSASSA-PSS-params" (section 1.2). -/
def keyAlgorithm (a : AlgorithmIdentifier) : Except AlgorithmError KeyAlgorithm :=
  if a.algorithm = rsaEncryption then
    match a.parameters with
    | .null => pure .rsaEncryption
    | _ => throw .parameters
  else if a.algorithm = idRsassaPss then
    match a.parameters with
    | .absent => pure (.rsassaPss none)
    | .rsassaPss p => (p.resolve.mapError .pss).map (.rsassaPss ∘ some)
    | _ => throw .parameters
  else throw .unknownAlgorithm

/-- A signature algorithm on an RSA key. -/
inductive SignatureAlgorithm where
  | pss (p : PssParamsId)
  | pkcs1v15 (h : HashId)
  deriving Repr, BEq, DecidableEq

/-- The hash of an RSASSA-PKCS1-v1_5 signature identifier (appendix A.2.4), and whether RFC 4055
section 5 makes absent parameters acceptable for it. -/
def pkcs1v15HashOf (o : Oid) : Option (HashId × Bool) :=
  if o = sha1WithRSAEncryption then some (.sha1, false)
  else if o = sha224WithRSAEncryption then some (.sha224, true)
  else if o = sha256WithRSAEncryption then some (.sha256, true)
  else if o = sha384WithRSAEncryption then some (.sha384, true)
  else if o = sha512WithRSAEncryption then some (.sha512, true)
  else if o = sha512_224WithRSAEncryption then some (.sha512_224, false)
  else if o = sha512_256WithRSAEncryption then some (.sha512_256, false)
  else none

/-- A signature's algorithm identifier. `id-RSASSA-PSS`'s parameters "MUST be present when used
in the algorithm identifier associated with a signature value" (RFC 4055 section 3.1). The
RSASSA-PKCS1-v1_5 identifiers' parameters "SHALL have a value of type NULL" (appendix A.2.4);
for the four SHA-2 identifiers RFC 4055 section 5 adds "Implementations MUST accept the
parameters being absent as well as present". -/
def signatureAlgorithm (a : AlgorithmIdentifier) : Except AlgorithmError SignatureAlgorithm :=
  if a.algorithm = idRsassaPss then
    match a.parameters with
    | .rsassaPss p => (p.resolve.mapError .pss).map .pss
    | _ => throw .parameters
  else
    match pkcs1v15HashOf a.algorithm with
    | none => throw .unknownAlgorithm
    | some (h, absentOk) =>
      match a.parameters with
      | .null => pure (.pkcs1v15 h)
      | .absent => if absentOk then pure (.pkcs1v15 h) else throw .parameters
      | _ => throw .parameters

/-- Why a signature algorithm may not be used with a key. -/
inductive UseError where
  /-- RSASSA-PKCS1-v1_5 with an `id-RSASSA-PSS` key (RFC 4055 section 1.2). -/
  | pssKeyOnly
  /-- The signature's hash differs from the key's (RFC 4055 section 3.3, third case). -/
  | hashDiffers
  /-- The signature's MGF1 hash differs from the key's (section 3.3, third case). -/
  | mgfHashDiffers
  /-- The signature's `saltLength` is below the key's (section 3.3, third case). -/
  | saltLengthShorter
  deriving Repr, BEq, DecidableEq

/-- RFC 4055 section 3.3: an `rsaEncryption` key needs no parameter validation; an
`id-RSASSA-PSS` key without parameters needs none either; with parameters, "all parameters in
the signature structure algorithm identifier MUST match the parameters in the key structure
algorithm identifier except the saltLength field", whose signature value "MUST be greater or
equal to that in the key parameters field". Resolved trailer fields are always 1, so they match.
A key restricted to RSASSA-PSS refuses RSASSA-PKCS1-v1_5 (section 1.2). -/
def signatureAllowed (key : KeyAlgorithm) (sig : SignatureAlgorithm) : Except UseError Unit :=
  match key, sig with
  | .rsaEncryption, _ => pure ()
  | .rsassaPss _, .pkcs1v15 _ => throw .pssKeyOnly
  | .rsassaPss none, .pss _ => pure ()
  | .rsassaPss (some k), .pss s => do
    if s.hash ≠ k.hash then throw .hashDiffers
    if s.mgfHash ≠ k.mgfHash then throw .mgfHashDiffers
    if s.sLen < k.sLen then throw .saltLengthShorter
    pure ()

/-- The EMSA-PSS options for resolved parameters, given the hashes a verifier provides; `none`
when it lacks either hash. -/
def PssParamsId.toParams (hashOf : HashId → Option Hash) (p : PssParamsId) : Option PssParams := do
  pure ⟨← hashOf p.hash, ← hashOf p.mgfHash, p.sLen⟩

end Rsa.Spec.X509
