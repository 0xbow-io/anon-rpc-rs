import X509.Spec.Error

/-!
# Certificate syntax (RFC 5280 §4.1 and §4.2)

The decoder for `Certificate` and the parts of it a TLS 1.3 client reads, over DER (X.690).
Each structure keeps the encodings that signatures and Merkle Tree Certificates cover:
`tbsCertificate` (RFC 5280 §4.1.1.1), `subjectPublicKeyInfo` and the fields a
`TBSCertificateLogEntry` copies (draft-ietf-plants-merkle-tree-certs-09 §5.2.1).

```
Certificate  ::=  SEQUENCE  {
     tbsCertificate       TBSCertificate,
     signatureAlgorithm   AlgorithmIdentifier,
     signatureValue       BIT STRING  }

TBSCertificate  ::=  SEQUENCE  {
     version         [0]  EXPLICIT Version DEFAULT v1,
     serialNumber         CertificateSerialNumber,
     signature            AlgorithmIdentifier,
     issuer               Name,
     validity             Validity,
     subject              Name,
     subjectPublicKeyInfo SubjectPublicKeyInfo,
     issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
     subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
     extensions      [3]  EXPLICIT Extensions OPTIONAL }
```
-/

namespace X509.Spec

open Der

/-- A decoder over the octets left to read. -/
abbrev Parser := StateT Bytes (Except Error)

/-- The next element, which must carry tag `t`. -/
def element (t : Tag) : Parser Tlv := fun input => do
  let (tlv, after) ← liftDer (readTlv input)
  if tlv.tag ≠ t then throw (.der .unexpectedTag)
  pure (tlv, after)

/-- The next element's tag, if any octets are left. -/
def peekTag : Parser (Option Tag) := fun input =>
  match input with
  | [] => pure (none, input)
  | _ => do
    let (t, _) ← liftDer (decodeTag input)
    pure (some t, input)

/-- An `OPTIONAL` element with tag `t`. -/
def optionalElement (t : Tag) : Parser (Option Tlv) := do
  match ← peekTag with
  | some t' => if t' = t then some <$> element t else pure none
  | none => pure none

/-- Runs `p` over exactly the octets `input`: octets left over are `trailingData`. -/
def parseAll {α : Type} (p : Parser α) (input : Bytes) : Except Error α := do
  let (a, rest) ← p input
  if !rest.isEmpty then throw (.der .trailingData)
  pure a

/-- `SEQUENCE OF` or `SET OF` components until the input ends, at most `Der.maxElements`. -/
def manyOf {α : Type} (p : Parser α) : Nat → Parser (List α)
  | 0 => fun input => if input.isEmpty then pure ([], input) else throw (.der .tooManyElements)
  | n + 1 => fun input =>
    if input.isEmpty then pure ([], input)
    else do
      let (a, rest) ← p input
      let (as, rest) ← manyOf p n rest
      pure (a :: as, rest)

/-- The components of a `SEQUENCE OF` with contents `c`, each read by `p`. -/
def sequenceOf {α : Type} (p : Parser α) (c : Bytes) : Except Error (List α) :=
  parseAll (manyOf p maxElements) c

/-- The value of a DER element, checked by the generic decoder. -/
def decodeElement (tlv : Tlv) : Except Error Value := liftDer (Der.decode tlv.encoding)

/-- An INTEGER element. -/
def integer : Parser Int := do
  let tlv ← element tagInteger
  liftDer (decodeInteger tlv.contents)

/-- An OBJECT IDENTIFIER element, as its arcs. -/
def oid : Parser (List Nat) := do
  let tlv ← element tagOid
  liftDer (decodeOid tlv.contents)

/-! ## AlgorithmIdentifier (RFC 5280 §4.1.1.2) -/

/-- `AlgorithmIdentifier ::= SEQUENCE { algorithm OBJECT IDENTIFIER, parameters ANY DEFINED BY
algorithm OPTIONAL }`: the parameters are kept as their element, checked as DER. -/
structure AlgorithmIdentifier where
  algorithm : List Nat
  parameters : Option Tlv
  encoding : Bytes
  deriving Inhabited

def algorithmIdentifier : Parser AlgorithmIdentifier := do
  let tlv ← element tagSequence
  let (algorithm, parameters) ← StateT.lift <| parseAll (do
    let o ← oid
    let p ← fun input => match input with
      | [] => pure (none, input)
      | _ => do
        let (tlv, after) ← liftDer (readTlv input)
        pure (some tlv, after)
    pure (o, p)) tlv.contents
  if let some p := parameters then discard <| StateT.lift (decodeElement p)
  pure ⟨algorithm, parameters, tlv.encoding⟩

/-! ## Name (RFC 5280 §4.1.2.4) -/

/-- `AttributeTypeAndValue ::= SEQUENCE { type AttributeType, value AttributeValue }`. -/
structure Attribute where
  type : List Nat
  value : Value
  valueEncoding : Bytes
  deriving Inhabited

/-- `RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue`. -/
abbrev Rdn := List Attribute

/-- `Name ::= CHOICE { rdnSequence RDNSequence }`, `RDNSequence ::= SEQUENCE OF
RelativeDistinguishedName`, with its encoding. -/
structure Name where
  rdns : List Rdn
  encoding : Bytes
  deriving Inhabited

def attributeTypeAndValue : Parser (Attribute × Bytes) := do
  let tlv ← element tagSequence
  let a ← StateT.lift <| parseAll (do
    let type ← oid
    let v ← fun input => liftDer (readTlv input)
    let value ← StateT.lift (decodeElement v)
    pure (⟨type, value, v.encoding⟩ : Attribute)) tlv.contents
  pure (a, tlv.encoding)

def rdn : Parser Rdn := do
  let tlv ← element tagSet
  let atvs ← StateT.lift (sequenceOf attributeTypeAndValue tlv.contents)
  if atvs.isEmpty then throw .emptyRdn
  if !sortedSetOf (atvs.map (·.2)) then throw (.der .setOfUnsorted)
  pure (atvs.map (·.1))

def name : Parser Name := do
  let tlv ← element tagSequence
  let rdns ← StateT.lift (sequenceOf rdn tlv.contents)
  pure ⟨rdns, tlv.encoding⟩

/-! ## Validity (RFC 5280 §4.1.2.5) -/

/-- `Time ::= CHOICE { utcTime UTCTime, generalTime GeneralizedTime }`. -/
def time : Parser DateTime := do
  match ← peekTag with
  | some t =>
    if t = tagUtcTime then do
      let tlv ← element tagUtcTime
      liftDer (decodeUtcTime tlv.contents)
    else do
      let tlv ← element tagGeneralizedTime
      liftDer (decodeGeneralizedTime tlv.contents)
  | none => throw (.der .truncated)

/-- `Validity ::= SEQUENCE { notBefore Time, notAfter Time }`. -/
structure Validity where
  notBefore : DateTime
  notAfter : DateTime
  encoding : Bytes
  deriving Inhabited

def validity : Parser Validity := do
  let tlv ← element tagSequence
  let (nb, na) ← StateT.lift <| parseAll (do pure (← time, ← time)) tlv.contents
  pure ⟨nb, na, tlv.encoding⟩

/-! ## SubjectPublicKeyInfo (RFC 5280 §4.1.2.7) -/

/-- `SubjectPublicKeyInfo ::= SEQUENCE { algorithm AlgorithmIdentifier, subjectPublicKey BIT
STRING }`. -/
structure Spki where
  algorithm : AlgorithmIdentifier
  publicKey : BitString
  encoding : Bytes
  deriving Inhabited

def bitString : Parser BitString := do
  let tlv ← element tagBitString
  liftDer (decodeBitString tlv.contents)

def spki : Parser Spki := do
  let tlv ← element tagSequence
  let (alg, key) ← StateT.lift <| parseAll (do pure (← algorithmIdentifier, ← bitString))
    tlv.contents
  pure ⟨alg, key, tlv.encoding⟩

/-! ## Extensions (RFC 5280 §4.1.2.9, §4.2) -/

/-- `Extension ::= SEQUENCE { extnID OBJECT IDENTIFIER, critical BOOLEAN DEFAULT FALSE,
extnValue OCTET STRING }`. -/
structure Extension where
  id : List Nat
  critical : Bool
  value : Bytes
  deriving Inhabited

def extension : Parser Extension := do
  let tlv ← element tagSequence
  StateT.lift <| parseAll (do
    let id ← oid
    let critical ← match ← optionalElement tagBoolean with
      | none => pure false
      | some b => do
        let v ← liftDer (decodeBoolean b.contents)
        -- X.690 §11.5: a component equal to its DEFAULT is omitted.
        if !v then throw (.der .explicitDefault)
        pure true
    let value ← element tagOctetString
    pure ⟨id, critical, value.contents⟩) tlv.contents

/-! ## TBSCertificate and Certificate -/

/-- A decoded `TBSCertificate`. `version` is 0, 1 or 2 for v1, v2 and v3. The `…Encoding` fields
are the encodings of the fields a `TBSCertificateLogEntry` copies; absent optional fields have
empty encodings. -/
structure TbsCertificate where
  version : Nat
  versionEncoding : Bytes
  serial : Int
  signature : AlgorithmIdentifier
  issuer : Name
  validity : Validity
  subject : Name
  spki : Spki
  issuerUniqueId : Option BitString
  subjectUniqueId : Option BitString
  extensions : List Extension
  /-- The encodings after `subjectPublicKeyInfo`: the unique identifiers and `[3]` extensions. -/
  afterSpki : Bytes
  encoding : Bytes
  deriving Inhabited

/-- A decoded `Certificate`. -/
structure Certificate where
  tbs : TbsCertificate
  signatureAlgorithm : AlgorithmIdentifier
  signatureValue : BitString
  encoding : Bytes
  deriving Inhabited

/-- `version [0] EXPLICIT Version DEFAULT v1`, `Version ::= INTEGER { v1(0), v2(1), v3(2) }`:
absent is v1, and an explicit v1 is the DEFAULT that X.690 §11.5 omits. -/
def version : Parser (Nat × Bytes) := do
  match ← optionalElement (ctxC 0) with
  | none => pure (0, [])
  | some tlv => do
    let v ← StateT.lift (parseAll integer tlv.contents)
    if v = 0 then throw (.der .explicitDefault)
    if v = 1 then pure (1, tlv.encoding)
    else if v = 2 then pure (2, tlv.encoding)
    else throw .version

/-- An IMPLICIT `[n]` UniqueIdentifier (a BIT STRING, RFC 5280 §4.1.2.8). -/
def uniqueId (n : Nat) : Parser (Option BitString) := do
  match ← optionalElement (ctx n) with
  | none => pure none
  | some tlv => some <$> liftDer (decodeBitString tlv.contents)

/-- `Extensions ::= SEQUENCE SIZE (1..MAX) OF Extension`, each extension at most once
(RFC 5280 §4.2). -/
def extensions : Parser (List Extension) := do
  match ← optionalElement (ctxC 3) with
  | none => pure []
  | some outer => do
    let exts ← StateT.lift <| parseAll (do
      let seq ← element tagSequence
      StateT.lift (sequenceOf extension seq.contents)) outer.contents
    if exts.isEmpty then throw .emptyList
    let ids := exts.map (·.id)
    if ids.eraseDups.length ≠ ids.length then throw .duplicateExtension
    pure exts

def tbsCertificate : Parser TbsCertificate := do
  let tlv ← element tagSequence
  StateT.lift <| parseAll (do
    let (version, versionEncoding) ← version
    let serial ← integer
    let signature ← algorithmIdentifier
    let issuer ← name
    let validity ← validity
    let subject ← name
    let spki ← spki
    let afterSpki ← get
    let issuerUniqueId ← uniqueId 1
    let subjectUniqueId ← uniqueId 2
    let extensions ← extensions
    if (issuerUniqueId.isSome ∨ subjectUniqueId.isSome) ∧ version = 0 then throw .version
    if !extensions.isEmpty ∧ version ≠ 2 then throw .version
    pure { version, versionEncoding, serial, signature, issuer, validity, subject, spki,
           issuerUniqueId, subjectUniqueId, extensions, afterSpki,
           encoding := tlv.encoding }) tlv.contents

/-- Decodes exactly one DER `Certificate`. `signatureAlgorithm` must equal
`tbsCertificate.signature` (RFC 5280 §4.1.1.2: "MUST contain the same algorithm identifier");
the comparison is of the DER encodings, which are unique. A `signatureValue` that isn't whole
octets is `badSignature`, a signature that isn't the encoding its algorithm specifies:
RFC 5280 §4.1.1.3 puts the algorithm's signature in the BIT STRING, and every signature
algorithm's value is an octet string placed there whole (RFC 3279 §2.2 and §2.2.3, RFC 4055
§3.2, RFC 8410 §6, RFC 9881 §3, and draft-ietf-plants-merkle-tree-certs-09 §6.2's `MTCProof`).
`verifySignature` checks it too, but a trust anchor's signature is never verified. -/
def Certificate.decode (input : Bytes) : Except Error Certificate :=
  parseAll (do
    let tlv ← element tagSequence
    let (tbs, alg, sig) ← StateT.lift <| parseAll (do
      pure (← tbsCertificate, ← algorithmIdentifier, ← bitString)) tlv.contents
    if alg.encoding ≠ tbs.signature.encoding then throw .signatureAlgorithmMismatch
    if sig.unused ≠ 0 then throw .badSignature
    pure ⟨tbs, alg, sig, tlv.encoding⟩) input

/-- The extension with object identifier `id`, if present. -/
def TbsCertificate.extension? (t : TbsCertificate) (id : List Nat) : Option Extension :=
  t.extensions.find? (·.id = id)

end X509.Spec
