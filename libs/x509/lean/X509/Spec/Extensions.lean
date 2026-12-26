import X509.Spec.Certificate

/-!
# The extensions a TLS client processes (RFC 5280 §4.2.1)

`basicConstraints` (§4.2.1.9), `keyUsage` (§4.2.1.3), `extKeyUsage` (§4.2.1.12),
`subjectAltName` (§4.2.1.6) and `nameConstraints` (§4.2.1.10), with `GeneralName`. The
certificate module is `IMPLICIT TAGS` (RFC 5280 Appendix A.2), so `GeneralName`'s tags replace
the alternatives' own, except `directoryName`, whose `Name` is a CHOICE and keeps its tag
(X.680 §31.2.7).
-/

namespace X509.Spec

open Der

/-- `id-ce` (RFC 5280 §4.2.1): `{ joint-iso-ccitt(2) ds(5) 29 }`. -/
def idCe (n : Nat) : List Nat := [2, 5, 29, n]

def idCeKeyUsage : List Nat := idCe 15
def idCeSubjectAltName : List Nat := idCe 17
def idCeBasicConstraints : List Nat := idCe 19
def idCeNameConstraints : List Nat := idCe 30
def idCeExtKeyUsage : List Nat := idCe 37

/-- `id-kp-serverAuth` (RFC 5280 §4.2.1.12): `{ id-kp 1 }`, `id-kp` being
`1.3.6.1.5.5.7.3`. -/
def idKpServerAuth : List Nat := [1, 3, 6, 1, 5, 5, 7, 3, 1]

/-! ## basicConstraints -/

/-- `BasicConstraints ::= SEQUENCE { cA BOOLEAN DEFAULT FALSE, pathLenConstraint INTEGER
(0..MAX) OPTIONAL }`. -/
structure BasicConstraints where
  ca : Bool
  pathLen : Option Nat
  deriving Inhabited

def BasicConstraints.decode (v : Bytes) : Except Error BasicConstraints := do
  let tlv ← parseAll (element tagSequence) v
  parseAll (do
    let ca ← match ← optionalElement tagBoolean with
      | none => pure false
      | some b => do
        let ca ← liftDer (decodeBoolean b.contents)
        -- X.690 §11.5: the DEFAULT FALSE is omitted.
        if !ca then throw (.der .explicitDefault)
        pure true
    let pathLen ← match ← optionalElement tagInteger with
      | none => pure none
      | some i => do
        let n ← liftDer (decodeInteger i.contents)
        if n < 0 then throw .pathLenNegative
        pure (some n.toNat)
    pure ⟨ca, pathLen⟩) tlv.contents

/-! ## keyUsage -/

/-- `KeyUsage ::= BIT STRING { digitalSignature (0), ..., keyCertSign (5), ... }`, a named bit
list, so DER drops its trailing zero bits (X.690 §11.2.2). -/
def KeyUsage.decode (v : Bytes) : Except Error BitString := do
  let tlv ← parseAll (element tagBitString) v
  let b ← liftDer (decodeBitString tlv.contents)
  if b.bytes.isEmpty then throw .keyUsageEmpty
  if !b.namedBitsMinimal then throw (.der .namedBitsTrailingZero)
  pure b

def keyUsageDigitalSignature : Nat := 0
def keyUsageKeyCertSign : Nat := 5

/-! ## extKeyUsage -/

/-- `ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId`. -/
def ExtKeyUsage.decode (v : Bytes) : Except Error (List (List Nat)) := do
  let tlv ← parseAll (element tagSequence) v
  let ids ← sequenceOf oid tlv.contents
  if ids.isEmpty then throw .emptyList
  pure ids

/-! ## GeneralName -/

/-- A `GeneralName`. The forms a TLS client compares are decoded; the rest keep their tag
number and encoding. -/
inductive GeneralName where
  /-- `rfc822Name [1] IA5String`. -/
  | rfc822Name (s : Bytes)
  /-- `dNSName [2] IA5String`. -/
  | dnsName (s : Bytes)
  /-- `directoryName [4] Name`. -/
  | directoryName (n : Name)
  /-- `uniformResourceIdentifier [6] IA5String`. -/
  | uri (s : Bytes)
  /-- `iPAddress [7] OCTET STRING`. -/
  | ipAddress (b : Bytes)
  /-- `otherName [0]`, `x400Address [3]`, `ediPartyName [5]` or `registeredID [8]`. -/
  | other (tagNumber : Nat) (encoding : Bytes)
  deriving Inhabited

/-- The `GeneralName` alternative's tag number: names of one form are compared with
constraints of the same form. -/
def GeneralName.form : GeneralName → Nat
  | .rfc822Name _ => 1
  | .dnsName _ => 2
  | .directoryName _ => 4
  | .uri _ => 6
  | .ipAddress _ => 7
  | .other n _ => n

/-- IA5String contents (X.680 §41.4, Table 8: the 128 characters of ISO 646). -/
def ia5 (c : Bytes) : Except Error Bytes :=
  if c.all (·.toNat < 128) then pure c else throw .ia5String

def generalName : Parser GeneralName := fun input => do
  let (tlv, after) ← liftDer (readTlv input)
  let t := tlv.tag
  if t.cls ≠ .contextSpecific then throw (.der .unexpectedTag)
  let primitive (n : Nat) := t = ctx n
  let g ← if primitive 1 then .rfc822Name <$> ia5 tlv.contents
    else if primitive 2 then .dnsName <$> ia5 tlv.contents
    else if t = ctxC 4 then .directoryName <$> parseAll name tlv.contents
    else if primitive 6 then .uri <$> ia5 tlv.contents
    else if primitive 7 then pure (.ipAddress tlv.contents)
    else if t = ctxC 0 ∨ t = ctxC 3 ∨ t = ctxC 5 then do
      discard (decodeElement tlv)
      pure (.other t.number tlv.encoding)
    else if primitive 8 then do
      discard (liftDer (decodeOid tlv.contents))
      pure (.other 8 tlv.encoding)
    else throw (.der .unexpectedTag)
  pure (g, after)

/-! ## subjectAltName -/

/-- `GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName`; an `iPAddress` is 4 octets for
IPv4 or 16 for IPv6 (RFC 5280 §4.2.1.6). -/
def GeneralNames.decode (v : Bytes) : Except Error (List GeneralName) := do
  let tlv ← parseAll (element tagSequence) v
  let names ← sequenceOf generalName tlv.contents
  if names.isEmpty then throw .emptyList
  for g in names do
    if let .ipAddress b := g then
      if b.length ≠ 4 ∧ b.length ≠ 16 then throw .ipAddressLength
  pure names

/-! ## nameConstraints -/

/-- Whether an octet is a run of one bits from the top followed by zero bits. -/
def prefixOctet (m : UInt8) : Bool := [0, 0x80, 0xc0, 0xe0, 0xf0, 0xf8, 0xfc, 0xfe, 0xff].contains m

/-- Whether a mask is one bits followed by zero bits (RFC 4632 §3.1's prefix form, which RFC 5280
§4.2.1.10's address-and-mask constraints use). -/
def prefixMask : Bytes → Bool
  | [] => true
  | 0xff :: rest => prefixMask rest
  | m :: rest => prefixOctet m ∧ rest.all (· = 0)

/-- `NameConstraints ::= SEQUENCE { permittedSubtrees [0] GeneralSubtrees OPTIONAL,
excludedSubtrees [1] GeneralSubtrees OPTIONAL }`, each subtree its `base`. -/
structure NameConstraints where
  permitted : Option (List GeneralName)
  excluded : List GeneralName
  deriving Inhabited

/-- `GeneralSubtree ::= SEQUENCE { base GeneralName, minimum [0] BaseDistance DEFAULT 0,
maximum [1] BaseDistance OPTIONAL }`. RFC 5280 §4.2.1.10: "the minimum MUST be zero, and maximum
MUST be absent"; an explicit zero is the DEFAULT that X.690 §11.5 omits. An `iPAddress` base is
an address and a prefix mask, 8 octets for IPv4 or 32 for IPv6. -/
def generalSubtree : Parser GeneralName := do
  let tlv ← element tagSequence
  StateT.lift <| parseAll (do
    let base ← generalName
    if let some m ← optionalElement (ctx 0) then
      let v ← liftDer (decodeInteger m.contents)
      if v = 0 then throw (.der .explicitDefault) else throw .nameConstraintsMinMax
    if (← optionalElement (ctx 1)).isSome then throw .nameConstraintsMinMax
    if let .ipAddress b := base then
      if b.length ≠ 8 ∧ b.length ≠ 32 then throw .ipAddressLength
      if !prefixMask (b.drop (b.length / 2)) then throw .ipMask
    pure base) tlv.contents

def generalSubtrees (tlv : Tlv) : Except Error (List GeneralName) := do
  let subtrees ← sequenceOf generalSubtree tlv.contents
  if subtrees.isEmpty then throw .emptyList
  pure subtrees

def NameConstraints.decode (v : Bytes) : Except Error NameConstraints := do
  let tlv ← parseAll (element tagSequence) v
  let (permitted, excluded) ← parseAll (do
    let p ← optionalElement (ctxC 0)
    let e ← optionalElement (ctxC 1)
    pure (p, e)) tlv.contents
  if permitted.isNone ∧ excluded.isNone then throw .nameConstraintsEmpty
  let permitted ← permitted.mapM generalSubtrees
  let excluded ← match excluded with
    | some e => generalSubtrees e
    | none => pure []
  pure ⟨permitted, excluded⟩

/-! ## The extensions of one certificate -/

/-- The extensions a TLS client processes, decoded. Every certificate's recognized extensions
decode whether or not they are critical, so a malformed one is refused either way. -/
structure Extensions where
  basicConstraints : Option BasicConstraints
  keyUsage : Option BitString
  extKeyUsage : Option (List (List Nat))
  subjectAltName : Option (List GeneralName)
  nameConstraints : Option NameConstraints
  /-- Critical extensions this profile doesn't process (RFC 5280 §6.1.4 o). -/
  unknownCritical : Bool
  deriving Inhabited

/-- The object identifiers of the extensions this profile processes. -/
def recognizedExtensions : List (List Nat) :=
  [idCeBasicConstraints, idCeKeyUsage, idCeExtKeyUsage, idCeSubjectAltName, idCeNameConstraints]

def Extensions.decode (t : TbsCertificate) : Except Error Extensions := do
  let get {α : Type} (id : List Nat) (f : Bytes → Except Error α) : Except Error (Option α) :=
    (t.extension? id).mapM (f ·.value)
  pure {
    basicConstraints := ← get idCeBasicConstraints BasicConstraints.decode
    keyUsage := ← get idCeKeyUsage KeyUsage.decode
    extKeyUsage := ← get idCeExtKeyUsage ExtKeyUsage.decode
    subjectAltName := ← get idCeSubjectAltName GeneralNames.decode
    nameConstraints := ← get idCeNameConstraints NameConstraints.decode
    unknownCritical := t.extensions.any fun e => e.critical ∧ !recognizedExtensions.contains e.id }

end X509.Spec
