import Tls.Spec.Codec

/-!
# Extensions (RFC 9846 section 4.3, RFC 6066 section 3, RFC 7301 section 3.1)

The extensions a TLS 1.3 client sends or reads, decoded into typed values by the message they
appear in, with section 4.3's rules on each extension block: no two of one type, a recognized
extension only in the messages section 4.3's table allows ("MUST abort the handshake with an
"illegal_parameter" alert"), and `pre_shared_key` last in a ClientHello. Extensions this
specification does not interpret are kept as opaque bytes.
-/

namespace Tls.Spec

/-- The messages that carry extensions, as section 4.3's table names them: CH, SH, HRR, EE, CR, CT
and NST. -/
inductive MessageKind where
  | clientHello
  | serverHello
  | helloRetryRequest
  | encryptedExtensions
  | certificateRequest
  | certificate
  | newSessionTicket
  deriving DecidableEq, Repr

-- Section 4.3's `ExtensionType` codes this specification uses by name.
namespace ExtensionType
def serverName : Nat := 0
def maxFragmentLength : Nat := 1
def statusRequest : Nat := 5
def supportedGroups : Nat := 10
def signatureAlgorithms : Nat := 13
def useSrtp : Nat := 14
def heartbeat : Nat := 15
def alpn : Nat := 16
def signedCertificateTimestamp : Nat := 18
def clientCertificateType : Nat := 19
def serverCertificateType : Nat := 20
def padding : Nat := 21
def preSharedKey : Nat := 41
def earlyData : Nat := 42
def supportedVersions : Nat := 43
def cookie : Nat := 44
def pskKeyExchangeModes : Nat := 45
def certificateAuthorities : Nat := 47
def oidFilters : Nat := 48
def postHandshakeAuth : Nat := 49
def signatureAlgorithmsCert : Nat := 50
def keyShare : Nat := 51
end ExtensionType

/-- Section 4.3's table: the messages each recognized extension may appear in. `none` for an
extension the table does not list, which the receiver does not recognize. The table lists
server_name for CR too, but RFC 9261 section 8.1's registry note limits that to a
ClientCertificateRequest of a client-generated authenticator request, which is not a handshake
CertificateRequest. -/
def allowedIn (type : Nat) : Option (List MessageKind) :=
  open MessageKind in
  if type = ExtensionType.serverName then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.maxFragmentLength then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.statusRequest then some [clientHello, certificateRequest, certificate]
  else if type = ExtensionType.supportedGroups then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.signatureAlgorithms then some [clientHello, certificateRequest]
  else if type = ExtensionType.useSrtp then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.heartbeat then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.alpn then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.signedCertificateTimestamp then
    some [clientHello, certificateRequest, certificate]
  else if type = ExtensionType.clientCertificateType then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.serverCertificateType then some [clientHello, encryptedExtensions]
  else if type = ExtensionType.padding then some [clientHello]
  else if type = ExtensionType.keyShare then some [clientHello, serverHello, helloRetryRequest]
  else if type = ExtensionType.preSharedKey then some [clientHello, serverHello]
  else if type = ExtensionType.pskKeyExchangeModes then some [clientHello]
  else if type = ExtensionType.earlyData then
    some [clientHello, encryptedExtensions, newSessionTicket]
  else if type = ExtensionType.cookie then some [clientHello, helloRetryRequest]
  else if type = ExtensionType.supportedVersions then
    some [clientHello, serverHello, helloRetryRequest]
  else if type = ExtensionType.certificateAuthorities then some [clientHello, certificateRequest]
  else if type = ExtensionType.oidFilters then some [certificateRequest]
  else if type = ExtensionType.postHandshakeAuth then some [clientHello]
  else if type = ExtensionType.signatureAlgorithmsCert then some [clientHello, certificateRequest]
  else none

/-- Section 4.3.8's `KeyShareEntry`: `NamedGroup group; opaque key_exchange<1..2^16-1>;`. -/
structure KeyShareEntry where
  group : Nat
  keyExchange : ByteArray

/-- Section 4.3.11's `PskIdentity`: `opaque identity<1..2^16-1>; uint32 obfuscated_ticket_age;`.
-/
structure PskIdentity where
  identity : ByteArray
  obfuscatedTicketAge : Nat

/-- RFC 6066 section 3's `ServerName`: a `NameType` and its name. "all future data structures
associated with new NameTypes MUST begin with a 16-bit length field", so every name is a vector
with a two-byte length; `host_name(0)`'s is `HostName<1..2^16-1>`. -/
structure ServerName where
  nameType : Nat
  name : ByteArray

/-- An extension's typed contents. -/
inductive ExtensionValue where
  /-- RFC 6066 section 3's `ServerNameList` (CH). -/
  | serverNameList (names : List ServerName)
  /-- RFC 6066 section 3's server acknowledgement: "The "extension_data" field of this extension
  SHALL be empty" (EE). -/
  | serverNameAck
  /-- Section 4.3.7's `NamedGroupList` (CH, EE). -/
  | supportedGroups (groups : List Nat)
  /-- Section 4.3.3's `SignatureSchemeList` in "signature_algorithms" (CH, CR). -/
  | signatureAlgorithms (schemes : List Nat)
  /-- Section 4.3.3's `SignatureSchemeList` in "signature_algorithms_cert" (CH, CR). -/
  | signatureAlgorithmsCert (schemes : List Nat)
  /-- RFC 7301 section 3.1's `ProtocolNameList` (CH: two bytes or more; EE: "MUST contain exactly
  one "ProtocolName""). -/
  | alpn (protocols : List ByteArray)
  /-- Section 4.3.8's `KeyShareClientHello` (CH). -/
  | keyShareClient (entries : List KeyShareEntry)
  /-- Section 4.3.8's `KeyShareServerHello` (SH). -/
  | keyShareServer (entry : KeyShareEntry)
  /-- Section 4.3.8's `KeyShareHelloRetryRequest` (HRR). -/
  | keyShareRetry (selectedGroup : Nat)
  /-- Section 4.3.1's `ProtocolVersion versions<2..254>` (CH). -/
  | supportedVersionsClient (versions : List Nat)
  /-- Section 4.3.1's `ProtocolVersion selected_version` (SH, HRR). -/
  | supportedVersionsServer (version : Nat)
  /-- Section 4.3.2's `opaque cookie<1..2^16-1>` (CH, HRR). -/
  | cookie (cookie : ByteArray)
  /-- Section 4.3.9's `PskKeyExchangeMode ke_modes<1..255>` (CH). -/
  | pskKeyExchangeModes (modes : List Nat)
  /-- Section 4.3.10's `Empty` early_data indication (CH, EE). -/
  | earlyData
  /-- Section 4.3.10's `uint32 max_early_data_size` (NST). -/
  | earlyDataMax (size : Nat)
  /-- Section 4.3.11's `OfferedPsks` (CH). -/
  | preSharedKeyClient (identities : List PskIdentity) (binders : List ByteArray)
  /-- Section 4.3.11's `uint16 selected_identity` (SH). -/
  | preSharedKeyServer (selectedIdentity : Nat)
  /-- Any other extension, its `extension_data` uninterpreted. -/
  | opaque (type : Nat) (data : ByteArray)

/-- The `ExtensionType` of a value. -/
def ExtensionValue.type : ExtensionValue → Nat
  | .serverNameList _ | .serverNameAck => ExtensionType.serverName
  | .supportedGroups _ => ExtensionType.supportedGroups
  | .signatureAlgorithms _ => ExtensionType.signatureAlgorithms
  | .signatureAlgorithmsCert _ => ExtensionType.signatureAlgorithmsCert
  | .alpn _ => ExtensionType.alpn
  | .keyShareClient _ | .keyShareServer _ | .keyShareRetry _ => ExtensionType.keyShare
  | .supportedVersionsClient _ | .supportedVersionsServer _ => ExtensionType.supportedVersions
  | .cookie _ => ExtensionType.cookie
  | .pskKeyExchangeModes _ => ExtensionType.pskKeyExchangeModes
  | .earlyData | .earlyDataMax _ => ExtensionType.earlyData
  | .preSharedKeyClient _ _ | .preSharedKeyServer _ => ExtensionType.preSharedKey
  | .opaque t _ => t

section Encode

open Encoder

def encodeKeyShareEntry (e : KeyShareEntry) : Except EncodeError ByteArray := do
  pure ((← uint 2 e.group) ++ (← vector 1 (2 ^ 16 - 1) e.keyExchange))

def encodePskIdentity (p : PskIdentity) : Except EncodeError ByteArray := do
  pure ((← vector 1 (2 ^ 16 - 1) p.identity) ++ (← uint 4 p.obfuscatedTicketAge))

def encodeServerName (s : ServerName) : Except EncodeError ByteArray := do
  let floor := if s.nameType = 0 then 1 else 0
  pure ((← uint 1 s.nameType) ++ (← vector floor (2 ^ 16 - 1) s.name))

/-- The `binders<33..2^16-1>` vector of `PskBinderEntry<32..255>` values (section 4.3.11). -/
def encodeBinders (binders : List ByteArray) : Except EncodeError ByteArray := do
  vectorOf 33 (2 ^ 16 - 1) (← binders.mapM (vector 32 255))

/-- An extension's `extension_data`. -/
def encodeExtensionData : ExtensionValue → Except EncodeError ByteArray
  | .serverNameList names => do vectorOf 1 (2 ^ 16 - 1) (← names.mapM encodeServerName)
  | .serverNameAck => pure ByteArray.empty
  | .supportedGroups gs => u16Vector 2 (2 ^ 16 - 1) gs
  | .signatureAlgorithms ss => u16Vector 2 (2 ^ 16 - 2) ss
  | .signatureAlgorithmsCert ss => u16Vector 2 (2 ^ 16 - 2) ss
  | .alpn ps => do vectorOf 2 (2 ^ 16 - 1) (← ps.mapM (vector 1 255))
  | .keyShareClient es => do vectorOf 0 (2 ^ 16 - 1) (← es.mapM encodeKeyShareEntry)
  | .keyShareServer e => encodeKeyShareEntry e
  | .keyShareRetry g => uint 2 g
  | .supportedVersionsClient vs => u16Vector 2 254 vs
  | .supportedVersionsServer v => uint 2 v
  | .cookie c => vector 1 (2 ^ 16 - 1) c
  | .pskKeyExchangeModes ms => do vector 1 255 (concatAll (← ms.mapM (uint 1)))
  | .earlyData => pure ByteArray.empty
  | .earlyDataMax n => uint 4 n
  | .preSharedKeyClient ids binders => do
    pure ((← vectorOf 7 (2 ^ 16 - 1) (← ids.mapM encodePskIdentity)) ++ (← encodeBinders binders))
  | .preSharedKeyServer i => uint 2 i
  | .opaque _ d => pure d

/-- Section 4.3's `Extension`: `ExtensionType extension_type; opaque extension_data<0..2^16-1>;`.
-/
def encodeExtension (v : ExtensionValue) : Except EncodeError ByteArray := do
  pure ((← uint 2 v.type) ++ (← vector 0 (2 ^ 16 - 1) (← encodeExtensionData v)))

/-- An extension block `Extension extensions<floor..ceiling>`. -/
def encodeExtensions (floor ceiling : Nat) (vs : List ExtensionValue) :
    Except EncodeError ByteArray := do
  vectorOf floor ceiling (← vs.mapM encodeExtension)

end Encode

section Decode

open Decoder

def decodeKeyShareEntry : Decoder KeyShareEntry := do
  let group ← Decoder.u16
  let keyExchange ← vector 1 (2 ^ 16 - 1)
  pure { group, keyExchange }

def decodePskIdentity : Decoder PskIdentity := do
  let identity ← vector 1 (2 ^ 16 - 1)
  let obfuscatedTicketAge ← Decoder.u32
  pure { identity, obfuscatedTicketAge }

def decodeServerName : Decoder ServerName := do
  let nameType ← Decoder.u8
  let name ← vector (if nameType = 0 then 1 else 0) (2 ^ 16 - 1)
  pure { nameType, name }

/-- Whether a list has two equal elements. -/
def hasDuplicate : List Nat → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDuplicate xs

/-- The body of an extension of type `type` in a message of kind `kind`. -/
def decodeExtensionData (kind : MessageKind) (type : Nat) : Decoder ExtensionValue :=
  if type = ExtensionType.serverName then
    if kind = .clientHello then do
      let names ← vectorOf 1 (2 ^ 16 - 1) decodeServerName
      -- RFC 6066 section 3: "The ServerNameList MUST NOT contain more than one name of the same
      -- name_type."
      require (!hasDuplicate (names.map (·.nameType))) .illegal
      pure (.serverNameList names)
    else pure .serverNameAck
  else if type = ExtensionType.supportedGroups then
    .supportedGroups <$> u16Vector 2 (2 ^ 16 - 1)
  else if type = ExtensionType.signatureAlgorithms then
    .signatureAlgorithms <$> u16Vector 2 (2 ^ 16 - 2)
  else if type = ExtensionType.signatureAlgorithmsCert then
    .signatureAlgorithmsCert <$> u16Vector 2 (2 ^ 16 - 2)
  else if type = ExtensionType.alpn then do
    let ps ← vectorOf 2 (2 ^ 16 - 1) (vector 1 255)
    if kind = .encryptedExtensions then require (ps.length = 1) .illegal
    pure (.alpn ps)
  else if type = ExtensionType.keyShare then
    match kind with
    | .clientHello => .keyShareClient <$> vectorOf 0 (2 ^ 16 - 1) decodeKeyShareEntry
    | .helloRetryRequest => .keyShareRetry <$> Decoder.u16
    | _ => .keyShareServer <$> decodeKeyShareEntry
  else if type = ExtensionType.supportedVersions then
    if kind = .clientHello then .supportedVersionsClient <$> u16Vector 2 254
    else .supportedVersionsServer <$> Decoder.u16
  else if type = ExtensionType.cookie then .cookie <$> vector 1 (2 ^ 16 - 1)
  else if type = ExtensionType.pskKeyExchangeModes then do
    let b ← vector 1 255
    pure (.pskKeyExchangeModes (b.toList.map (·.toNat)))
  else if type = ExtensionType.earlyData then
    if kind = .newSessionTicket then .earlyDataMax <$> Decoder.u32 else pure .earlyData
  else if type = ExtensionType.preSharedKey then
    if kind = .clientHello then do
      let ids ← vectorOf 7 (2 ^ 16 - 1) decodePskIdentity
      let binders ← vectorOf 33 (2 ^ 16 - 1) (vector 32 255)
      pure (.preSharedKeyClient ids binders)
    else .preSharedKeyServer <$> Decoder.u16
  else do
    let n ← remaining
    .opaque type <$> take n

/-- One `Extension` of a message of kind `kind`: the type, then the body decoded from the whole of
`extension_data`. A recognized extension outside section 4.3's table for this message is
`illegal`. -/
def decodeExtension (kind : MessageKind) : Decoder ExtensionValue := do
  let type ← Decoder.u16
  let data ← vector 0 (2 ^ 16 - 1)
  match allowedIn type with
  | some kinds => require (kinds.contains kind) .illegal
  | none => pure ()
  within data (decodeExtensionData kind type)

/-- An extension block `Extension extensions<floor..ceiling>` of a message of kind `kind`, with
section 4.3's block rules: "There MUST NOT be more than one extension of the same type in a given
extension block", and in a ClientHello "pre_shared_key" "MUST be the last extension". Section 4.3
names no alert for either, so both are `illegal`, `illegal_parameter` by the note at the end of
section 6. -/
def decodeExtensions (kind : MessageKind) (floor ceiling : Nat) :
    Decoder (List ExtensionValue) := do
  let vs ← vectorOf floor ceiling (decodeExtension kind)
  require (!hasDuplicate (vs.map (·.type))) .illegal
  if kind = .clientHello then
    let types := vs.map (·.type)
    require (!(types.dropLast.contains ExtensionType.preSharedKey)) .illegal
  pure vs

end Decode

/-- The extension of type `type` in a block, if present. -/
def findExtension (type : Nat) (vs : List ExtensionValue) : Option ExtensionValue :=
  vs.find? (·.type = type)

end Tls.Spec
