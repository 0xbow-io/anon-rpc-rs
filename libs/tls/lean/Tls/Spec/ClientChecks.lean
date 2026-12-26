import Tls.Spec.Messages
import Tls.Spec.KeySchedule

/-!
# The client's checks on the server's first flight (RFC 9846 sections 4.2.3, 4.2.4, 4.3, 4.3.1,
4.2.8, 4.2.11, 4.3.1, 4.4.4)

What a client that sent a given ClientHello must verify in a HelloRetryRequest, ServerHello,
EncryptedExtensions and Finished, each with the alert the text names.
-/

namespace Tls.Spec

/-- Section 4.3.1: "This document describes TLS 1.3, which uses the version 0x0304." -/
def tls13 : Nat := 0x0304

/-- What a ClientHello offered, as the checks need it. -/
structure Offer where
  legacySessionId : ByteArray
  cipherSuites : List Nat
  versions : List Nat
  supportedGroups : List Nat
  keyShareGroups : List Nat
  pskCount : Nat
  pskModes : List Nat
  extensionTypes : List Nat

/-- The offer a ClientHello makes. -/
def Offer.ofClientHello (ch : ClientHello) : Offer :=
  let vs := ch.extensions
  { legacySessionId := ch.legacySessionId
    cipherSuites := ch.cipherSuites
    versions := match findExtension ExtensionType.supportedVersions vs with
      | some (.supportedVersionsClient v) => v
      | _ => []
    supportedGroups := match findExtension ExtensionType.supportedGroups vs with
      | some (.supportedGroups g) => g
      | _ => []
    keyShareGroups := match findExtension ExtensionType.keyShare vs with
      | some (.keyShareClient es) => es.map (·.group)
      | _ => []
    pskCount := match findExtension ExtensionType.preSharedKey vs with
      | some (.preSharedKeyClient ids _) => ids.length
      | _ => 0
    pskModes := match findExtension ExtensionType.pskKeyExchangeModes vs with
      | some (.pskKeyExchangeModes ms) => ms
      | _ => []
    extensionTypes := vs.map (·.type) }

/-- Section 4.2.3's downgrade sentinels, the last 8 bytes of a TLS 1.2 or TLS 1.1 ServerHello's
Random from a TLS 1.3 server: `44 4F 57 4E 47 52 44 01` and `44 4F 57 4E 47 52 44 00`. -/
def downgradeSentinels : List ByteArray :=
  [⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x01]⟩,
   ⟨#[0x44, 0x4F, 0x57, 0x4E, 0x47, 0x52, 0x44, 0x00]⟩]

/-- Fails with `a` unless `c` holds. -/
def ensure (c : Bool) (a : AlertDescription) : Except AlertDescription Unit :=
  if c then pure () else throw a

/-- The checks section 4.2.3 makes of every server_hello message's fixed fields, which section
4.2.4 applies to the HelloRetryRequest too: `legacy_session_id_echo` "that does not match what it
sent", a cipher suite "that was not offered", and a `legacy_compression_method` that is not 0 are
each `illegal_parameter`. Then section 4.3.1's version: without "supported_versions" the server
negotiated TLS 1.2 or below, and a TLS 1.3-only client checks the downgrade sentinels
(`illegal_parameter` on a match) and otherwise refuses the version (`protocol_version`); a
selected version "not offered by the client or ... prior to TLS 1.3" is `illegal_parameter`. Every
extension must have been offered (section 4.3: "Upon receiving such an extension, an endpoint
MUST abort the handshake with an "unsupported_extension" alert"), with "the exception of the
"cookie" extension in the HelloRetryRequest". -/
def checkServerHelloCommon (o : Offer) (sh : ServerHello) (retry : Bool) :
    Except AlertDescription Nat := do
  ensure (bytesEq sh.legacySessionIdEcho o.legacySessionId) .illegalParameter
  ensure (o.cipherSuites.contains sh.cipherSuite) .illegalParameter
  ensure (sh.legacyCompressionMethod = 0) .illegalParameter
  match findExtension ExtensionType.supportedVersions sh.extensions with
  | some (.supportedVersionsServer v) =>
    ensure (o.versions.contains v && v ≥ tls13) .illegalParameter
    for e in sh.extensions do
      ensure (o.extensionTypes.contains e.type || (retry && e.type = ExtensionType.cookie))
        .unsupportedExtension
    pure v
  | _ =>
    ensure (!downgradeSentinels.any (bytesEq (sh.random.extract 24 32))) .illegalParameter
    throw .protocolVersion

/-- What a HelloRetryRequest asks for: the cipher suite, version and group to retry with, and
the cookie to echo. -/
structure RetryRequest where
  cipherSuite : Nat
  version : Nat
  selectedGroup : Option Nat
  cookie : Option ByteArray

/-- Section 4.2.4's and 4.3.8's checks of a HelloRetryRequest against the first ClientHello:
`checkServerHelloCommon`; a selected group not "provided in the "supported_groups" extension in
the original ClientHello" or "provided in the "key_share" extension in the original ClientHello"
is `illegal_parameter`; and "Clients MUST abort the handshake with an "illegal_parameter" alert if
the HelloRetryRequest would not result in any change in the ClientHello", which, of section
4.2.4's HelloRetryRequest extensions, only "key_share" and "cookie" change. -/
def checkHelloRetryRequest (o : Offer) (hrr : ServerHello) :
    Except AlertDescription RetryRequest := do
  let v ← checkServerHelloCommon o hrr true
  let group ← match findExtension ExtensionType.keyShare hrr.extensions with
    | some (.keyShareRetry g) => do
      ensure (o.supportedGroups.contains g && !o.keyShareGroups.contains g) .illegalParameter
      pure (some g)
    | _ => pure none
  let cookie := match findExtension ExtensionType.cookie hrr.extensions with
    | some (.cookie c) => some c
    | _ => none
  ensure (group.isSome || cookie.isSome) .illegalParameter
  pure { cipherSuite := hrr.cipherSuite, version := v, selectedGroup := group, cookie }

/-- What a ServerHello selects. -/
structure ServerSelection where
  cipherSuite : Nat
  keyShare : Option KeyShareEntry
  selectedPsk : Option Nat

/-- Section 4.2.3's, 4.3.8's and 4.3.11's checks of a ServerHello against the ClientHello it
answers and the HelloRetryRequest before it, if any: `checkServerHelloCommon`; after a
HelloRetryRequest, the cipher suite (section 4.2.4: "clients MUST check that the cipher suite
supplied in the ServerHello is the same as that in the HelloRetryRequest"), the version ("MUST be
retained in the ServerHello") and the group (section 4.3.8: "the client MUST verify that the
selected NamedGroup in the ServerHello is the same as that in the HelloRetryRequest") must not
change, each `illegal_parameter`; the server's key share must be "in the same group as the
KeyShareEntry value offered by the client" (`illegal_parameter`); section 4.3.11: "Clients MUST
verify that the server's selected_identity is within the range supplied by the client ... and
that a server "key_share" extension is present if required by the ClientHello
"psk_key_exchange_modes" extension" (`illegal_parameter`); and a ServerHello with neither a key
share nor a PSK lacks an extension mandatory for the negotiation (`missing_extension`, section
6.2). -/
def checkServerHello (o : Offer) (retry : Option RetryRequest) (sh : ServerHello) :
    Except AlertDescription ServerSelection := do
  let v ← checkServerHelloCommon o sh false
  let ks := match findExtension ExtensionType.keyShare sh.extensions with
    | some (.keyShareServer e) => some e
    | _ => none
  let psk := match findExtension ExtensionType.preSharedKey sh.extensions with
    | some (.preSharedKeyServer i) => some i
    | _ => none
  match retry with
  | some r =>
    ensure (sh.cipherSuite = r.cipherSuite && v = r.version) .illegalParameter
    match r.selectedGroup, ks with
    | some g, some e => ensure (e.group = g) .illegalParameter
    | _, _ => pure ()
  | none => pure ()
  match ks with
  | some e => ensure (o.keyShareGroups.contains e.group) .illegalParameter
  | none => pure ()
  match psk with
  | some i =>
    ensure (i < o.pskCount) .illegalParameter
    -- Section 4.3.9: psk_ke(0) is "PSK-only key establishment"; without it the server must send
    -- a key share.
    ensure (ks.isSome || o.pskModes.contains 0) .illegalParameter
  | none => ensure ks.isSome .missingExtension
  pure { cipherSuite := sh.cipherSuite, keyShare := ks, selectedPsk := psk }

/-- Section 4.3's and 4.3.11's checks of EncryptedExtensions: every extension must have been
offered (`unsupported_extension`), and "If the server supplies an "early_data" extension, the
client MUST verify that the server's selected_identity is 0" (`illegal_parameter`). -/
def checkEncryptedExtensions (o : Offer) (selectedPsk : Option Nat) (ee : List ExtensionValue) :
    Except AlertDescription Unit := do
  for e in ee do
    ensure (o.extensionTypes.contains e.type) .unsupportedExtension
  if ee.any (·.type = ExtensionType.earlyData) then
    ensure (selectedPsk = some 0) .illegalParameter

/-- Section 4.5.3: "Recipients of Finished messages MUST verify that the contents are correct and
if incorrect MUST terminate the connection with a "decrypt_error" alert." -/
def checkFinished (H : Sha2.Spec.HashFunction) (baseKey transcriptHashValue received : ByteArray) :
    Except AlertDescription Unit :=
  match verifyDataFromHash H baseKey transcriptHashValue with
  | some expected => ensure (bytesEq expected received) .decryptError
  | none => throw .internalError

end Tls.Spec
