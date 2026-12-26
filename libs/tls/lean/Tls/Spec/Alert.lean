import Tls.Spec.Bytes

/-!
# Alerts (RFC 9846 section 6 and appendix B.2)

The alerts this specification raises, with their appendix B.2 codes. Every alert a TLS 1.3 client
sends on a handshake failure is fatal (section 6: "All alerts listed in Section 6.2 MUST be sent
with AlertLevel=fatal"); `close_notify` and `user_canceled` are the closure alerts of section 6.1.
-/

namespace Tls.Spec

/-- Appendix B.2's `AlertLevel`. -/
inductive AlertLevel where
  | warning
  | fatal
  deriving DecidableEq, Repr

/-- Appendix B.2's codes for `AlertLevel`. -/
def AlertLevel.code : AlertLevel → Nat
  | .warning => 1
  | .fatal => 2

/-- Appendix B.2's `AlertDescription`, the values a TLS 1.3 implementation may send (the
`_RESERVED` values are left out: section B says implementations "MUST NOT send them"). -/
inductive AlertDescription where
  | closeNotify
  | unexpectedMessage
  | badRecordMac
  | recordOverflow
  | handshakeFailure
  | badCertificate
  | unsupportedCertificate
  | certificateRevoked
  | certificateExpired
  | certificateUnknown
  | illegalParameter
  | unknownCa
  | accessDenied
  | decodeError
  | decryptError
  | protocolVersion
  | insufficientSecurity
  | internalError
  | inappropriateFallback
  | userCanceled
  | missingExtension
  | unsupportedExtension
  | unrecognizedName
  | badCertificateStatusResponse
  | unknownPskIdentity
  | certificateRequired
  | generalError
  | noApplicationProtocol
  deriving DecidableEq, Repr

/-- Appendix B.2's code for each description. -/
def AlertDescription.code : AlertDescription → Nat
  | .closeNotify => 0
  | .unexpectedMessage => 10
  | .badRecordMac => 20
  | .recordOverflow => 22
  | .handshakeFailure => 40
  | .badCertificate => 42
  | .unsupportedCertificate => 43
  | .certificateRevoked => 44
  | .certificateExpired => 45
  | .certificateUnknown => 46
  | .illegalParameter => 47
  | .unknownCa => 48
  | .accessDenied => 49
  | .decodeError => 50
  | .decryptError => 51
  | .protocolVersion => 70
  | .insufficientSecurity => 71
  | .internalError => 80
  | .inappropriateFallback => 86
  | .userCanceled => 90
  | .missingExtension => 109
  | .unsupportedExtension => 110
  | .unrecognizedName => 112
  | .badCertificateStatusResponse => 113
  | .unknownPskIdentity => 115
  | .certificateRequired => 116
  | .generalError => 117
  | .noApplicationProtocol => 120

/-- Every description, for decoding by code. -/
def AlertDescription.all : List AlertDescription :=
  [.closeNotify, .unexpectedMessage, .badRecordMac, .recordOverflow, .handshakeFailure,
    .badCertificate, .unsupportedCertificate, .certificateRevoked, .certificateExpired,
    .certificateUnknown, .illegalParameter, .unknownCa, .accessDenied, .decodeError,
    .decryptError, .protocolVersion, .insufficientSecurity, .internalError,
    .inappropriateFallback, .userCanceled, .missingExtension, .unsupportedExtension,
    .unrecognizedName, .badCertificateStatusResponse, .unknownPskIdentity, .certificateRequired,
    .generalError, .noApplicationProtocol]

/-- The description with appendix B.2 code `c`, if TLS 1.3 sends it. -/
def AlertDescription.ofCode? (c : Nat) : Option AlertDescription :=
  AlertDescription.all.find? (·.code = c)

/-- The level a description is sent at: section 6.1 lets `close_notify` and `user_canceled` be
sent as warnings, and section 6 makes every section 6.2 alert fatal. -/
def AlertDescription.level : AlertDescription → AlertLevel
  | .closeNotify => .warning
  | .userCanceled => .warning
  | _ => .fatal

/-- Appendix B.2's `struct { AlertLevel level; AlertDescription description; } Alert;`. -/
def encodeAlert (d : AlertDescription) : ByteArray := u8 d.level.code ++ u8 d.code

end Tls.Spec
