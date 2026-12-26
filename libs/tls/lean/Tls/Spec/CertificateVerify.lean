import Tls.Spec.Bytes

/-!
# The CertificateVerify signed content (RFC 9846 section 4.5.2)

"The digital signature is then computed over the concatenation of: A string that consists of
octet 32 (0x20) repeated 64 times; The context string; A single 0 byte which serves as the
separator; The content to be signed", the content being `Transcript-Hash(Handshake Context,
Certificate)`. Verifying the signature itself is the signature specifications' and the X.509
specification's; a failed verification is `decrypt_error` ("If the verification fails, the
receiver MUST terminate the handshake with a "decrypt_error" alert").
-/

namespace Tls.Spec

/-- Section 4.5.2: "The context string for a server signature is "TLS 1.3, server
CertificateVerify". The context string for a client signature is "TLS 1.3, client
CertificateVerify"." -/
def certificateVerifyContext (server : Bool) : ByteArray :=
  if server then ascii "TLS 1.3, server CertificateVerify"
  else ascii "TLS 1.3, client CertificateVerify"

/-- Section 4.5.2's signed content: 64 bytes of 0x20, the context string, 0x00, the transcript
hash. -/
def certificateVerifyContent (server : Bool) (transcriptHashValue : ByteArray) : ByteArray :=
  ⟨Array.replicate 64 0x20⟩ ++ certificateVerifyContext server ++ u8 0 ++ transcriptHashValue

end Tls.Spec
