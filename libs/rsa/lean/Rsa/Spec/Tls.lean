import Rsa.Spec.Signature
import Rsa.Spec.X509

/-!
# The RSA signature schemes of TLS 1.3 (RFC 8446 section 4.2.3)

RSASSA-PSS RSAE and PSS algorithms: "The length of the Salt MUST be equal to the length of the
output of the digest algorithm", and the digest used in the mask generation function is the
digest being signed. An RSAE scheme's key, carried in an X.509 certificate, "MUST use the
rsaEncryption OID"; a PSS scheme's "MUST use the RSASSA-PSS OID". RSASSA-PKCS1-v1_5 schemes
"refer solely to signatures which appear in certificates" and "are not defined for use in
signed TLS handshake messages", so CertificateVerify never uses them, but certificate chains
still carry them.
-/

namespace Rsa.Spec.Tls

open X509

/-- The public key OID a scheme requires in the certificate. -/
inductive KeyOid where
  | rsaEncryption
  | rsassaPss
  deriving Repr, BEq, DecidableEq

/-- An RSASSA-PSS `SignatureScheme` of RFC 8446 section 4.2.3. -/
structure PssScheme where
  name : String
  codePoint : UInt16
  hash : Hash
  keyOid : KeyOid

namespace PssScheme

/-- The EMSA-PSS options: the scheme's hash for the digest and for MGF1, and a salt as long as
the digest. -/
def params (s : PssScheme) : PssParams := ⟨s.hash, s.hash, s.hash.hLen⟩

/-- The options as `RSASSA-PSS-params` resolve them. -/
def paramsId (s : PssScheme) : PssParamsId := ⟨s.hash.id, s.hash.id, s.hash.hLen⟩

/-- RSASSA-PSS-VERIFY (RFC 8017 section 8.1.2) under the scheme's options. -/
def verify (s : PssScheme) (K : PublicKey) (M S : ByteArray) : Except Refusal Unit :=
  rsassaPssVerify s.params K M S

/-- Whether a certificate's key may verify the scheme: its OID is the one the scheme names, and
an `id-RSASSA-PSS` key's parameters allow the scheme's (RFC 4055 section 3.3). -/
def keyAllowed (s : PssScheme) (key : KeyAlgorithm) : Bool :=
  match s.keyOid, key with
  | .rsaEncryption, .rsaEncryption => true
  | .rsassaPss, .rsassaPss _ =>
    match signatureAllowed key (.pss s.paramsId) with
    | .ok () => true
    | .error _ => false
  | _, _ => false

end PssScheme

/-- `rsa_pss_rsae_sha256(0x0804)`. -/
def rsa_pss_rsae_sha256 : PssScheme := ⟨"rsa_pss_rsae_sha256", 0x0804, .sha256, .rsaEncryption⟩

/-- `rsa_pss_rsae_sha384(0x0805)`. -/
def rsa_pss_rsae_sha384 : PssScheme := ⟨"rsa_pss_rsae_sha384", 0x0805, .sha384, .rsaEncryption⟩

/-- `rsa_pss_rsae_sha512(0x0806)`. -/
def rsa_pss_rsae_sha512 : PssScheme := ⟨"rsa_pss_rsae_sha512", 0x0806, .sha512, .rsaEncryption⟩

/-- `rsa_pss_pss_sha256(0x0809)`. -/
def rsa_pss_pss_sha256 : PssScheme := ⟨"rsa_pss_pss_sha256", 0x0809, .sha256, .rsassaPss⟩

/-- `rsa_pss_pss_sha384(0x080a)`. -/
def rsa_pss_pss_sha384 : PssScheme := ⟨"rsa_pss_pss_sha384", 0x080a, .sha384, .rsassaPss⟩

/-- `rsa_pss_pss_sha512(0x080b)`. -/
def rsa_pss_pss_sha512 : PssScheme := ⟨"rsa_pss_pss_sha512", 0x080b, .sha512, .rsassaPss⟩

/-- The six RSASSA-PSS schemes. -/
def pssSchemes : List PssScheme :=
  [rsa_pss_rsae_sha256, rsa_pss_rsae_sha384, rsa_pss_rsae_sha512, rsa_pss_pss_sha256,
    rsa_pss_pss_sha384, rsa_pss_pss_sha512]

/-- An RSASSA-PKCS1-v1_5 `SignatureScheme` of RFC 8446 section 4.2.3, for certificates only. -/
structure Pkcs1Scheme where
  name : String
  codePoint : UInt16
  hash : Hash

/-- RSASSA-PKCS1-V1_5-VERIFY (RFC 8017 section 8.2.2) under the scheme's hash. -/
def Pkcs1Scheme.verify (s : Pkcs1Scheme) (K : PublicKey) (M S : ByteArray) :
    Except Refusal Unit :=
  rsassaPkcs1v15Verify s.hash K M S

/-- `rsa_pkcs1_sha256(0x0401)`. -/
def rsa_pkcs1_sha256 : Pkcs1Scheme := ⟨"rsa_pkcs1_sha256", 0x0401, .sha256⟩

/-- `rsa_pkcs1_sha384(0x0501)`. -/
def rsa_pkcs1_sha384 : Pkcs1Scheme := ⟨"rsa_pkcs1_sha384", 0x0501, .sha384⟩

/-- `rsa_pkcs1_sha512(0x0601)`. -/
def rsa_pkcs1_sha512 : Pkcs1Scheme := ⟨"rsa_pkcs1_sha512", 0x0601, .sha512⟩

/-- The three RSASSA-PKCS1-v1_5 schemes. -/
def pkcs1Schemes : List Pkcs1Scheme := [rsa_pkcs1_sha256, rsa_pkcs1_sha384, rsa_pkcs1_sha512]

end Rsa.Spec.Tls
