import X509.Spec.Der
import Rsa.Spec.X509

/-!
# Refusals

One type for every refusal of the certificate layer: a DER refusal, a certificate that breaks
RFC 5280's syntax, a key or signature the client doesn't accept, a path that fails RFC 5280 §6.1
or the TLS profile, and a Merkle Tree Certificate that fails draft-ietf-plants-merkle-tree-certs-09
§7.2. Each constructor names the rule it applies.
-/

namespace X509.Spec

/-- Why a certificate, a chain or a Merkle Tree Certificate is refused. -/
inductive Error where
  /-- Not DER (X.690). -/
  | der (e : Der.Error)
  /-- A `version` other than v1, v2 or v3, or a field the version doesn't allow: unique
  identifiers need v2 or v3 (RFC 5280 §4.1.2.8) and extensions need v3 (§4.1.2.9). -/
  | version
  /-- `signatureAlgorithm` differs from `tbsCertificate.signature` (RFC 5280 §4.1.1.2). -/
  | signatureAlgorithmMismatch
  /-- An empty `RelativeDistinguishedName` (`SET SIZE (1..MAX)`, RFC 5280 §4.1.2.4). -/
  | emptyRdn
  /-- An empty list where the syntax says `SIZE (1..MAX)`: `Extensions`, `extKeyUsage`,
  `GeneralNames`, `GeneralSubtrees` (RFC 5280 §4.1, §4.2.1.6, §4.2.1.10, §4.2.1.12). -/
  | emptyList
  /-- The same extension twice (RFC 5280 §4.2: "MUST NOT include more than one instance"). -/
  | duplicateExtension
  /-- A negative `pathLenConstraint` (RFC 5280 §4.2.1.9: `INTEGER (0..MAX)`). -/
  | pathLenNegative
  /-- `keyUsage` with no bit set (RFC 5280 §4.2.1.3: "at least one of the bits MUST be set"). -/
  | keyUsageEmpty
  /-- An `iPAddress` that isn't 4 or 16 octets in a name, or 8 or 32 in a constraint, or a
  constraint mask that isn't a prefix of one bits (RFC 5280 §4.2.1.6, §4.2.1.10). -/
  | ipAddressLength
  /-- A name constraint mask whose one bits aren't contiguous from the top (RFC 4632 §3.1
  prefixes, as RFC 5280 §4.2.1.10 writes them). -/
  | ipMask
  /-- `nameConstraints` with neither subtree list (RFC 5280 §4.2.1.10: "MUST NOT issue ...
  where name constraints is an empty sequence"). -/
  | nameConstraintsEmpty
  /-- A `GeneralSubtree` with `minimum` other than 0 or with `maximum` (RFC 5280 §4.2.1.10:
  "the minimum MUST be zero, and maximum MUST be absent"). -/
  | nameConstraintsMinMax
  /-- A `dNSName` constraint that isn't a DNS name, a leading-dot name or empty. -/
  | dnsConstraintMalformed
  /-- An IA5String that isn't. -/
  | ia5String
  /-- An algorithm identifier this profile doesn't accept: an unknown object identifier, or a
  hash or parameter set outside the profile. -/
  | unsupportedAlgorithm
  /-- Algorithm parameters of the wrong form: present where RFC 5758 §3.2, RFC 8410 §3 or
  RFC 9881 §2 say absent, or not a named P-256 or P-384 curve (RFC 5480 §2.1.1). -/
  | algorithmParameters
  /-- A signature algorithm for a different key type or parameter set than the key. -/
  | algorithmMismatch
  /-- A public key whose encoding the key type doesn't allow. -/
  | publicKeyEncoding
  /-- An RSA key outside the profile: modulus below 2048 or above 8192 bits, or public
  exponent above 2^33 - 1. -/
  | rsaKeyPolicy
  /-- An RSA algorithm identifier that RFC 4055 refuses. -/
  | rsaAlgorithm (e : Rsa.Spec.X509.AlgorithmError)
  /-- An RSA signature algorithm the key's restriction refuses (RFC 4055 §3.3). -/
  | rsaUse (e : Rsa.Spec.X509.UseError)
  /-- A signature that doesn't verify, or isn't the encoding its algorithm specifies. -/
  | badSignature
  /-- A certificate in the path that isn't version 3. -/
  | versionNotV3
  /-- The current time is before `notBefore` (RFC 5280 §6.1.3 a 2). -/
  | notYetValid
  /-- The current time is after `notAfter` (RFC 5280 §6.1.3 a 2). -/
  | expired
  /-- `issuer` doesn't match the previous certificate's subject (RFC 5280 §6.1.3 a 4). -/
  | issuerMismatch
  /-- A name outside the permitted subtrees (RFC 5280 §6.1.3 b). -/
  | nameNotPermitted
  /-- A name inside an excluded subtree (RFC 5280 §6.1.3 c). -/
  | nameExcluded
  /-- A name of a form whose constraint this profile can't process (RFC 5280 §4.2.1.10:
  "MUST either process the constraint or reject the certificate"). -/
  | unsupportedNameConstraint
  /-- An issuing certificate without `basicConstraints` `cA` TRUE (RFC 5280 §6.1.4 k). -/
  | notCa
  /-- A path longer than an issuer's `pathLenConstraint` allows (RFC 5280 §6.1.4 l). -/
  | pathLenExceeded
  /-- An issuing certificate whose `keyUsage` lacks `keyCertSign` (RFC 5280 §6.1.4 n). -/
  | keyCertSignMissing
  /-- A critical extension this profile doesn't process (RFC 5280 §6.1.4 o, §6.1.5 f). -/
  | unknownCriticalExtension
  /-- An end-entity certificate with `cA` TRUE. -/
  | caUsedAsEndEntity
  /-- An end-entity `keyUsage` without `digitalSignature`, which TLS 1.3's CertificateVerify
  needs (RFC 8446 §4.4.2.2, RFC 5280 §4.2.1.3). -/
  | digitalSignatureMissing
  /-- An `extKeyUsage` without `id-kp-serverAuth` (RFC 5280 §4.2.1.12). -/
  | serverAuthMissing
  /-- No presented identifier matches the reference identifier (RFC 9525 §6). -/
  | hostnameMismatch
  /-- A reference identifier that isn't a DNS name or an IPv4 or IPv6 address. -/
  | referenceIdentifier
  /-- No trust anchor or intermediate issues the certificate. -/
  | unknownIssuer
  /-- More than `maxCandidatePaths` paths tried, or more than `Bounds.presentedIntermediates`
  decodable intermediates presented or `Bounds.searchNodes` partial chains visited. -/
  | pathBudget
  /-- More than `Bounds.nameConstraintChecks` comparisons of a name with a subtree in one
  verification. -/
  | nameConstraintBudget
  /-- A Merkle Tree Certificate whose `signature` or `signatureAlgorithm` isn't
  `id-alg-mtcProof` with parameters omitted (draft-ietf-plants-merkle-tree-certs-09 §7.2 step 1,
  §6.2). -/
  | mtcAlgorithm
  /-- A `signatureValue` that isn't one `MTCProof` (§7.2 step 2, §6.2): a partial octet, a
  length past the input, data after it, or cosigner IDs out of order or repeated. -/
  | mtcProofEncoding
  /-- A serial number that is negative, above 2^64 - 1, or in log number 0 (§7.2 steps 3 and
  5). -/
  | mtcSerial
  /-- A serial number in a revoked range (§7.2 step 4, §7.5). -/
  | mtcRevoked
  /-- An issuer that isn't the configured CA's ID as a distinguished name (§6.2, §7.2 step 6;
  draft-ietf-tls-trust-anchor-ids-08 §4.1), or a trust anchor ID over 32 octets or with an OID
  component beyond `Der.maxArcBits` bits (§5.3.1). -/
  | mtcIssuer
  /-- An `MTCLogEntry` over 65535 octets (§5.2.1). -/
  | mtcEntryTooLarge
  /-- A subtree inclusion proof that fails evaluation (§7.2 step 10, §4.3.2). -/
  | mtcInclusionProof
  /-- A trusted subtree whose hash differs from the proof's (§7.2 step 11). -/
  | mtcSubtreeHash
  /-- Cosignatures that don't satisfy the relying party's cosigner requirements (§7.2 step 12,
  §7.3). -/
  | mtcCosigners
  deriving Repr, Inhabited

/-- A DER result in the certificate layer. -/
def liftDer {α : Type} (r : Except Der.Error α) : Except Error α := r.mapError .der

end X509.Spec
