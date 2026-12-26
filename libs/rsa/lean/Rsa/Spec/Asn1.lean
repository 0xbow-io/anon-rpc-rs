import Rsa.Spec.Key

/-!
# ASN.1 structures (RFC 8017 appendices A.1.1, A.2.1, A.2.3 and A.2.4; RFC 4055 sections 2 and 3)

Data definitions only: the TLS lane's DER specification decodes certificates into these types,
and `Rsa.Spec.X509` states the constraints on them. An optional field of a `SEQUENCE` with a
`DEFAULT` is `none` when the encoding omits it, so the constraints can tell "absent" (the
default applies) from an explicit value.
-/

namespace Rsa.Spec.Asn1

/-- An `OBJECT IDENTIFIER`, as its arcs. -/
abbrev Oid := List Nat

/-- `pkcs-1 OBJECT IDENTIFIER ::= { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 1 }`
(appendix C). -/
def pkcs1 : Oid := [1, 2, 840, 113549, 1, 1]

/-- `rsaEncryption ::= { pkcs-1 1 }` (appendix A.1). -/
def rsaEncryption : Oid := pkcs1 ++ [1]

/-- `id-mgf1 ::= { pkcs-1 8 }` (appendix B.2.1; RFC 4055 section 2.2). -/
def idMgf1 : Oid := pkcs1 ++ [8]

/-- `id-RSASSA-PSS ::= { pkcs-1 10 }` (appendix A.2.3; RFC 4055 section 3). -/
def idRsassaPss : Oid := pkcs1 ++ [10]

/-- `sha1WithRSAEncryption ::= { pkcs-1 5 }` (appendix A.2.4). -/
def sha1WithRSAEncryption : Oid := pkcs1 ++ [5]

/-- `sha224WithRSAEncryption ::= { pkcs-1 14 }` (appendix A.2.4; RFC 4055 section 5). -/
def sha224WithRSAEncryption : Oid := pkcs1 ++ [14]

/-- `sha256WithRSAEncryption ::= { pkcs-1 11 }` (appendix A.2.4; RFC 4055 section 5). -/
def sha256WithRSAEncryption : Oid := pkcs1 ++ [11]

/-- `sha384WithRSAEncryption ::= { pkcs-1 12 }` (appendix A.2.4; RFC 4055 section 5). -/
def sha384WithRSAEncryption : Oid := pkcs1 ++ [12]

/-- `sha512WithRSAEncryption ::= { pkcs-1 13 }` (appendix A.2.4; RFC 4055 section 5). -/
def sha512WithRSAEncryption : Oid := pkcs1 ++ [13]

/-- `sha512-224WithRSAEncryption ::= { pkcs-1 15 }` (appendix A.2.4). -/
def sha512_224WithRSAEncryption : Oid := pkcs1 ++ [15]

/-- `sha512-256WithRSAEncryption ::= { pkcs-1 16 }` (appendix A.2.4). -/
def sha512_256WithRSAEncryption : Oid := pkcs1 ++ [16]

/-- `id-sha1 ::= { iso(1) identified-organization(3) oiw(14) secsig(3) algorithms(2) 26 }`
(appendix B.1; RFC 4055 section 2.1). -/
def idSha1 : Oid := [1, 3, 14, 3, 2, 26]

/-- `hashAlgs ::= { joint-iso-itu-t(2) country(16) us(840) organization(1) gov(101) csor(3)
nistalgorithm(4) hashalgs(2) }`, the arc under which the SHA-2 identifiers sit (appendix B.1). -/
def hashAlgs : Oid := [2, 16, 840, 1, 101, 3, 4, 2]

/-- `id-sha256 ::= { hashAlgs 1 }` (appendix B.1). -/
def idSha256 : Oid := hashAlgs ++ [1]

/-- `id-sha384 ::= { hashAlgs 2 }` (appendix B.1). -/
def idSha384 : Oid := hashAlgs ++ [2]

/-- `id-sha512 ::= { hashAlgs 3 }` (appendix B.1). -/
def idSha512 : Oid := hashAlgs ++ [3]

/-- `id-sha224 ::= { hashAlgs 4 }` (appendix B.1). -/
def idSha224 : Oid := hashAlgs ++ [4]

/-- `id-sha512-224 ::= { hashAlgs 5 }` (appendix B.1). -/
def idSha512_224 : Oid := hashAlgs ++ [5]

/-- `id-sha512-256 ::= { hashAlgs 6 }` (appendix B.1). -/
def idSha512_256 : Oid := hashAlgs ++ [6]

/-- The `parameters` of an `AlgorithmIdentifier` whose type is `NULL` or that carries nothing
this package reads: omitted, the `NULL` value, or any other value (its DER encoding). -/
inductive SimpleParameters where
  | absent
  | null
  | other (der : ByteArray)

/-- `HashAlgorithm ::= AlgorithmIdentifier { {OAEP-PSSDigestAlgorithms} }` (appendix A.2.1): a
hash identifier and its parameters, which appendix B.1 and RFC 4055 section 2.1 allow to be
absent or `NULL`. -/
structure HashAlgorithm where
  algorithm : Oid
  parameters : SimpleParameters

/-- The parameters of a `MaskGenAlgorithm`. For `id-mgf1` they are a `HashAlgorithm`
(appendix A.2.1, `PKCS1MGFAlgorithms`; RFC 4055 section 2.2); anything else is `other`. -/
inductive MaskGenParameters where
  | absent
  | hashAlgorithm (h : HashAlgorithm)
  | other (der : ByteArray)

/-- `MaskGenAlgorithm ::= AlgorithmIdentifier { {PKCS1MGFAlgorithms} }` (appendix A.2.1). -/
structure MaskGenAlgorithm where
  algorithm : Oid
  parameters : MaskGenParameters

/-- `RSASSA-PSS-params` (appendix A.2.3; RFC 4055 section 3.1):
```
RSASSA-PSS-params ::= SEQUENCE {
    hashAlgorithm      [0] HashAlgorithm      DEFAULT sha1,
    maskGenAlgorithm   [1] MaskGenAlgorithm   DEFAULT mgf1SHA1,
    saltLength         [2] INTEGER            DEFAULT 20,
    trailerField       [3] TrailerField       DEFAULT trailerFieldBC
}
```
Each field is `none` when the encoding omits it. `TrailerField ::= INTEGER { trailerFieldBC(1) }`.
-/
structure RsassaPssParams where
  hashAlgorithm : Option HashAlgorithm
  maskGenAlgorithm : Option MaskGenAlgorithm
  saltLength : Option Int
  trailerField : Option Int

/-- `sha1 HashAlgorithm ::= { algorithm id-sha1, parameters SHA1Parameters : NULL }`
(appendix A.2.1), the default `hashAlgorithm`. -/
def sha1 : HashAlgorithm := ⟨idSha1, .null⟩

/-- `mgf1SHA1 MaskGenAlgorithm ::= { algorithm id-mgf1, parameters HashAlgorithm : sha1 }`
(appendix A.2.1), the default `maskGenAlgorithm`. -/
def mgf1SHA1 : MaskGenAlgorithm := ⟨idMgf1, .hashAlgorithm sha1⟩

/-- The default `saltLength` (appendix A.2.3). -/
def defaultSaltLength : Int := 20

/-- `trailerFieldBC`, the default and only `trailerField` value: appendix A.2.3 and RFC 4055
section 3.1 require 1, the trailer field with hexadecimal value `0xbc`. -/
def trailerFieldBC : Int := 1

/-- The `parameters` of an RSA `AlgorithmIdentifier`: omitted, `NULL`, `RSASSA-PSS-params`, or
any other value (its DER encoding). -/
inductive AlgorithmParameters where
  | absent
  | null
  | rsassaPss (p : RsassaPssParams)
  | other (der : ByteArray)

/-- `AlgorithmIdentifier ::= SEQUENCE { algorithm OBJECT IDENTIFIER, parameters ANY DEFINED BY
algorithm OPTIONAL }` as `subjectPublicKeyInfo.algorithm` or a certificate's
`signatureAlgorithm` uses it for RSA (RFC 4055 sections 1.2 and 3). -/
structure AlgorithmIdentifier where
  algorithm : Oid
  parameters : AlgorithmParameters

/-- `RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }` (appendix A.1.1):
`modulus` is the RSA modulus `n` and `publicExponent` the RSA public exponent `e`. An
`INTEGER` may be negative, so the fields are `Int`. -/
structure RSAPublicKey where
  modulus : Int
  publicExponent : Int

/-- The public key `(n, e)` of an `RSAPublicKey`; `none` when either integer is negative, since
section 3.1's `n` and `e` are positive. -/
def RSAPublicKey.toPublicKey (k : RSAPublicKey) : Option PublicKey :=
  if k.modulus < 0 ∨ k.publicExponent < 0 then none
  else some ⟨k.modulus.toNat, k.publicExponent.toNat⟩

end Rsa.Spec.Asn1
