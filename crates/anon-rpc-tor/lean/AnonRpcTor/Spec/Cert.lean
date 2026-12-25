/-
Tor's Ed25519 certificates and the RSA→Ed25519 cross-certificate, written from cert-spec
"Certificate format" (`cert-spec.md#ed-certs`, section 2.1), "Extensions" (section 2.2) and
"Cross-certifying an Ed25519 key with an RSA key" (`cert-spec.md#rsa-cross-cert`, section 2.3).

- An Ed25519 certificate is `VERSION` (one octet, 1), `CERT_TYPE` (one), `EXPIRATION_DATE`
  (four, hours since the epoch), `CERT_KEY_TYPE` (one), `CERTIFIED_KEY` (32), `N_EXTENSIONS`
  (one), the extensions and `SIGNATURE` (64), an Ed25519 signature of every octet before it.
  "A certificate is invalid if its VERSION is not 1."
- An extension is `ExtLength` (two), `ExtType` (one), `ExtFlags` (one) and `ExtLength` octets of
  `ExtData`. Type 4, signed-with-ed25519-key, carries the 32-octet key that signed the
  certificate. "If an extension is not recognized, and the AFFECTS_VALIDATION flag (1) is set, the
  certificate is not valid."
- A certificate whose time is past `EXPIRATION_DATE` hours is expired.
- The cross-certificate is `ED25519_KEY` (32), `EXPIRATION_DATE` (four, hours), `SIGLEN` (one)
  and `SIGLEN` octets of `SIGNATURE`, an RSA signature of
  `SHA256("Tor TLS RSA/Ed25519 cross-certificate" | ED25519_KEY | EXPIRATION_DATE)`.

`cert.rs` makes three choices tor-spec leaves open: a signed-with extension of a length other
than 32 is malformed, the first of several signed-with extensions names the signer, and octets
after a cross-certificate's signature are ignored. Everything here reads octets as naturals, as
`Spec.Link` does.
-/
import AnonRpcTor.Spec.Octets
import AnonRpcTor.Spec.Hex

namespace AnonRpcTor.Spec.Cert

open AnonRpcTor.Spec

/-- How a certificate fails to parse. -/
inductive Err where
  | malformed
  | wrongVersion
  | unknownCritical
  deriving DecidableEq, Repr

/-- One extension: its signed-with key, if it is one, and the octets after it. -/
def readExt (b : List Nat) : Except Err (Option (List Nat) × List Nat) :=
  if b.length < 4 then .error .malformed
  else
    let len := be (b.take 2)
    let kind := b.getD 2 0
    let flags := b.getD 3 0
    let rest := b.drop 4
    if rest.length < len then .error .malformed
    else if kind = 4 then
      if len = 32 then .ok (some (rest.take len), rest.drop len) else .error .malformed
    else if flags % 2 = 1 then .error .unknownCritical
    else .ok (none, rest.drop len)

/-- `n` extensions; the first signed-with key is kept. -/
def readExts : Nat → List Nat → Option (List Nat) → Except Err (Option (List Nat) × List Nat)
  | 0, b, sw => .ok (sw, b)
  | n + 1, b, sw =>
    match readExt b with
    | .error e => .error e
    | .ok (k, rest) => readExts n rest (sw.or k)

/-- A parsed Ed25519 certificate. -/
structure EdCert where
  certType : Nat
  expirationHours : Nat
  keyType : Nat
  certified : List Nat
  signedWith : Option (List Nat)
  signed : List Nat
  signature : List Nat
  deriving DecidableEq, Repr

/-- Section 2.1's format: the version first, then the fixed fields, the extensions and exactly
64 octets of signature. -/
def parseEd (b : List Nat) : Except Err EdCert :=
  match b with
  | [] => .error .malformed
  | v :: r =>
    if v ≠ 1 then .error .wrongVersion
    else if r.length < 39 then .error .malformed
    else
      match readExts (r.getD 38 0) (r.drop 39) none with
      | .error e => .error e
      | .ok (sw, tail) =>
        if tail.length ≠ 64 then .error .malformed
        else .ok {
          certType := r.getD 0 0
          expirationHours := be ((r.drop 1).take 4)
          keyType := r.getD 5 0
          certified := (r.drop 6).take 32
          signedWith := sw
          signed := b.take (b.length - 64)
          signature := tail }

/-- The key a certificate must be checked against: a known signer must agree with an included
one, and one of the two must be there. -/
inductive SignerErr where
  | mismatch
  | missing
  deriving DecidableEq, Repr

def signer (known included : Option (List Nat)) : Except SignerErr (List Nat) :=
  match known, included with
  | some k, some i => if k = i then .ok k else .error .mismatch
  | some k, none => .ok k
  | none, some i => .ok i
  | none, none => .error .missing

/-- The certificate's expiry in seconds since the epoch. -/
def expiresS (c : EdCert) : Nat := c.expirationHours * 3600

/-- A parsed cross-certificate. -/
structure CrossCert where
  ed25519Key : List Nat
  expirationHours : Nat
  signed : List Nat
  signature : List Nat
  deriving DecidableEq, Repr

/-- Section 2.3's format; octets after the signature are left alone. -/
def parseCross (b : List Nat) : Option CrossCert :=
  if b.length < 37 then none
  else
    let len := b.getD 36 0
    if (b.drop 37).length < len then none
    else some {
      ed25519Key := b.take 32
      expirationHours := be ((b.drop 32).take 4)
      signed := b.take 36
      signature := (b.drop 37).take len }

/-- `"Tor TLS RSA/Ed25519 cross-certificate"`. -/
def CROSS_PREFIX : List Nat :=
  [84, 111, 114, 32, 84, 76, 83, 32, 82, 83, 65, 47, 69, 100, 50, 53, 53, 49, 57, 32, 99, 114,
    111, 115, 115, 45, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101]

#guard CROSS_PREFIX == "Tor TLS RSA/Ed25519 cross-certificate".toList.map Char.toNat

/-- The link handshake certificates of `tests/vectors/channel.txt`, as natural octets. -/
def hexN (s : String) : List Nat := (ofHex s).map UInt8.toNat

def vIdSigning := hexN "01040006cc2a01f82294b866a31f01fc5d0da8572850a9b929545c3266558d7d2316e3b74172b00100200400dcb604db2034b00fd16986d4adb9d16b21cb4e4457a33dec0f538903683e96e9ff1a5203fa27f86ef7528d89a0845d2520166e340754ffea2aae0f612b7ce5da094a0236cdac45034b0b6842c18e7f6b51b93a3cf7e60663b8ad061c30a62602"
def vSigningTls := hexN "01050006c98a03b4fd606b64e4cbd466b8d76cb131069bae6f3aa1878857c9f624e31d77a799b8007173e5f8068431d0d3f5ee16b4c9ffd59df373e152a87281bae744aa5fcf72171bf4b27c4e8fc1c6a9fc5ca11058bc49647063d7903cfd9f512f89099b27bc0c"
def vCross := hexN "dcb604db2034b00fd16986d4adb9d16b21cb4e4457a33dec0f538903683e96e90006da3a805cf6006f9179066534de6b45ad47a5c469063ee462762723396dc9f25452a0a52da3f5087dd239f2a311f6b0d4dfeff4abd089dc3d0237a0abab19eb2045b91cdcaf04be0a72d548a27bf2e77bd876ecfe5e1be622350da6bf31f6e306ed896488dd5b39409b23fc3eb7b2c9f7328eb18da36d54d80575899ea6507ccbfcdf1f"
def vEdId := hexN "dcb604db2034b00fd16986d4adb9d16b21cb4e4457a33dec0f538903683e96e9"
def vTlsDigest := hexN "b4fd606b64e4cbd466b8d76cb131069bae6f3aa1878857c9f624e31d77a799b8"

#guard (match parseEd vIdSigning with
  | .ok c => c.certType == 4 && c.signedWith == some vEdId && c.signed.length + 64 == vIdSigning.length
  | .error _ => false)
#guard (match parseEd vSigningTls with
  | .ok c => c.certType == 5 && c.certified == vTlsDigest && c.signedWith == none
  | .error _ => false)
#guard (match parseCross vCross with
  | .some c => c.ed25519Key == vEdId && c.signed == vCross.take 36
  | .none => false)
#guard (match parseEd (2 :: vIdSigning.drop 1) with
  | .error .wrongVersion => true
  | _ => false)

/-- The vectors are accepted: the parsers' theorems are not vacuous. -/
theorem ed_vector_ok : (parseEd vIdSigning).toBool = true := by decide +kernel
theorem tls_vector_ok : (parseEd vSigningTls).toBool = true := by decide +kernel
theorem cross_vector_ok : (parseCross vCross).isSome = true := by decide +kernel

end AnonRpcTor.Spec.Cert
