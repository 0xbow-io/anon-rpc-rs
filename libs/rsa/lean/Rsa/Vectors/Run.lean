import Rsa
import Rsa.Vectors.Sha1

/-!
# Evaluating one vector line

A line is a kind followed by `key=value` fields; `#` starts a comment line. Bytes are hex, `-`
for the empty string. A `result` is `valid`, `reject` (any refusal, when the source states only
that verification fails) or the name of the one refusal expected (`refusalName`).

* `sha1 msg md`: the runner's SHA-1.
* `key n e result`: section 3.1's checks, `result` `ok` or a `keyErrorName`.
* `pss hash mgf slen n e msg sig result`: RSASSA-PSS-VERIFY.
* `pkcs1 hash n e msg sig result`: RSASSA-PKCS1-V1_5-VERIFY.
* `tls scheme n e msg sig result`: a named RFC 8446 scheme's verification.
* `prefix hash der`: a DigestInfo prefix of RFC 8017 section 9.2 note 1, against the DER the
  generator wrote for the hash's `DigestInfo` with an empty digest.
* `tlskey scheme key allowed`: `Tls.PssScheme.keyAllowed` on a subject public key's algorithm.
* `x509 key sig key-result sig-result use [n e msg sig result]`: `X509.keyAlgorithm`,
  `X509.signatureAlgorithm` and `X509.signatureAllowed` on the algorithm identifiers (syntax at
  `parseAid`), and when the line carries a signature, its verification under the resolved
  signature algorithm.
-/

namespace Rsa.Vectors

open Rsa.Spec Rsa.Spec.Asn1 Rsa.Spec.X509

abbrev Fields := List (String × String)

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parsePlainHex (s : String) : Except String ByteArray := do
  if s == "-" then return ByteArray.empty
  let cs := s.toList.toArray
  if cs.size % 2 ≠ 0 then throw s!"odd-length hex '{s}'"
  let mut out := ByteArray.emptyWithCapacity (cs.size / 2)
  for i in [0:cs.size / 2] do
    match hexDigit? cs[2 * i]!, hexDigit? cs[2 * i + 1]! with
    | some hi, some lo => out := out.push (UInt8.ofNat (16 * hi + lo))
    | _, _ => throw s!"bad hex digit in '{s}'"
  return out

/-- Hex bytes, `-` for the empty string, or `rep:<count>:<hex>` for `<hex>` repeated `<count>`
times. -/
def parseHex (s : String) : Except String ByteArray := do
  match s.splitOn ":" with
  | ["rep", count, hex] =>
    let some n := count.toNat? | throw s!"bad repeat count in '{s}'"
    let unit ← parsePlainHex hex
    let mut out := ByteArray.emptyWithCapacity (n * unit.size)
    for _ in [0:n] do
      out := out ++ unit
    return out
  | _ => parsePlainHex s

def toHex (b : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  b.foldl (fun acc x => acc.push digits[x.toNat / 16]! |>.push digits[x.toNat % 16]!) ""

def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w}'"

def Fields.str (fs : Fields) (k : String) : Except String String :=
  match fs.lookup k with
  | some v => pure v
  | none => throw s!"missing field '{k}'"

def Fields.hex (fs : Fields) (k : String) : Except String ByteArray := do
  parseHex (← fs.str k)

def Fields.nat (fs : Fields) (k : String) : Except String Nat := do
  let v ← fs.str k
  let some n := v.toNat? | throw s!"field '{k}' is not a number: '{v}'"
  pure n

def Fields.key (fs : Fields) : Except String PublicKey := do
  pure ⟨os2ip (← fs.hex "n"), os2ip (← fs.hex "e")⟩

/-- The hashes the runner provides: the spec's SHA-2 hashes and the runner's SHA-1. -/
def hashOf (h : HashId) : Option Hash :=
  match h with
  | .sha1 => some Sha1.hash
  | h => h.hash?

def hashNames : List (String × HashId) :=
  [("sha1", .sha1), ("sha224", .sha224), ("sha256", .sha256), ("sha384", .sha384),
    ("sha512", .sha512), ("sha512-224", .sha512_224), ("sha512-256", .sha512_256)]

def hashName (h : HashId) : String :=
  match hashNames.find? (·.2 == h) with
  | some (n, _) => n
  | none => "?"

def Fields.hash (fs : Fields) (k : String) : Except String Hash := do
  let n ← fs.str k
  let some id := hashNames.lookup n | throw s!"unknown hash '{n}'"
  let some H := hashOf id | throw s!"no hash '{n}'"
  pure H

def keyErrorName : KeyError → String
  | .modulusEven => "modulus-even"
  | .exponentTooSmall => "exponent-too-small"
  | .exponentTooLarge => "exponent-too-large"
  | .exponentEven => "exponent-even"

def inconsistentName : Inconsistent → String
  | .messageTooLong => "pss:message-too-long"
  | .emLenTooShort => "pss:em-len"
  | .trailer => "pss:trailer"
  | .maskedDbTopBits => "pss:top-bits"
  | .maskTooLong => "pss:mask-too-long"
  | .paddingNonzero => "pss:padding"
  | .separator => "pss:separator"
  | .hashMismatch => "pss:hash"

def refusalName : Refusal → String
  | .invalidKey e => s!"invalid-key:{keyErrorName e}"
  | .signatureLength => "signature-length"
  | .representativeOutOfRange => "out-of-range"
  | .integerTooLarge => "integer-too-large"
  | .inconsistent r => inconsistentName r
  | .messageTooLong => "message-too-long"
  | .modulusTooShort => "modulus-too-short"
  | .encodingMismatch => "mismatch"

/-- The result as a vector names it. -/
def resultName : Except Refusal Unit → String
  | .ok () => "valid"
  | .error r => refusalName r

/-- Whether a verification result is the expected one. -/
def resultMatches (expected : String) (got : Except Refusal Unit) : Bool :=
  match got with
  | .ok () => expected == "valid"
  | .error r => expected == "reject" || expected == refusalName r

/-- The outcome of one line: its kind for the tally, the result's name (`valid` and a refusal's
name are tallied apart), and a mismatch message, if any. -/
structure Outcome where
  kind : String
  got : String
  failure : Option String

def check (kind expected got : String) : Outcome :=
  if expected == got then { kind, got := "match", failure := none }
  else { kind, got := "mismatch", failure := some s!"expected {expected}, got {got}" }

def checkVerify (kind expected : String) (got : Except Refusal Unit) : Outcome :=
  { kind, got := resultName got,
    failure := if resultMatches expected got then none
      else some s!"expected {expected}, got {resultName got}" }

/-- The scheme a `tls` line names. -/
def schemeOf (name : String) :
    Option (Sum Tls.PssScheme Tls.Pkcs1Scheme) :=
  match Tls.pssSchemes.find? (·.name == name) with
  | some s => some (.inl s)
  | none => (Tls.pkcs1Schemes.find? (·.name == name)).map .inr

/-- An object identifier in dotted form. -/
def parseOid (s : String) : Except String Oid :=
  (s.splitOn ".").mapM fun a =>
    match a.toNat? with
    | some n => pure n
    | none => throw s!"bad OID '{s}'"

def oidString (o : Oid) : String := ".".intercalate (o.map toString)

/-- `<oid>` (parameters absent), `<oid>:null` or `<oid>:other`. -/
def parseHashAlg (s : String) : Except String HashAlgorithm := do
  match s.splitOn ":" with
  | [o] => pure ⟨← parseOid o, .absent⟩
  | [o, "null"] => pure ⟨← parseOid o, .null⟩
  | [o, "other"] => pure ⟨← parseOid o, .other ⟨#[0x05, 0x01, 0x00]⟩⟩
  | _ => throw s!"bad hash algorithm '{s}'"

/-- `<oid>/<hash algorithm>`, `<oid>/` followed by `-` (parameters absent) or `<oid>/other`. -/
def parseMaskGen (s : String) : Except String MaskGenAlgorithm := do
  match s.splitOn "/" with
  | [o, "-"] => pure ⟨← parseOid o, .absent⟩
  | [o, "other"] => pure ⟨← parseOid o, .other ⟨#[0x05, 0x00]⟩⟩
  | [o, h] => pure ⟨← parseOid o, .hashAlgorithm (← parseHashAlg h)⟩
  | _ => throw s!"bad mask generation algorithm '{s}'"

def parseOpt {α : Type} (s : String) (f : String → Except String α) : Except String (Option α) :=
  if s == "-" then pure none else some <$> f s

def parseInt (s : String) : Except String Int :=
  match s.toInt? with
  | some i => pure i
  | none => throw s!"bad integer '{s}'"

/-- An algorithm identifier: `<oid>` (parameters absent), `<oid>:null`, `<oid>:other`, or
`<oid>:pss{H;M;S;T}` for `RSASSA-PSS-params`, each of `H` (`parseHashAlg`), `M`
(`parseMaskGen`), `S` (`saltLength`) and `T` (`trailerField`) `-` when the field is omitted. -/
def parseAid (s : String) : Except String AlgorithmIdentifier := do
  match s.splitOn ":" with
  | [] => throw "empty algorithm identifier"
  | o :: rest =>
    let oid ← parseOid o
    let params := ":".intercalate rest
    if rest.isEmpty then return ⟨oid, .absent⟩
    if params == "null" then return ⟨oid, .null⟩
    if params == "other" then return ⟨oid, .other ⟨#[0x04, 0x00]⟩⟩
    unless params.startsWith "pss{" && params.endsWith "}" do
      throw s!"bad parameters '{params}'"
    match (((params.drop 4).dropEnd 1).toString).splitOn ";" with
    | [h, m, sl, t] =>
      return ⟨oid, .rsassaPss ⟨← parseOpt h parseHashAlg, ← parseOpt m parseMaskGen,
        ← parseOpt sl parseInt, ← parseOpt t parseInt⟩⟩
    | _ => throw s!"bad RSASSA-PSS-params '{params}'"

def paramsErrorName : ParamsError → String
  | .hashUnknown => "hash-unknown"
  | .hashParameters => "hash-parameters"
  | .maskGenUnknown => "mgf-unknown"
  | .maskGenParameters => "mgf-parameters"
  | .saltLengthNegative => "salt-negative"
  | .trailerField => "trailer-field"

def algorithmErrorName : AlgorithmError → String
  | .unknownAlgorithm => "error:unknown-algorithm"
  | .parameters => "error:parameters"
  | .pss e => s!"error:{paramsErrorName e}"

def pssIdName (p : PssParamsId) : String :=
  s!"pss:{hashName p.hash},{hashName p.mgfHash},{p.sLen}"

def keyAlgorithmName : Except AlgorithmError KeyAlgorithm → String
  | .ok .rsaEncryption => "rsaEncryption"
  | .ok (.rsassaPss none) => "pss"
  | .ok (.rsassaPss (some p)) => pssIdName p
  | .error e => algorithmErrorName e

def signatureAlgorithmName : Except AlgorithmError SignatureAlgorithm → String
  | .ok (.pss p) => pssIdName p
  | .ok (.pkcs1v15 h) => s!"pkcs1:{hashName h}"
  | .error e => algorithmErrorName e

def useErrorName : UseError → String
  | .pssKeyOnly => "pss-key-only"
  | .hashDiffers => "hash-differs"
  | .mgfHashDiffers => "mgf-hash-differs"
  | .saltLengthShorter => "salt-shorter"

/-- An `x509` line: the three constraint results joined, and the signature's verification when
the line carries one and the constraints allow it. -/
def x509Line (fs : Fields) : Except String Outcome := do
  let keyAid ← parseAid (← fs.str "key")
  let sigAid ← parseAid (← fs.str "sig-alg")
  let ka := keyAlgorithm keyAid
  let sa := signatureAlgorithm sigAid
  let use := match ka, sa with
    | .ok k, .ok s => match signatureAllowed k s with
      | .ok () => "ok"
      | .error e => useErrorName e
    | _, _ => "-"
  let got := s!"{keyAlgorithmName ka} {signatureAlgorithmName sa} {use}"
  let expected := s!"{← fs.str "key-result"} {← fs.str "sig-result"} {← fs.str "use"}"
  if expected != got then
    return { kind := "x509", got := "constraints",
             failure := some s!"constraints: expected {expected}, got {got}" }
  match fs.lookup "result" with
  | none => return { kind := "x509", got := "constraints", failure := none }
  | some expectedResult =>
    let K ← fs.key
    let M ← fs.hex "msg"
    let S ← fs.hex "sig"
    let got ← match sa with
      | .ok (.pss p) =>
        let some P := p.toParams hashOf | throw "unresolved hash"
        pure (rsassaPssVerify P K M S)
      | .ok (.pkcs1v15 h) =>
        let some H := hashOf h | throw "unresolved hash"
        pure (rsassaPkcs1v15Verify H K M S)
      | .error _ => throw "a signature line needs a usable signature algorithm"
    return checkVerify "x509-verify" expectedResult got

/-- Evaluates one line; `none` for a blank or comment line. -/
def evalLine (line : String) : Except String (Option Outcome) := do
  let line := line.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then return none
  match line.splitOn " " with
  | [] => return none
  | kind :: rest =>
    let fs ← parseFields rest
    match kind with
    | "sha1" =>
      let got := Sha1.sha1 (← fs.hex "msg")
      return some (check kind (← fs.str "md") (toHex got))
    | "key" =>
      let got := match (← fs.key).check with
        | .ok () => "ok"
        | .error e => keyErrorName e
      return some (check kind (← fs.str "result") got)
    | "prefix" =>
      let some id := hashNames.lookup (← fs.str "hash") | throw "unknown hash"
      return some (check kind (← fs.str "der") (toHex id.digestInfoPrefix))
    | "pss" =>
      let P : PssParams := ⟨← fs.hash "hash", ← fs.hash "mgf", ← fs.nat "slen"⟩
      let got := rsassaPssVerify P (← fs.key) (← fs.hex "msg") (← fs.hex "sig")
      return some (checkVerify kind (← fs.str "result") got)
    | "pkcs1" =>
      let got := rsassaPkcs1v15Verify (← fs.hash "hash") (← fs.key) (← fs.hex "msg")
        (← fs.hex "sig")
      return some (checkVerify kind (← fs.str "result") got)
    | "unprefixed" =>
      let got := rsassaPkcs1v15VerifyUnprefixed (← fs.key) (← fs.hex "msg") (← fs.hex "sig")
      return some (checkVerify kind (← fs.str "result") got)
    | "tls" =>
      let name ← fs.str "scheme"
      let some s := schemeOf name | throw s!"unknown scheme '{name}'"
      let (K, M, S) := (← fs.key, ← fs.hex "msg", ← fs.hex "sig")
      let got := match s with
        | .inl s => s.verify K M S
        | .inr s => s.verify K M S
      return some (checkVerify kind (← fs.str "result") got)
    | "x509" => return some (← x509Line fs)
    | "tlskey" =>
      let name ← fs.str "scheme"
      let some s := Tls.pssSchemes.find? (·.name == name) | throw s!"unknown scheme '{name}'"
      let got := match keyAlgorithm (← parseAid (← fs.str "key")) with
        | .ok k => if s.keyAllowed k then "1" else "0"
        | .error _ => "key-error"
      return some (check kind (← fs.str "allowed") got)
    | _ => throw s!"unknown kind '{kind}'"

end Rsa.Vectors
