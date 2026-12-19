import Ecc.CurvesVectors.Harness
import Lean.Data.Json

/-!
# ECDSA vectors

Wycheproof (C2SP/wycheproof) on secp256k1 and P-256 with DER and IEEE P1363 signatures, and
the Bitcoin variant with the low-s rule; ring's DER and fixed-length cases; NIST CAVP's FIPS 186-4
signature generation and verification for P-256 and P-384; RFC 6979.
-/

namespace CurvesVectors

open Ecc.Spec

/-- A curve by the names the vector files use. -/
def curveByName? (name : String) : Option Curve :=
  match name with
  | "P-256" => some P256.curve
  | "P-384" => some P384.curve
  | "secp256k1" => some Secp256k1.curve
  | _ => none

/-- A public key from coordinates of any length (Wycheproof pads with a sign octet), as a
validated point: SP 800-56A §5.6.2.3.3 full validation. -/
def keyOf? (C : Curve) (x y : Nat) : Option (Point C.F) := C.fullPublicKeyValidation (.affine x y)

/-- RustCrypto's Wycheproof files (`wx, wy, msg, sig, pass` per record, blobby). `p1363` selects
the fixed-length signature form, otherwise DER. Verdict: decode the signature, then plain
FIPS 186-5 verification with SHA-256. One check per record, and one more per passing DER
record: re-encoding gives the input (DER has one encoding per signature). -/
def wycheproofBlb (C : Curve) (hash : Bytes → Bytes) (data : ByteArray) (countFirst p1363 : Bool) :
    M Unit := do
  match blobs data countFirst with
  | none => check false "blobby parse"
  | some bs =>
    if bs.size % 5 ≠ 0 then check false s!"blob count {bs.size} is not a multiple of 5"
    for i in [0:bs.size / 5] do
      let wx := bs[5 * i]!
      let wy := bs[5 * i + 1]!
      let msg := bs[5 * i + 2]!
      let sig := bs[5 * i + 3]!
      let pass := bs[5 * i + 4]! == [1]
      match keyOf? C (octetsToInteger wx) (octetsToInteger wy) with
      | none => check false s!"record {i}: key fails validation"
      | some Q =>
        let decoded := if p1363 then Ecdsa.decodeFixed? C sig else Der.decodeSignature? sig
        let got := match decoded with
          | none => false
          | some s => Ecdsa.verify C hash Q msg s
        check (got == pass) s!"record {i}: expected {pass}, sig {hexOf sig}"
        if pass ∧ !p1363 then
          check ((decoded.map Der.encodeSignature) == some sig) s!"record {i}: DER re-encoding"

/-- Wycheproof `ecdsa_secp256k1_sha256_bitcoin_test.json` (`EcdsaBitcoinVerify`): a signature is
valid when it is DER, low-s (BIP 62/146, the same `s ≤ n/2` as EIP-2) and verifies. One check
per test, and one more per valid test for DER re-encoding. -/
def wycheproofBitcoin (hash : Bytes → Bytes) (text : String) : M Unit := do
  let C := Secp256k1.curve
  match Lean.Json.parse text with
  | .error e => check false s!"JSON: {e}"
  | .ok j =>
    for g in (j.getObjValD "testGroups").getArr?.toOption.getD #[] do
      let pk := g.getObjValD "publicKey"
      let str (o : Lean.Json) (k : String) : String := (o.getObjValAs? String k).toOption.getD "?"
      if str pk "curve" ≠ "secp256k1" ∨ str g "sha" ≠ "SHA-256" then
        check false "group is secp256k1 with SHA-256"
      let key := (bytes? (str pk "uncompressed")).bind C.decodePoint?
      for t in (g.getObjValD "tests").getArr?.toOption.getD #[] do
        let tcId := (t.getObjValAs? Nat "tcId").toOption.getD 0
        match key, bytes? (str t "msg"), bytes? (str t "sig") with
        | some P, some msg, some sig =>
          let decoded := Der.decodeSignature? sig
          let got := match C.fullPublicKeyValidation P.toCandidate, decoded with
            | some Q, some s => Evm.isLowS s && Ecdsa.verify C hash Q msg s
            | _, _ => false
          let valid := str t "result" == "valid"
          check (got == valid) s!"tcId {tcId} ({str t "comment"}): expected {str t "result"}"
          if valid then
            check ((decoded.map Der.encodeSignature) == some sig) s!"tcId {tcId}: DER re-encoding"
        | _, _, _ => check false s!"tcId {tcId}: unparsed"

/-- ring 0.16.20's `ecdsa_verify_asn1_tests.txt` (DER) and `ecdsa_verify_fixed_tests.txt` (fixed
length): `Curve`, `Digest`, `Msg` (hex, or a quoted ASCII string), `Q` (SEC 1), `Sig`, and
`Result = P` or `F`. One check per case. -/
def ringEcdsa (hashes : Hashes) (fixed : Bool) (text : String) : M Unit := do
  let mut fields : List (String × String) := []
  for l in lines text do
    match keyValue? l with
    | some ("Result", v) =>
      let get (k : String) : String := (fields.lookup k).getD "?"
      let msg := if (get "Msg").startsWith "\"" then some (ascii ((get "Msg").replace "\"" ""))
        else bytes? (get "Msg")
      match curveByName? (get "Curve"), hashes.byName? (get "Digest"), msg, bytes? (get "Q"),
          bytes? (get "Sig") with
      | some C, some hash, some msg, some key, some sig =>
        let decoded := if fixed then Ecdsa.decodeFixed? C sig else Der.decodeSignature? sig
        let got := match decoded with
          | none => false
          | some s => Ecdsa.verifyEncoded C hash key msg s
        check (got == v.startsWith "P") s!"{get "Curve"} {get "Digest"} Sig = {get "Sig"}: expected {v}"
      | _, _, _, _, _ => check false s!"unparsed case before {l}"
      fields := []
    | some kv => fields := kv :: fields
    | none => pure ()

/-- The `[curve,hash]` section header of a CAVP file. -/
def cavpSection? (l : String) : Option (String × String) :=
  if l.startsWith "[" ∧ l.endsWith "]" then
    match ((l.drop 1).dropEnd 1).toString.splitOn "," with
    | [c, h] => some (c, h)
    | _ => none
  else none

/-- CAVP FIPS 186-4 `SigGen.txt`: `Msg`, `d`, `Qx`, `Qy`, `k`, `R`, `S` under `[curve,hash]`.
Three checks per vector: `Q = dG`, `(R, S)` from `signWith` with the given `k`, and that it
verifies. -/
def cavpSigGen (hashes : Hashes) (text : String) : M Unit := do
  let mut sect : Option (String × String) := none
  let mut fields : List (String × String) := []
  for l in lines text do
    if let some s := cavpSection? l then sect := some s; continue
    match keyValue? l with
    | some ("S", sv) =>
      let get (k : String) : Option Nat := (fields.lookup k).bind hexNat?
      match sect.bind (fun (c, _) => curveByName? c), sect.bind (fun (_, h) => hashes.byName? h),
          (fields.lookup "Msg").bind bytes?, get "d", get "Qx", get "Qy", get "k", get "R", hexNat? sv with
      | some C, some hash, some msg, some d, some qx, some qy, some k, some r, some s =>
        let name := s!"{sect} d = {(hexNatOf d).take 12}"
        check (C.publicKey d == .affine (Fp.ofNat qx) (Fp.ofNat qy)) s!"{name}: Q = dG"
        check (Ecdsa.signWith C hash d k msg == some ⟨r, s⟩) s!"{name}: (R, S)"
        check (Ecdsa.verify C hash (C.publicKey d) msg ⟨r, s⟩) s!"{name}: verifies"
      | _, _, _, _, _, _, _, _, _ => check false s!"unparsed vector before {l}"
      fields := []
    | some kv => fields := kv :: fields
    | none => pure ()

/-- CAVP FIPS 186-4 `SigVer.rsp`: `Msg`, `Qx`, `Qy`, `R`, `S`, `Result = P` or `F (reason)`.
The key goes through full public-key validation; one check per vector. -/
def cavpSigVer (hashes : Hashes) (text : String) : M Unit := do
  let mut sect : Option (String × String) := none
  let mut fields : List (String × String) := []
  for l in lines text do
    if let some s := cavpSection? l then sect := some s; continue
    match keyValue? l with
    | some ("Result", v) =>
      let get (k : String) : Option Nat := (fields.lookup k).bind hexNat?
      match sect.bind (fun (c, _) => curveByName? c), sect.bind (fun (_, h) => hashes.byName? h),
          (fields.lookup "Msg").bind bytes?, get "Qx", get "Qy", get "R", get "S" with
      | some C, some hash, some msg, some qx, some qy, some r, some s =>
        let got := match keyOf? C qx qy with
          | none => false
          | some Q => Ecdsa.verify C hash Q msg ⟨r, s⟩
        check (got == v.startsWith "P") s!"{sect} Qx = {(hexNatOf qx).take 12}: expected {v}"
      | _, _, _, _, _, _, _ => check false s!"unparsed vector before {l}"
      fields := []
    | some kv => fields := kv :: fields
    | none => pure ()

/-- `vectors/rfc6979/rfc6979.txt`: three checks per `sig` line (the public key, the
deterministic signature with SHA-256 and HMAC-SHA-256, and its verification) and one per `k`
line. -/
def rfc6979Suite (hashes : Hashes) (text : String) : M Unit := do
  for l in lines text do
    if l.isEmpty ∨ l.startsWith "#" then continue
    match words l with
    | ["sig", c, d, qx, qy, msg, r, s] =>
      match curveByName? c, hexNat? d, hexNat? qx, hexNat? qy, hexNat? r, hexNat? s with
      | some C, some d, some qx, some qy, some r, some s =>
        check (C.publicKey d == .affine (Fp.ofNat qx) (Fp.ofNat qy)) s!"{c} {msg}: Q = dG"
        check (Ecdsa.signDeterministic C hashes.sha256 hashes.hmacSha256 32 d (ascii msg) == some ⟨r, s⟩)
          s!"{c} {msg}: deterministic signature"
        check (Ecdsa.verify C hashes.sha256 (C.publicKey d) (ascii msg) ⟨r, s⟩) s!"{c} {msg}: verifies"
      | _, _, _, _, _, _ => check false s!"unparsed line {l}"
    | ["k", c, d, msg, k] =>
      match curveByName? c, hexNat? d, hexNat? k with
      | some C, some d, some k =>
        check (Rfc6979.generateK hashes.hmacSha256 32 C.n d (hashes.sha256 (ascii msg)) == some k)
          s!"{c} {msg}: k"
      | _, _, _ => check false s!"unparsed line {l}"
    | _ => check false s!"unparsed line {l}"

/-- A toy curve from a `curve <p> <a> <b> <n> <gx> <gy>` line, whose `p` must be `3 mod 4`. -/
def toyCurve? (p a b n gx gy : Nat) : Option Curve :=
  if h : p % 4 = 3 then some { p, a, b, gx, gy, n, h := 1, p_mod_four := h } else none

/-- `vectors/rfc6979/toy-retry.txt`: RFC 6979 §3.4's retry on a toy curve. Five checks per `toy`
line: the public key; the first candidate `k`; that `k` gives no signature (`r = 0` or `s = 0`);
the deterministic signature, from a later candidate; and its verification. -/
def rfc6979ToyRetry (hashes : Hashes) (text : String) : M Unit := do
  let mut curve : Option Curve := none
  for l in lines text do
    if l.isEmpty ∨ l.startsWith "#" then continue
    match words l with
    | ["curve", p, a, b, n, gx, gy] =>
      match p.toNat?, a.toNat?, b.toNat?, n.toNat?, gx.toNat?, gy.toNat? with
      | some p, some a, some b, some n, some gx, some gy => curve := toyCurve? p a b n gx gy
      | _, _, _, _, _, _ => check false s!"unparsed line {l}"
    | ["toy", d, qx, qy, msg, k, _zero, r, s] =>
      match curve, d.toNat?, qx.toNat?, qy.toNat?, k.toNat?, r.toNat?, s.toNat?, bytes? msg with
      | some C, some d, some qx, some qy, some k, some r, some s, some M =>
        let H := hashes.sha256 M
        check (C.publicKey d == .affine (Fp.ofNat qx) (Fp.ofNat qy)) s!"toy d = {d}: Q = dG"
        check (Rfc6979.generateK hashes.hmacSha256 32 C.n d H == some k) s!"toy d = {d}: first k"
        check (Ecdsa.signDigestWith C d k H == none) s!"toy d = {d}: first k gives r = 0 or s = 0"
        check (Ecdsa.signDeterministic C hashes.sha256 hashes.hmacSha256 32 d M == some ⟨r, s⟩)
          s!"toy d = {d}: deterministic signature"
        check (Ecdsa.verify C hashes.sha256 (C.publicKey d) M ⟨r, s⟩) s!"toy d = {d}: verifies"
      | _, _, _, _, _, _, _, _ => check false s!"unparsed line {l}"
    | _ => check false s!"unparsed line {l}"

/-- DER edge cases the vector files leave implicit: the shortest and longest integers, the long
length form, and BER forms DER forbids. Eleven checks. -/
def derEdges : M Unit := do
  let sig (r s : Nat) : Ecdsa.Signature := ⟨r, s⟩
  check (Der.encodeSignature (sig 1 1) == [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01]) "r = s = 1"
  check (Der.encodeSignature (sig 0x80 0x7f) == [0x30, 0x07, 0x02, 0x02, 0x00, 0x80, 0x02, 0x01, 0x7f])
    "a set top bit takes a 0x00 octet"
  let p384Max := Der.encodeSignature (sig (P384.n - 1) (P384.n - 1))
  check (p384Max.take 2 == [0x30, 0x66] ∧ p384Max.length = 2 + 0x66)
    "P-384's largest signature, 102 content octets, keeps the short length form"
  -- 528-bit integers, as for P-521: 67 content octets each, 138 in the sequence.
  let big := Der.encodeSignature (sig (2 ^ 527) (2 ^ 527 + 1))
  check (big.take 3 == [0x30, 0x81, 0x8a] ∧ big.length = 3 + 0x8a ∧
      Der.decodeSignature? big == some (sig (2 ^ 527) (2 ^ 527 + 1))) "a 138-octet sequence takes the long form"
  check (Der.decodeSignature? [0x30, 0x81, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01] == none)
    "long form for a short length"
  check (Der.decodeSignature? [0x30, 0x80, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x00, 0x00] == none)
    "indefinite length"
  check (Der.decodeSignature? [0x30, 0x07, 0x02, 0x02, 0x00, 0x01, 0x02, 0x01, 0x01] == none)
    "padded integer"
  check (Der.decodeSignature? [0x30, 0x06, 0x02, 0x01, 0x81, 0x02, 0x01, 0x01] == none) "negative integer"
  check (Der.decodeSignature? [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x00] == none)
    "trailing octet"
  check (Der.decodeSignature? [0x30, 0x05, 0x02, 0x00, 0x02, 0x01, 0x01] == none) "empty integer"
  check (Der.decodeSignature? [0x30, 0x09, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01] == none)
    "a third integer"

end CurvesVectors
