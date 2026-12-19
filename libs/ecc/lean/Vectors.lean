/-
Evaluates the specification in `Ecc/Spec` on known-answer vectors and exits nonzero on any
mismatch, or when a suite reads a different number of vectors than its source holds, so a parser
that silently skips vectors fails too. Run from this directory: `lake exe ecc-vectors`.

The files under `vectors/` are the P-384 parts of the official sources, byte for byte once the
repository's `.gitattributes` has normalized CAVP's CRLF line endings to LF, except the two
hand-written edge-case files:
* `cavp/KAS_ECC_CDH_PrimitiveTest-P384.txt`: lines 615 to 817 of `KAS_ECC_CDH_PrimitiveTest.txt`
  in NIST CAVP's `ecccdhtestvectors.zip` (SP 800-56A §5.7.1.2 ECC CDH primitive).
* `cavp/KeyPair-P384.rsp` and `cavp/PKV-P384.rsp`: lines 145 to 190 of `KeyPair.rsp` and 157 to
  206 of `PKV.rsp` in NIST CAVP's `186-4ecdsatestvectors.zip` (key pairs and public-key
  validation).
* `pai/nisttv-P384.txt`: lines 650 to 860 of point-at-infinity.org's `ecc/nisttv`, the P-384
  scalar multiplications `kG` (`p384` 0.13.1 carries the same table as its group test vectors).
* `wycheproof/ecdh_secp384r1_ecpoint_test.json`: Wycheproof's ECDH P-384 tests with SEC 1 point
  encodings (C2SP/wycheproof `testvectors_v1`). The ASN.1 variant repeats these point cases and
  adds SubjectPublicKeyInfo parsing cases, which belong to X.509, not to this specification.
* `hybrid/concrete-hybrid-kems-04-B3.txt`: lines 3521 to 5396 of
  `draft-irtf-cfrg-concrete-hybrid-kems-04.txt`, Appendix B.3's MLKEM1024-P384 vectors.
* `sec1/decode-edge-cases.txt` and `hybrid/random-scalar-edge-cases.txt`: hand-written edge
  cases, each file's header says where its verdicts come from.
-/
import Ecc
import Lean.Data.Json

open Ecc.Spec

namespace Vectors

/-! ## Hex and text -/

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def isHex (s : String) : Bool := s.toList.all fun c => (hexDigit? c).isSome

/-- Octets from an even number of hex digits; `-` is the empty string. -/
def bytes? (s : String) : Option Bytes :=
  if s = "-" then some []
  else
    let rec go : List Char → Option Bytes
      | [] => some []
      | hi :: lo :: rest => do
        let h ← hexDigit? hi
        let l ← hexDigit? lo
        let tail ← go rest
        pure (UInt8.ofNat (16 * h + l) :: tail)
      | [_] => none
    go s.toList

/-- An integer from any number of hex digits. -/
def hexNat? (s : String) : Option Nat :=
  s.toList.foldlM (fun acc c => (hexDigit? c).map (16 * acc + ·)) 0

def decNat? (s : String) : Option Nat := s.toNat?

def hexOf (b : Bytes) : String :=
  String.join (b.map fun x =>
    let d := Nat.toDigits 16 x.toNat
    String.ofList (if d.length = 1 then '0' :: d else d))

def hexNatOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def lines (s : String) : List String :=
  (s.splitOn "\n").map fun l => (l.replace "\r" "").trimAscii.toString

/-- `key = value` with the key and value trimmed. -/
def keyValue? (l : String) : Option (String × String) :=
  match l.splitOn " = " with
  | [k, v] => some (k.trimAscii.toString, v.trimAscii.toString)
  | _ => none

/-! ## Results -/

structure Suite where
  name : String
  passed : Nat := 0
  failed : Nat := 0
  messages : Array String := #[]

abbrev M := StateT Suite IO

def check (ok : Bool) (what : String) : M Unit :=
  modify fun s =>
    if ok then { s with passed := s.passed + 1 }
    else { s with failed := s.failed + 1, messages := s.messages.push what }

def p384 := P384.curve

def pointOf (x y : Nat) : Point p384.F := .affine (Fp.ofNat x) (Fp.ofNat y)

def showPoint : Point p384.F → String
  | .infinity => "infinity"
  | .affine x y => s!"{hexNatOf x.val} {hexNatOf y.val}"

/-! ## Suites -/

/-- Domain parameter sanity: `G` on the curve, `nG = O`, `(n − 1)G = −G`, the double-and-add
`smul` against `k`-fold addition for `k ≤ 64`, and the octet lengths. -/
def params : M Unit := do
  let C := p384
  check (C.onCurve C.g) "G is on the curve"
  check (C.smul C.n C.g == .infinity) "nG = O"
  check (C.smul (C.n - 1) C.g == C.neg C.g) "(n - 1)G = -G"
  check (C.smul (C.n + 1) C.g == C.g) "(n + 1)G = G"
  check (C.a + 3 = C.p) "a = -3"
  check (C.fieldLen = 48) "field octet length 48"
  check (Fp.byteLen C.n = 48) "scalar octet length 48"
  for k in List.range 65 do
    check (C.smul k C.g == C.smulByAddition k C.g) s!"smul {k} G = {k}-fold sum"
  let P := C.smul 0x1234567 C.g
  let Q := C.smul 0x89abcdef C.g
  check (C.add P Q == C.smul (0x1234567 + 0x89abcdef) C.g) "aG + bG = (a + b)G"
  check (C.add P (C.neg P) == .infinity) "P + (-P) = O"
  check (C.add P .infinity == P ∧ C.add .infinity P == P) "P + O = O + P = P"

/-- point-at-infinity.org's `kG` table: `k = <decimal>`, `x = <hex>`, `y = <hex>`. -/
def pai (text : String) : M Unit := do
  let mut k? : Option Nat := none
  let mut x? : Option Nat := none
  for l in lines text do
    match keyValue? l with
    | some ("k", v) => k? := decNat? v
    | some ("x", v) => x? := hexNat? v
    | some ("y", v) =>
      match k?, x?, hexNat? v with
      | some k, some x, some y =>
        check (p384.smul k p384.g == pointOf x y) s!"kG for k = {k}"
        check (p384.encodePoint false (p384.smul k p384.g) =
          0x04 :: (integerToOctets x 48 ++ integerToOctets y 48)) s!"encode kG for k = {k}"
      | _, _, _ => check false s!"unparsed vector before {l}"
      k? := none; x? := none
    | _ => pure ()

/-- CAVP `KeyPair.rsp`: `d`, `Qx`, `Qy` with `Q = dG` (SEC 1 §3.2.1). -/
def keyPair (text : String) : M Unit := do
  let mut d? : Option Nat := none
  let mut x? : Option Nat := none
  for l in lines text do
    match keyValue? l with
    | some ("d", v) => d? := hexNat? v
    | some ("Qx", v) => x? := hexNat? v
    | some ("Qy", v) =>
      match d?, x?, hexNat? v with
      | some d, some x, some y => check (p384.publicKey d == pointOf x y) s!"Q = dG for d = {hexNatOf d}"
      | _, _, _ => check false s!"unparsed vector before {l}"
    | _ => pure ()

/-- CAVP `PKV.rsp`: `Qx`, `Qy` and `Result = P` or `F (reason)`, for SP 800-56A §5.6.2.3.3 full
public-key validation (the FIPS 186-4 routine is the same four steps). Partial validation must
agree, since `h = 1`. -/
def pkv (text : String) : M Unit := do
  let mut x? : Option Nat := none
  let mut y? : Option Nat := none
  for l in lines text do
    match keyValue? l with
    | some ("Qx", v) => x? := hexNat? v
    | some ("Qy", v) => y? := hexNat? v
    | some ("Result", v) =>
      match x?, y? with
      | some x, some y =>
        let expect := v.startsWith "P"
        let full := (p384.fullPublicKeyValidation (.affine x y)).isSome
        let part := (p384.partialPublicKeyValidation (.affine x y)).isSome
        check (full == expect ∧ part == expect) s!"PKV Qx = {hexNatOf x}: expected {v}"
      | _, _ => check false s!"unparsed vector before {l}"
    | _ => pure ()

/-- CAVP ECC CDH primitive (SP 800-56A §5.7.1.2): `QIUT = dIUT G`, `QCAVS` passes full
validation, `Z = x(dIUT QCAVS)`, and the same `Z` through SEC 1 decoding of `QCAVS` in both
forms. -/
def cdh (text : String) : M Unit := do
  let mut fields : List (String × String) := []
  for l in lines text do
    match keyValue? l with
    | some ("ZIUT", z) =>
      let get (k : String) : Option Nat := (fields.lookup k).bind hexNat?
      match get "QCAVSx", get "QCAVSy", get "dIUT", get "QIUTx", get "QIUTy", bytes? z with
      | some qx, some qy, some d, some ux, some uy, some Z =>
        let name := s!"CDH COUNT = {(fields.lookup "COUNT").getD "?"}"
        check (p384.publicKey d == pointOf ux uy) s!"{name}: QIUT = dIUT G"
        match p384.fullPublicKeyValidation (.affine qx qy) with
        | none => check false s!"{name}: QCAVS fails validation"
        | some Q =>
          check (p384.cdh? d Q == some Z) s!"{name}: Z"
          check (p384.ecdh? d (p384.encodePoint false Q) == some Z) s!"{name}: Z from uncompressed QCAVS"
          check (p384.ecdh? d (p384.encodePoint true Q) == some Z) s!"{name}: Z from compressed QCAVS"
      | _, _, _, _, _, _ => check false s!"unparsed vector before {l}"
      fields := []
    | some kv => fields := kv :: fields
    | none => pure ()

open Lean in
/-- Wycheproof ECDH with SEC 1 encoded public keys. `valid` must give `shared`, `invalid` must be
rejected, and `acceptable` (a compressed public key, which SEC 1 §2.3.4 decodes) must give
`shared`. -/
def wycheproof (text : String) : M Unit := do
  match Json.parse text with
  | .error e => check false s!"JSON: {e}"
  | .ok j =>
    let groups := (j.getObjValD "testGroups").getArr?.toOption.getD #[]
    for g in groups do
      check (g.getObjValD "curve" == "secp384r1" ∧ g.getObjValD "encoding" == "ecpoint")
        "group is secp384r1 with ecpoint encoding"
      for t in (g.getObjValD "tests").getArr?.toOption.getD #[] do
        let str (k : String) : String := (t.getObjValAs? String k).toOption.getD "?"
        let tcId := (t.getObjValAs? Nat "tcId").toOption.getD 0
        match bytes? (str "public"), bytes? (str "private"), bytes? (str "shared") with
        | some pub, some priv, some shared =>
          let got := p384.ecdh? (octetsToInteger priv) pub
          let expected := if str "result" == "invalid" then none else some shared
          check (got == expected)
            s!"Wycheproof tcId {tcId} ({str "comment"}): expected {str "result"}, got {got.map hexOf}"
        | _, _, _ => check false s!"Wycheproof tcId {tcId}: unparsed"

/-- SEC 1 §2.3.4 edge cases: the decoded point or verdict, and for a decoded point the §2.3.3
encoding in the input's own form gives the input back. -/
def sec1Edge (text : String) : M Unit := do
  for l in lines text do
    if l.isEmpty ∨ l.startsWith "#" then continue
    let l := ((l.splitOn "#").headD "").trimAscii.toString
    match l.splitOn " " with
    | name :: input :: expected =>
      match bytes? input with
      | none => check false s!"{name}: input"
      | some M =>
        let got := p384.decodePoint? M
        let want := match expected with
          | ["invalid"] => some "invalid"
          | ["infinity"] => some "infinity"
          | [x, y] => some s!"{hexNatOf ((hexNat? x).getD 0)} {hexNatOf ((hexNat? y).getD 0)}"
          | _ => none
        check (some ((got.map showPoint).getD "invalid") == want) s!"{name}: got {(got.map showPoint).getD "invalid"}"
        match got with
        | some P =>
          let compressed := M.length = p384.fieldLen + 1
          check (p384.encodePoint compressed P = M) s!"{name}: re-encoding"
        | none => pure ()
    | _ => check false s!"unparsed line {l}"

/-- `draft-irtf-cfrg-concrete-hybrid-kems-04` §3.1.1 `RandomScalar` edge cases. -/
def randomScalarEdge (text : String) : M Unit := do
  for l in lines text do
    if l.isEmpty ∨ l.startsWith "#" then continue
    match l.splitOn " " with
    | [name, seed, expected] =>
      let want := if expected = "fail" then none else hexNat? expected
      match bytes? seed with
      | some s => check (P384.nominalGroup.randomScalar s == want) s!"RandomScalar {name}"
      | none => check false s!"{name}: seed"
    | _ => check false s!"unparsed line {l}"

/-- The fields of Appendix B.3, one record per vector. A field starts at `name = <hex>` and goes on
over the following lines of hex digits; page headers and footers between them are skipped. -/
def hybridRecords (text : String) : List (List (String × String)) := Id.run do
  let mut records : List (List (String × String)) := []
  let mut current : List (String × String) := []
  for l in lines text do
    match keyValue? l with
    | some (k, v) =>
      if k = "seed" ∧ !current.isEmpty then
        records := current.reverse :: records
        current := []
      current := (k, v) :: current
    | none =>
      if !l.isEmpty ∧ isHex l then
        match current with
        | (k, v) :: rest => current := (k, v ++ l) :: rest
        | [] => pure ()
  if !current.isEmpty then records := current.reverse :: records
  return records.reverse

/-- Appendix B.3 (MLKEM1024-P384), the P-384 nominal group's part: `ek_T` and `ct_T` are the last
`Nelem` octets of the encapsulation key and the ciphertext, the group's randomness is the last
`Nseed` octets of `randomness` (`hybrid-kems-12` Appendix A), and `decapsulation_key_t` is the
private scalar. Checks `ek_T = Exp(g, dk_T)`, `ct_T = Exp(g, RandomScalar(r_T))`, and that both
sides' `ElementToSharedSecret` agree. -/
def hybrid (text : String) : M Unit := do
  let G := P384.nominalGroup
  for r in hybridRecords text do
    let get (k : String) : Option Bytes := (r.lookup k).bind bytes?
    match get "seed", get "randomness", get "encapsulation_key", get "decapsulation_key_t",
        get "ciphertext" with
    | some seed, some rnd, some ek, some dkT, some ct =>
      let name := s!"B.3 seed {(hexOf seed).take 8}"
      check (seed.length = 32 ∧ rnd.length = 32 + G.Nseed ∧ ek.length = 1665 ∧ ct.length = 1665 ∧
        dkT.length = G.Nscalar) s!"{name}: lengths"
      let ekT := ek.drop (ek.length - G.Nelem)
      let ctT := ct.drop (ct.length - G.Nelem)
      let rT := rnd.drop (rnd.length - G.Nseed)
      let dT := octetsToInteger dkT
      check (G.exp G.g dT == some ekT) s!"{name}: ek_T = Exp(g, dk_T)"
      match G.randomScalar rT with
      | none => check false s!"{name}: RandomScalar(r_T) failed"
      | some skE =>
        check (G.exp G.g skE == some ctT) s!"{name}: ct_T = Exp(g, sk_E)"
        let sender := (G.exp ekT skE).bind G.elementToSharedSecret
        let receiver := (G.exp ctT dT).bind G.elementToSharedSecret
        check (sender.isSome ∧ sender == receiver ∧ sender.map List.length == some G.Nss)
          s!"{name}: ss_T agrees"
    | _, _, _, _, _ => check false s!"B.3 record unparsed: {r.map Prod.fst}"

/-- The nominal group's errors (`hybrid-kems-12` §4.2): `Exp` on a byte string that is not a valid
`Nelem`-octet element, or to `O`. -/
def nominalErrors : M Unit := do
  let G := P384.nominalGroup
  let C := p384
  let gC := C.encodePoint true C.g
  check (G.g = C.encodePoint false C.g ∧ G.g.length = G.Nelem) "g is G uncompressed"
  check (G.exp gC 2 == none) "Exp rejects a compressed element"
  check (G.exp [0x00] 2 == none) "Exp rejects the encoding of O"
  check (G.exp (G.g.set 96 (G.g[96]! + 1)) 2 == none) "Exp rejects a point off the curve"
  check (G.exp (G.g ++ [0]) 2 == none) "Exp rejects a long element"
  check (G.exp G.g 0 == none) "Exp(g, 0) is an error"
  check (G.exp G.g C.n == none) "Exp(g, n) is an error"
  check (G.exp G.g 1 == some G.g) "Exp(g, 1) = g"
  check (G.elementToSharedSecret gC == none) "ElementToSharedSecret rejects a compressed element"
  check (G.elementToSharedSecret G.g == some (integerToOctets C.gx 48)) "ElementToSharedSecret(g) = G_x"

/-! ## Driver -/

def runSuite (name : String) (expected : Nat) (body : M Unit) : IO Bool := do
  let ((), s) ← body.run { name }
  let total := s.passed + s.failed
  let countOk := total = expected
  IO.println s!"{name}: {s.passed} passed, {s.failed} failed, {total} checks (expected {expected})"
  for m in s.messages.toList.take 20 do IO.println s!"  FAIL {m}"
  if !countOk then IO.println s!"  FAIL {name}: ran {total} checks, expected {expected}"
  return s.failed = 0 ∧ countOk

end Vectors

open Vectors in
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "vectors"
  let read (f : String) : IO String := IO.FS.readFile (dir / f)
  let mut ok := true
  ok := (← runSuite "params" 75 params) && ok
  ok := (← runSuite "pai-kG" 104 (pai (← read "pai/nisttv-P384.txt"))) && ok
  ok := (← runSuite "cavp-keypair" 10 (keyPair (← read "cavp/KeyPair-P384.rsp"))) && ok
  ok := (← runSuite "cavp-pkv" 12 (pkv (← read "cavp/PKV-P384.rsp"))) && ok
  ok := (← runSuite "cavp-cdh" 100 (cdh (← read "cavp/KAS_ECC_CDH_PrimitiveTest-P384.txt"))) && ok
  ok := (← runSuite "wycheproof-ecdh-ecpoint" 791
    (wycheproof (← read "wycheproof/ecdh_secp384r1_ecpoint_test.json"))) && ok
  ok := (← runSuite "sec1-decode" 61 (sec1Edge (← read "sec1/decode-edge-cases.txt"))) && ok
  ok := (← runSuite "random-scalar" 13
    (randomScalarEdge (← read "hybrid/random-scalar-edge-cases.txt"))) && ok
  ok := (← runSuite "hybrid-B3" 40 (hybrid (← read "hybrid/concrete-hybrid-kems-04-B3.txt"))) && ok
  ok := (← runSuite "nominal-group-errors" 10 nominalErrors) && ok
  IO.println (if ok then "ecc-vectors: PASS" else "ecc-vectors: FAIL")
  return if ok then 0 else 1
