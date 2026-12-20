/-
Evaluates the specifications in `Ecc/Spec` on NIST's CAVP and ACVP-Server sets and Wycheproof's,
as `../vectors-official/official.py` writes them, and exits nonzero on any mismatch or unreadable
line, or when a file holds a different number of cases than `expectedCounts` lists for its
directory. `ecc-curves-vectors` runs `officialMain` when its first argument is
`../vectors-official` or `../vectors-full` (which git ignores; `official.py --full` writes it). Each line is one case and one check; `official.py`'s docstring gives each source and verdict
rule.

* `ecdsa curve hash qx qy msg enc sig result`: full public-key validation of `(qx, qy)`, the
  signature decoded as DER (`der`, which also must re-encode to `sig` when valid), IEEE P1363
  (`p1363`) or DER with `s ≤ n/2` (`der-lows`), then FIPS 186-5 verification.
* `ecdsa-rs curve hash qx qy msg r s result`: the same on `(r, s)`.
* `ecdsa-sign curve hash d k msg r s qx qy`: `Q = dG`, `(r, s)` from `signWith` with `k`, and its
  verification.
* `ecdsa-det curve hash d k msg r s qx qy`: as `ecdsa-sign`, and RFC 6979's `k` and signature
  with HMAC on the same hash.
* `keypair curve d qx qy`: `Q = dG`. `pkv curve qx qy result`: full public-key validation.
* `ecdh curve d pub shared result`: SEC 1 decoding, validation and the CDH primitive.
  `ecdh-xy curve d qx qy shared result`: validation of `(qx, qy)` and the primitive.
* `x25519 priv pub shared`, `x25519-base priv pub`: RFC 7748's X25519.
* `ed25519 pk msg sig result`: RFC 8032 verification. `ed25519-sign sk pk msg sig`: the public
  key, the signature and its verification. `ed25519-key sk pk`. `ed25519-point pk result`: RFC
  8032 section 5.1.3 decoding.
-/
import Ecc.CurvesVectors.Ecdsa
import Ecc.CurvesVectors.Curve25519
import Ecc.CurvesVectors.Weierstrass
import Sha2.Spec.Bytes
import Sha2.Spec.Hmac

open Ecc.Spec CurvesVectors

namespace CurvesOfficial

/-- Each vector file of a directory and the number of cases it holds. -/
def expectedCounts : String → List (String × Nat)
  | "vectors-full" =>
    [("acvp-ecdsa.txt", 103), ("cavp-ecdsa.txt", 181), ("wycheproof-ecdh-1.txt", 2309),
     ("wycheproof-ecdh-2.txt", 48), ("wycheproof-ecdsa-1.txt", 2302),
     ("wycheproof-ecdsa-2.txt", 1822), ("wycheproof-ecdsa-3.txt", 302)]
  | _ =>
    [("acvp-25519.txt", 114), ("acvp-ecdsa.txt", 299), ("cavp-ecdh.txt", 100),
     ("cavp-ecdsa-186-3-truncated.txt", 40), ("cavp-ecdsa.txt", 219), ("cavp-keys.txt", 44),
     ("wycheproof-25519.txt", 728), ("wycheproof-ecdh.txt", 416), ("wycheproof-ecdsa.txt", 1382)]

private def viaByteArray (f : ByteArray → ByteArray) (M : Bytes) : Bytes :=
  (f ⟨M.toArray⟩).data.toList

/-- A SHA-2 hash by the runner's name: the hash, HMAC with it (key first) and its length. -/
def hashOf? (name : String) : Option ((Bytes → Bytes) × (Bytes → Bytes → Bytes) × Nat) :=
  let mk (H : Sha2.Spec.HashFunction) :=
    (viaByteArray H.hash, fun (K M : Bytes) => (Sha2.Spec.hmac H ⟨K.toArray⟩ ⟨M.toArray⟩).data.toList, H.L)
  match name with
  | "sha224" => some (mk .sha224)
  | "sha256" => some (mk .sha256)
  | "sha384" => some (mk .sha384)
  | "sha512" => some (mk .sha512)
  | "sha512-224" => some (mk .sha512_224)
  | "sha512-256" => some (mk .sha512_256)
  | _ => none

def sha512 : Bytes → Bytes := viaByteArray Sha2.Spec.Bytes.sha512

abbrev Fields := List (String × String)

def parseFields (words : List String) : Except String Fields :=
  words.mapM fun w =>
    match w.splitOn "=" with
    | [k, v] => pure (k, v)
    | _ => throw s!"bad field '{w}'"

def Fields.str (fs : Fields) (k : String) : Except String String :=
  match fs.lookup k with
  | some v => pure v
  | none => throw s!"missing field '{k}'"

def Fields.bytes (fs : Fields) (k : String) : Except String Bytes := do
  match bytes? (← fs.str k) with
  | some b => pure b
  | none => throw s!"field '{k}' is not hex"

def Fields.nat (fs : Fields) (k : String) : Except String Nat := do
  match hexNat? (← fs.str k) with
  | some n => pure n
  | none => throw s!"field '{k}' is not a hex integer"

def Fields.curve (fs : Fields) : Except String Curve := do
  let name ← fs.str "curve"
  match curveByName? name with
  | some C => pure C
  | none => throw s!"unknown curve '{name}'"

def Fields.hash (fs : Fields) : Except String ((Bytes → Bytes) × (Bytes → Bytes → Bytes) × Nat) := do
  let name ← fs.str "hash"
  match hashOf? name with
  | some h => pure h
  | none => throw s!"unknown hash '{name}'"

/-- `valid` is `true`, `invalid` is `false`. -/
def Fields.result (fs : Fields) : Except String Bool := do
  match ← fs.str "result" with
  | "valid" => pure true
  | "invalid" => pure false
  | r => throw s!"unknown result '{r}'"

def verdict (b : Bool) : String := if b then "valid" else "invalid"

/-- One line's check: `none` when it passes, otherwise what differs. -/
def evalLine (kind : String) (fs : Fields) : Except String (Option String) := do
  let expectBool (want got : Bool) : Option String :=
    if want == got then none else some s!"expected {verdict want}, got {verdict got}"
  match kind with
  | "ecdsa" =>
    let C ← fs.curve
    let (hash, _, _) ← fs.hash
    let sig ← fs.bytes "sig"
    let enc ← fs.str "enc"
    let decoded ← match enc with
      | "der" | "der-lows" => pure (Der.decodeSignature? sig)
      | "p1363" => pure (Ecdsa.decodeFixed? C sig)
      | e => throw s!"unknown encoding '{e}'"
    let (qx, qy, M) := (← fs.nat "qx", ← fs.nat "qy", ← fs.bytes "msg")
    let got := match keyOf? C qx qy, decoded with
      | some Q, some s => Ecdsa.verify C hash Q M s && (enc != "der-lows" || Evm.isLowS s)
      | _, _ => false
    let want ← fs.result
    if let some m := expectBool want got then return some m
    if want && enc != "p1363" && (decoded.map Der.encodeSignature) != some sig then
      return some "DER re-encoding differs"
    return none
  | "ecdsa-rs" =>
    let C ← fs.curve
    let (hash, _, _) ← fs.hash
    let (qx, qy, M) := (← fs.nat "qx", ← fs.nat "qy", ← fs.bytes "msg")
    let sig : Ecdsa.Signature := ⟨← fs.nat "r", ← fs.nat "s"⟩
    let got := match keyOf? C qx qy with
      | some Q => Ecdsa.verify C hash Q M sig
      | none => false
    return expectBool (← fs.result) got
  | "ecdsa-sign" | "ecdsa-det" =>
    let C ← fs.curve
    let (hash, hmac, hlen) ← fs.hash
    let (d, k, M) := (← fs.nat "d", ← fs.nat "k", ← fs.bytes "msg")
    let sig : Ecdsa.Signature := ⟨← fs.nat "r", ← fs.nat "s"⟩
    let Q := C.publicKey d
    if Q != pointOf C (← fs.nat "qx") (← fs.nat "qy") then return some "Q ≠ dG"
    if Ecdsa.signWith C hash d k M != some sig then return some "(r, s) from k differs"
    if !Ecdsa.verify C hash Q M sig then return some "the signature does not verify"
    if kind == "ecdsa-det" then
      if Rfc6979.generateK hmac hlen C.n d (hash M) != some k then return some "RFC 6979 k differs"
      if Ecdsa.signDeterministic C hash hmac hlen d M != some sig then
        return some "RFC 6979 signature differs"
    return none
  | "keypair" =>
    let C ← fs.curve
    return if C.publicKey (← fs.nat "d") == pointOf C (← fs.nat "qx") (← fs.nat "qy") then none
      else some "Q ≠ dG"
  | "pkv" =>
    let C ← fs.curve
    return expectBool (← fs.result) (keyOf? C (← fs.nat "qx") (← fs.nat "qy")).isSome
  | "ecdh" | "ecdh-xy" =>
    let C ← fs.curve
    let d ← fs.nat "d"
    let got ← if kind == "ecdh" then pure (C.ecdh? d (← fs.bytes "pub"))
      else pure ((keyOf? C (← fs.nat "qx") (← fs.nat "qy")).bind (C.cdh? d))
    let want ← fs.result
    let shared ← fs.bytes "shared"
    return if want then (if got == some shared then none else some s!"shared secret {got.map hexOf}")
      else (if got.isNone then none else some s!"expected invalid, got {got.map hexOf}")
  | "x25519" =>
    let got := X25519.x25519 (← fs.bytes "priv") (← fs.bytes "pub")
    return if got == (← fs.bytes "shared") then none else some s!"shared secret {hexOf got}"
  | "x25519-base" =>
    let got := X25519.x25519 (← fs.bytes "priv") X25519.basePoint
    return if got == (← fs.bytes "pub") then none else some s!"public key {hexOf got}"
  | "ed25519" =>
    return expectBool (← fs.result)
      (Ed25519.verify sha512 (← fs.bytes "pk") (← fs.bytes "msg") (← fs.bytes "sig"))
  | "ed25519-sign" =>
    let (sk, pk, M, sig) := (← fs.bytes "sk", ← fs.bytes "pk", ← fs.bytes "msg", ← fs.bytes "sig")
    if Ed25519.publicKey sha512 sk != pk then return some "public key differs"
    if Ed25519.sign sha512 sk M != sig then return some "signature differs"
    if !Ed25519.verify sha512 pk M sig then return some "the signature does not verify"
    return none
  | "ed25519-key" =>
    return if Ed25519.publicKey sha512 (← fs.bytes "sk") == (← fs.bytes "pk") then none
      else some "public key differs"
  | "ed25519-point" =>
    return expectBool (← fs.result) (Ed25519.decodePoint? (← fs.bytes "pk")).isSome
  | _ => throw s!"unknown kind '{kind}'"

structure Line where
  number : Nat
  text : String
  deriving Inhabited

/-- One file: `(cases, failure messages)`. Lines run on `threads` dedicated tasks. -/
def runFile (path : System.FilePath) (threads : Nat) : IO (Nat × Array String) := do
  let text ← IO.FS.readFile path
  let lines := ((text.splitOn "\n").zipIdx.map fun (t, i) =>
    ({ number := i + 1, text := t.trimAscii.toString } : Line)).toArray
  let judge (l : Line) : Option (Option String) :=
    if l.text.isEmpty || l.text.startsWith "#" then none
    else
      match l.text.splitOn " " with
      | [] => none
      | kind :: rest =>
        some <| match parseFields rest >>= evalLine kind with
          | .ok none => none
          | .ok (some m) => some s!"{path.fileName.getD ""}:{l.number}: {kind}: {m}"
          | .error e => some s!"{path.fileName.getD ""}:{l.number}: unreadable: {e}"
  let shards := (List.range threads).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range lines.size).filterMap fun i =>
        if i % threads = s then (judge lines[i]!).map (i, ·) else none
  let results := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  return (results.size, results.filterMap (·.2))

/-- Whether a runner's first argument is an official vector directory, `vectors-official` or
`vectors-full`, which `officialMain` reads. -/
def handles : List String → Bool
  | d :: _ => [some "vectors-official", some "vectors-full"].contains (System.FilePath.mk d).normalize.fileName
  | [] => false

def officialMain (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "../vectors-official"
  let expected := expectedCounts ((dir.normalize.fileName).getD "")
  let threads := ((← IO.getEnv "ECC_VECTORS_THREADS").bind String.toNat?).getD 4 |>.max 1
  let entries ← if ← dir.isDir then dir.readDir else pure #[]
  let files := (entries.filter (·.path.extension == some "txt")).map (·.fileName) |>.qsort (· < ·)
  let mut ok := true
  let mut total := 0
  for f in files do
    let start ← IO.monoMsNow
    let (cases, failures) ← runFile (dir / f) threads
    total := total + cases
    let countOk := expected.lookup f == some cases
    let pass := failures.isEmpty && countOk
    ok := ok && pass
    IO.println s!"{if pass then "PASS" else "FAIL"} {f}: {cases} cases, {failures.size} failures, {(← IO.monoMsNow) - start} ms"
    for m in failures.toList.take 20 do IO.println s!"  {m}"
    unless countOk do IO.println s!"  expected {expected.lookup f} cases"
  for (name, _) in expected do
    unless files.contains name do
      ok := false
      IO.println s!"FAIL {name}: missing from {dir}"
  IO.println s!"{files.size} files, {total} cases: {if ok && total > 0 then "PASS" else "FAIL"}"
  return if ok && total > 0 then 0 else 1

end CurvesOfficial
