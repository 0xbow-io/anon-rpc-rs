/-
Evaluates the specification on C2SP x509-limbo's server-validation cases, as
`vectors-official/official.py` writes them, with the `server` line of `X509/Vectors/Run.lean`
(`verifyServer`), and exits nonzero on any mismatch or unreadable line, or when a file holds a
different number of cases than `expectedCounts` lists for its directory. `x509-vectors` runs
`officialMain` when its first argument is `vectors-official` or `vectors-full` (which git ignores;
`official.py --full` writes it). `dosList` keeps limbo's denial-of-service cases out by name.
x509-verify's `tests/kat.rs` runs the same files with the same lists. `scopeList` holds the cases whose limbo verdict the
specification doesn't share; each run prints them by class with the generator's left-out
counts. Lines spread over `X509_VECTORS_THREADS` dedicated tasks
(default 4). Each failure names limbo's case id. The files under `vectors/` are separate and
unchanged.
-/
import X509.Vectors.Run

open X509.Vectors

namespace X509Official

/-- Each vector file of a directory, the number of cases it holds and how many of them
`scopeList` names. -/
def expectedCounts : String → List (String × Nat × Nat)
  | "vectors-full" => [("limbo-server.txt", 9661, 24)]
  | _ => [("limbo-server.txt", 79, 13)]

/-- The kept limbo cases whose expected verdict the specification doesn't share, each with its
class. The coordinator's ruling of 2026-12-08 accepts these classes as scope; they go to the phase
report as a scope question and stay visible here: every run prints and counts them, a listed case
that matches limbo fails the run, and so does a mismatch that isn't listed.
* `issuing-ca`: an RFC 5280 rule for issuing CAs (section 4) that the section 6.1 algorithm
  doesn't check. `rfc5280::nc::invalid-dnsname-leading-period` is also the documented choice in
  `dnsWithin` to accept a leading dot.
* `trust-anchor`: trust anchor certificate contents, which `TrustAnchor.ofCertificate` doesn't
  read (RFC 5280 6.1.1 d, RFC 5937 3).
* `cabf`: a CA/Browser Forum Baseline Requirements rule.
* `ca-as-end-entity`: `verifyServer` refuses a CA certificate as the end entity, a documented
  choice; limbo reads RFC 5280 as allowing it. -/
def scopeList : List (String × String) :=
  [("rfc5280::aki::critical-aki", "issuing-ca"),
   ("rfc5280::aki::leaf-missing-aki", "issuing-ca"),
   ("rfc5280::aki::intermediate-missing-aki", "issuing-ca"),
   ("rfc5280::ski::critical-ski", "issuing-ca"),
   ("rfc5280::ski::intermediate-missing-ski", "issuing-ca"),
   ("rfc5280::nc::not-allowed-in-ee-noncritical", "issuing-ca"),
   ("rfc5280::nc::not-allowed-in-ee-critical", "issuing-ca"),
   ("rfc5280::nc::invalid-dnsname-leading-period", "issuing-ca"),
   ("rfc5280::pc::ica-noncritical-pc", "issuing-ca"),
   ("rfc5280::san::noncritical-with-empty-subject", "issuing-ca"),
   ("rfc5280::san::underscore-dns", "issuing-ca"),
   ("rfc5280::ca-empty-subject", "issuing-ca"),
   ("rfc5280::leaf-ku-keycertsign", "issuing-ca"),
   ("rfc5280::validity::expired-root", "trust-anchor"),
   ("rfc5280::ski::root-missing-ski", "trust-anchor"),
   ("rfc5280::unknown-critical-extension-root", "trust-anchor"),
   ("rfc5280::root-missing-basic-constraints", "trust-anchor"),
   ("rfc5280::root-non-critical-basic-constraints", "trust-anchor"),
   ("webpki::aki::root-with-aki-missing-keyidentifier", "cabf"),
   ("webpki::aki::root-with-aki-authoritycertissuer", "cabf"),
   ("webpki::aki::root-with-aki-authoritycertserialnumber", "cabf"),
   ("webpki::aki::root-with-aki-all-fields", "cabf"),
   ("webpki::aki::root-with-aki-ski-mismatch", "cabf"),
   ("webpki::cn::ipv4-hex-mismatch", "cabf"),
   ("webpki::cn::punycode-not-in-san", "cabf"),
   ("webpki::cn::ipv4-leading-zeros-mismatch", "cabf"),
   ("webpki::cn::ipv6-uppercase-mismatch", "cabf"),
   ("webpki::cn::ipv6-uncompressed-mismatch", "cabf"),
   ("webpki::cn::ipv6-non-rfc5952-mismatch", "cabf"),
   ("webpki::cn::utf8-vs-punycode-mismatch", "cabf"),
   ("webpki::cn::not-in-san", "cabf"),
   ("webpki::cn::case-mismatch", "cabf"),
   ("webpki::san::san-critical-with-nonempty-subject", "cabf"),
   ("webpki::malformed-aia", "cabf"),
   ("webpki::forbidden-rsa-not-divisible-by-8-in-root", "cabf"),
   ("pathlen::validation-ignores-pathlen-in-leaf", "ca-as-end-entity"),
   ("rfc5280::ca-as-leaf", "ca-as-end-entity")]

/-- x509-limbo's denial-of-service cases, which stay out of these runs by name: `official.py`
leaves their feature out, and a line with one of these IDs fails the run. x509-verify's
`tests/limbo/dos.txt` runs them under a time bound; `vectors/generated-bounds.txt` pins each
work bound of `Bounds.profile` with cases this runner finishes. -/
def dosList : List String :=
  ["pathological::nc-dos-1",
   "pathological::nc-dos-2",
   "pathological::nc-dos-3",
   "pathological::pathological-chain-distinct-subject-distinct-key",
   "pathological::pathological-chain-same-subject-distinct-key",
   "pathological::pathological-chain-distinct-subject-same-key",
   "pathological::pathological-chain-same-subject-same-key"]

/-- The `id=` field of a line, for reports. -/
def caseId (line : String) : String :=
  ((line.splitOn " ").find? (·.startsWith "id=")).map (·.drop 3 |>.toString) |>.getD "?"

/-- What one file's run found. -/
structure FileResult where
  cases : Nat
  failures : Array String
  /-- Verdicts by match or mismatch and the specification's outcome. -/
  tally : List (String × Nat)
  /-- The `scopeList` cases met, one report line each. -/
  listed : Array String
  /-- The generator's `# left out: REASON: N` header lines. -/
  leftOut : List String

def bump (tally : List (String × Nat)) (key : String) : List (String × Nat) :=
  match tally.lookup key with
  | some n => (key, n + 1) :: tally.filter (·.1 ≠ key)
  | none => (key, 1) :: tally

def runFile (path : System.FilePath) (threads : Nat) : IO FileResult := do
  let lines := ((← IO.FS.readFile path).splitOn "\n").toArray
  let shards := (List.range threads).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range lines.size).filterMap fun i =>
        if i % threads = s then some (i, evalLine 1 lines[i]!) else none
  let results := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  let name := path.fileName.getD ""
  let mut cases := 0
  let mut failures : Array String := #[]
  let mut tally : List (String × Nat) := []
  let mut listed : Array String := #[]
  for (i, r) in results do
    match r with
    | .error e => failures := failures.push s!"{name}:{i + 1}: unreadable: {e}"
    | .ok none => pure ()
    | .ok (some o) =>
      cases := cases + 1
      tally := bump tally s!"{if o.failure.isSome then "mismatch" else "match"} {o.got.take 60}"
      let id := caseId lines[i]!
      if dosList.contains id then
        failures := failures.push s!"{name}:{i + 1} {id}: a denial-of-service case (dosList)"
      match scopeList.lookup id, o.failure with
      | some cls, some f => listed := listed.push s!"{cls} {name}:{i + 1} {id}: {f}"
      | some cls, none =>
        failures := failures.push
          s!"{name}:{i + 1} {id}: listed in scopeList ({cls}) but matches limbo"
      | none, some f => failures := failures.push s!"{name}:{i + 1} {id}: {f}"
      | none, none => pure ()
  let leftOut := (lines.toList.filter (·.startsWith "# left out: ")).map (·.drop 2 |>.toString)
  return ⟨cases, failures, tally, listed, leftOut⟩

/-- Whether a runner's first argument is an official vector directory, `vectors-official` or
`vectors-full`, which `officialMain` reads. -/
def handles : List String → Bool
  | d :: _ => [some "vectors-official", some "vectors-full"].contains (System.FilePath.mk d).normalize.fileName
  | [] => false

def officialMain (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "vectors-official"
  let expected := expectedCounts ((dir.normalize.fileName).getD "")
  let threads := ((← IO.getEnv "X509_VECTORS_THREADS").bind String.toNat?).getD 4 |>.max 1
  let entries ← if ← dir.isDir then dir.readDir else pure #[]
  let files := (entries.filter (·.path.extension == some "txt")).map (·.fileName) |>.qsort (· < ·)
  let mut ok := true
  let mut total := 0
  for f in files do
    let start ← IO.monoMsNow
    let r ← runFile (dir / f) threads
    total := total + r.cases
    let countOk := expected.lookup f == some (r.cases, r.listed.size)
    let pass := r.failures.isEmpty && countOk
    ok := ok && pass
    IO.println s!"{if pass then "PASS" else "FAIL"} {f}: {r.cases} cases, {r.failures.size} failures, {r.listed.size} scope mismatches, {(← IO.monoMsNow) - start} ms"
    for (key, n) in r.tally.toArray.qsort (fun a b => a.1 < b.1) do
      IO.println s!"    {key}: {n}"
    for l in r.leftOut do IO.println s!"    {l}"
    let classes := scopeList.foldl (fun cs (_, c) => if cs.contains c then cs else cs ++ [c]) []
    for c in classes do
      IO.println s!"    scope {c}: {(r.listed.filter (·.startsWith s!"{c} ")).size}"
    for m in r.listed.toList do IO.println s!"  scope {m}"
    for m in r.failures.toList do IO.println s!"  {m}"
    unless countOk do
      IO.println
        s!"  expected (cases, scope mismatches) {expected.lookup f}, got {(r.cases, r.listed.size)}"
  for (name, _) in expected do
    unless files.contains name do
      ok := false
      IO.println s!"FAIL {name}: missing from {dir}"
  IO.println s!"{files.size} files, {total} cases: {if ok && total > 0 then "PASS" else "FAIL"}"
  return if ok && total > 0 then 0 else 1

end X509Official
