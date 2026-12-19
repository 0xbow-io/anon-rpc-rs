/-
Evaluates the key schedule on NIST ACVP-Server's TLS 1.3 KDF set (TLS-v1.3-KDF-RFC9846), as
`vectors-official/official.py` writes it, and exits nonzero on any mismatch or unreadable line,
or when the file holds a number of cases other than `expected`. `tls-vectors` runs
`officialMain` when its first argument is `vectors-official`.

Each `kdf13` line runs section 7.1's full `schedule` with ACVP's random strings as the handshake
messages and compares the eight secrets ACVP lists. ACVP's DHE mode has no PSK and its PSK mode
no (EC)DHE value; both are passed as absent, so the specification's 0-value rule supplies them.
The suites under `vectors/` are separate and unchanged.
-/
import Tls.Vectors.Common

open Tls.Spec Tls.Vectors

namespace TlsOfficial

/-- The vector file and the number of cases it holds. -/
def expected : List (String × Nat) := [("acvp-tls13-kdf.txt", 250)]

/-- One `kdf13` line's check: `none` when it passes, otherwise what differs. -/
def evalKdf13 (fs : Fields) : Except String (Option String) := do
  let H ← match ← fs.str "hash" with
    | "sha256" => pure Sha2.Spec.HashFunction.sha256
    | "sha384" => pure Sha2.Spec.HashFunction.sha384
    | h => throw s!"unknown hash '{h}'"
  let (usePsk, useDhe) ← match ← fs.str "mode" with
    | "DHE" => pure (false, true)
    | "PSK" => pure (true, false)
    | "PSK-DHE" => pure (true, true)
    | m => throw s!"unknown mode '{m}'"
  let psk ← fs.hex "psk"
  let dhe ← fs.hex "dhe"
  let (ch, sh, sf, cf) := (← fs.hex "ch", ← fs.hex "sh", ← fs.hex "sf", ← fs.hex "cf")
  let input : ScheduleInput :=
    { hash := H, psk := if usePsk then some psk else none, pskKind := .external,
      ecdhe := if useDhe then some dhe else none, clientHello := [ch],
      toServerHello := [ch, sh], toServerFinished := [ch, sh, sf],
      toClientFinished := [ch, sh, sf, cf] }
  match schedule input with
  | none => return some "the schedule has no result"
  | some s =>
    let pairs := [("cet", s.clientEarlyTraffic), ("eem", s.earlyExporterMaster),
      ("chts", s.clientHandshakeTraffic), ("shts", s.serverHandshakeTraffic),
      ("cats", s.clientApplicationTraffic0), ("sats", s.serverApplicationTraffic0),
      ("ems", s.exporterMaster), ("rms", s.resumptionMaster)]
    let mut differ := #[]
    for (k, got) in pairs do
      if got.data != (← fs.hex k).data then differ := differ.push k
    return if differ.isEmpty then none else some s!"{differ.toList} differ"

/-- Whether a runner's first argument is an official vector directory, `vectors-official` or
`vectors-full`, which `officialMain` reads. -/
def handles : List String → Bool
  | d :: _ => [some "vectors-official", some "vectors-full"].contains (System.FilePath.mk d).normalize.fileName
  | [] => false

def officialMain (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "vectors-official"
  let entries ← if ← dir.isDir then dir.readDir else pure #[]
  let files := (entries.filter (·.path.extension == some "txt")).map (·.fileName) |>.qsort (· < ·)
  let mut ok := true
  let mut total := 0
  for f in files do
    let parsed := parseLines (← IO.FS.readFile (dir / f))
    let lines := match parsed with
      | .ok ls => ls
      | .error _ => []
    let mut failures := #[]
    if let .error e := parsed then failures := failures.push s!"{f}: unreadable: {e}"
    for l in lines do
      let r := if l.action == "kdf13" then evalKdf13 l.fields else .error s!"unknown action"
      match r with
      | .ok none => pure ()
      | .ok (some m) => failures := failures.push s!"{f}:{l.number}: {m}"
      | .error e => failures := failures.push s!"{f}:{l.number}: unreadable: {e}"
    total := total + lines.length
    let countOk := expected.lookup f == some lines.length
    let pass := failures.isEmpty && countOk
    ok := ok && pass
    IO.println s!"{if pass then "PASS" else "FAIL"} {f}: {lines.length} cases, {failures.size} failures"
    for m in failures.toList.take 20 do IO.println s!"  {m}"
    unless countOk do IO.println s!"  expected {expected.lookup f} cases"
  for (name, _) in expected do
    unless files.contains name do
      ok := false
      IO.println s!"FAIL {name}: missing from {dir}"
  IO.println s!"{files.size} files, {total} cases: {if ok && total > 0 then "PASS" else "FAIL"}"
  return if ok && total > 0 then 0 else 1

end TlsOfficial
