import Tls.Vectors.Suites
import Tls.Vectors.Refusals
import Tls.Vectors.Tls12
import TlsOfficialVectors

/-!
# The trace and known-answer vector runner

`tls-vectors [vectors-dir [suite/file ...]]` (default `vectors`) evaluates every suite and exits
with status 1 when any check fails, a file is unreadable, a suite's directory holds a file the
runner does not expect or lacks one it does, a file's check count differs from the count recorded
here, or nothing runs. The counts are fixed in this file, not read from the vector files, so a
parser that silently drops steps fails the run. Naming files after the directory runs only those
files, in suite order; a resumed trace needs the trace whose ticket it uses named too.
`tls-vectors vectors-official` runs `TlsOfficialVectors` instead.
-/

open Tls.Spec
open Tls.Vectors

/-- A suite: a directory of vector files evaluated in order, each with its expected check count.
A trace file may resume from an earlier file's tickets. -/
structure TraceSuite where
  dir : String
  files : List (String × Nat)
  eval : List Line → List (ByteArray × ByteArray) → Eval (List (ByteArray × ByteArray)) :=
    evalTrace

/-- The generator's traces and their check counts, in the order it writes them: a resumed trace
follows the trace whose ticket it uses. A full hybrid handshake has 117 checks, a resumption 118
(no Certificate or CertificateVerify, and a PSK binder), and a HelloRetryRequest 126; a plain
group's handshake has 116, without the implicit-rejection step. -/
def generatedFiles : List (String × Nat) :=
  let hybrids := ["X25519MLKEM768", "SecP256r1MLKEM768", "SecP384r1MLKEM1024"]
  let suites := ["aes128gcm", "aes256gcm", "chacha20poly1305"]
  (hybrids.flatMap fun g =>
    (suites.flatMap fun s => [(s!"{g}-{s}.txt", 117), (s!"{g}-{s}-resumed.txt", 118)]) ++
      [(s!"{g}-hello-retry-request.txt", 126)]) ++
  [("x25519-chacha20poly1305.txt", 116), ("secp256r1-aes128gcm.txt", 116),
    ("secp384r1-aes256gcm.txt", 116)]

def suites : List TraceSuite :=
  [ { dir := "rfc8448"
      files := [("sec3-simple-1rtt.txt", 190), ("sec4-resumed-0rtt.txt", 214),
        ("sec5-hello-retry-request.txt", 178), ("sec6-client-authentication.txt", 172),
        ("sec7-compatibility-mode.txt", 171)] },
    { dir := "generated"
      files := generatedFiles },
    { dir := "refusals"
      files := [("codec.txt", 32), ("server-hello.txt", 24), ("record.txt", 36),
        ("key-share.txt", 37), ("key-schedule.txt", 14),
        ("state-machine.txt", 295)]
      eval := fun lines _ => do evalRefusals lines; pure [] },
    { dir := "tls12"
      files := [("key-schedule.txt", 36)]
      eval := fun lines _ => do evalTls12 lines; pure [] } ]

/-- The `.txt` files in a directory. -/
def txtFiles (dir : System.FilePath) : IO (List String) := do
  if !(← dir.isDir) then return []
  let entries ← dir.readDir
  let names := (entries.toList.filter (·.path.extension == some "txt")).map (·.fileName)
  return names.mergeSort (· ≤ ·)

/-- Runs one suite's files that `selected` admits; returns the number of failures (each failed
check, unreadable file, missing or unexpected file, or count mismatch) and of checks. -/
def runSuite (root : System.FilePath) (s : TraceSuite) (selected : String → Bool) :
    IO (Nat × Nat) := do
  let dir := root / s.dir
  let present ← txtFiles dir
  let expected := s.files.map (·.1)
  let mut failures := 0
  let mut total := 0
  for f in present do
    if selected f && !expected.contains f then
      IO.eprintln s!"{s.dir}/{f}: unexpected file"
      failures := failures + 1
  let mut psks : List (ByteArray × ByteArray) := []
  for (f, count) in s.files.filter (selected ·.1) do
    let path := dir / f
    if !(← path.pathExists) then
      IO.eprintln s!"{s.dir}/{f}: missing"
      failures := failures + 1
      continue
    let text ← IO.FS.readFile path
    match parseLines text with
    | .error e =>
      IO.eprintln s!"{s.dir}/{f}: {e}"
      failures := failures + 1
    | .ok lines =>
      match (s.eval lines psks).run #[] with
      | .error e =>
        IO.eprintln s!"{s.dir}/{f}: {e}"
        failures := failures + 1
      | .ok (out, checks) =>
        psks := psks ++ out
        total := total + checks.size
        let bad := checks.filter (!·.ok)
        for c in bad do
          IO.eprintln s!"{s.dir}/{f}: {c.name} failed\n  {c.detail}"
        failures := failures + bad.size
        IO.println s!"{s.dir}/{f}: {checks.size - bad.size} passed, {bad.size} failed"
        if checks.size ≠ count then
          IO.eprintln s!"{s.dir}/{f}: {checks.size} checks, expected {count}"
          failures := failures + 1
  return (failures, total)

def main (args : List String) : IO UInt32 := do
  if TlsOfficial.handles args then return (← TlsOfficial.officialMain args)
  let root : System.FilePath := args.headD "vectors"
  let only := args.drop 1
  let mut failures := 0
  let mut total := 0
  for s in suites do
    let selected (f : String) := only.isEmpty || only.contains s!"{s.dir}/{f}"
    let (bad, n) ← runSuite root s selected
    failures := failures + bad
    total := total + n
  if total = 0 then
    IO.eprintln "no checks ran"
    failures := failures + 1
  IO.println s!"{total} checks, {failures} failures"
  return if failures = 0 then 0 else 1
