/-
Evaluates the ML-KEM and X-Wing specifications on NIST's ACVP-Server sets and Wycheproof's
ML-KEM-512 files, as `vectors-official/official.py` writes them, and exits nonzero on any
mismatch or unreadable line, or when a file holds a different number of cases than
`expectedCounts` lists for its directory. `xwing-mlkem-vectors` runs `officialMain` when its
first argument is `vectors-official` or `vectors-full` (which git ignores; `official.py --full`
writes it). Each line is one case; `official.py`'s docstring gives the line kinds, each source and
the verdict rules. The groups on the crates' `tests/data` are separate and unchanged.
-/
import XwingMlkem.Spec.XWing
import XwingMlkem.Vectors.Harness

open XwingMlkem.Spec XwingMlkem.Spec.MlKem XwingMlkem.Vectors

namespace XwingMlkemOfficial

/-- Each vector file of a directory and the number of cases it holds. -/
def expectedCounts : String → List (String × Nat)
  | "vectors-full" =>
    [("acvp-mlkem-encapdecap-tr1-1.txt", 132), ("acvp-mlkem-encapdecap-tr1-2.txt", 71),
     ("acvp-mlkem-encapdecap.txt", 115), ("acvp-mlkem-keygen.txt", 53), ("acvp-xwing.txt", 12),
     ("wycheproof-mlkem-512-1.txt", 241), ("wycheproof-mlkem-512-2.txt", 292)]
  | _ =>
    [("acvp-mlkem-encapdecap-tr1.txt", 58), ("acvp-mlkem-encapdecap.txt", 50),
     ("acvp-mlkem-keygen.txt", 22), ("acvp-xwing.txt", 43), ("wycheproof-mlkem-512.txt", 37)]

/-- A parameter set by its name. -/
def setOf? : String → Option ParamSet
  | "512" => some MLKEM512
  | "768" => some MLKEM768
  | "1024" => some MLKEM1024
  | _ => none

/-- `valid` is `true`, `invalid` is `false`. -/
def resultOf? : String → Option Bool
  | "valid" => some true
  | "invalid" => some false
  | _ => none

/-- Whether a line has `n` fields; the message when it has another number. -/
def arity (r : Array String) (n : Nat) : Option String :=
  if r.size == n then none else some s!"{r.size} fields, expected {n}"

/-- An ML-KEM line's check: `none` when it passes, otherwise what differs. -/
def evalMlKem (P : ParamSet) (r : Array String) : Option String :=
  match r[0]! with
  | "keygen" => (arity r 7).orElse fun _ =>
    if KeyGen_internal P (hex r[3]!) (hex r[4]!) == some (hex r[5]!, hex r[6]!) then none
    else some "keys differ"
  | "encaps" => (arity r 8).orElse fun _ =>
    match resultOf? r[7]!, Encaps P (hex r[3]!) (hex r[4]!) with
    | some true, got =>
      if got == some (hex r[6]!, hex r[5]!) then none
      else some s!"{if got.isSome then "(K, c) differ" else "ek refused"}"
    | some false, got => if got.isNone then none else some "expected the key check to refuse ek"
    | none, _ => some s!"unknown result {r[7]!}"
  | "decaps" => (arity r 7).orElse fun _ =>
    match resultOf? r[6]!, Decaps P (hex r[3]!) (hex r[4]!) with
    | some true, got =>
      if got == some (hex r[5]!) then none
      else some s!"{if got.isSome then "K differs" else "input refused"}"
    | some false, got => if got.isNone then none else some "expected the input checks to refuse"
    | none, _ => some s!"unknown result {r[6]!}"
  | "decaps-seed" => (arity r 9).orElse fun _ =>
    if KeyGen_internal P (hex r[3]!) (hex r[4]!) != some (hex r[5]!, hex r[6]!) then
      some "keys from the seed differ"
    else
      let got := Decaps P (hex r[6]!) (hex r[7]!)
      if got == some (hex r[8]!) then none
      else some s!"{if got.isSome then "K differs" else "input refused"}"
  | "mlkem" => (arity r 8).orElse fun _ =>
    let seed := hex r[3]!
    let keys := if seed.length == 64 then KeyGen_internal P (slice seed 0 32) (slice seed 32 64)
      else none
    match resultOf? r[7]!, keys with
    | none, _ => some s!"unknown result {r[7]!}"
    | some want, none => if want then some "no keys from the seed" else none
    | some want, some (ek, dk) =>
      if r[4]! != "-" && ek != hex r[4]! then some "ek differs"
      else match Decaps P dk (hex r[5]!) with
        | some K =>
          if !want then some "expected the input checks to refuse"
          else if K == hex r[6]! then none else some "K differs"
        | none => if want then some "input refused" else none
  | "ekcheck" => (arity r 5).orElse fun _ =>
    match resultOf? r[4]! with
    | some want => if encapsKeyCheck P (hex r[3]!) == want then none
      else some s!"expected {r[4]!}"
    | none => some s!"unknown result {r[4]!}"
  | "dkcheck" => (arity r 5).orElse fun _ =>
    match resultOf? r[4]! with
    | some want => if decapsKeyCheck P (hex r[3]!) == want then none
      else some s!"expected {r[4]!}"
    | none => some s!"unknown result {r[4]!}"
  | k => some s!"unknown kind {k}"

/-- An X-Wing line's check: `none` when it passes, otherwise what differs. -/
def evalXWing (r : Array String) : Option String :=
  match r[0]! with
  | "xwing-keygen" => (arity r 4).orElse fun _ =>
    let sk := hex r[2]!
    if XWing.GenerateKeyPairDerand sk == some (sk, hex r[3]!) then none else some "keys differ"
  | "xwing-encaps" => (arity r 7).orElse fun _ =>
    let (sk, pk, ct, ss) := (hex r[2]!, hex r[3]!, hex r[5]!, hex r[6]!)
    if XWing.EncapsulateDerand pk (hex r[4]!) != some (ss, ct) then some "(ss, ct) differ"
    else if XWing.Decapsulate ct sk != some ss then some "decapsulation differs"
    else none
  | "xwing-decaps" => (arity r 5).orElse fun _ =>
    if XWing.Decapsulate (hex r[3]!) (hex r[2]!) == some (hex r[4]!) then none
    else some "shared secret differs"
  | k => some s!"unknown kind {k}"

/-- One line's check, with the case named in the message. -/
def evalLine (r : Array String) : Option String :=
  if r[0]!.startsWith "xwing-" then (evalXWing r).map (s!"{r[0]!} {r[1]!}: " ++ ·)
  else match setOf? r[1]! with
    | some P => (evalMlKem P r).map (s!"{r[0]!} ML-KEM-{r[1]!} {r[2]!}: " ++ ·)
    | none => some s!"{r[0]!}: unknown parameter set {r[1]!}"

/-- One file: `(cases, failure messages)`. Lines run on `n` dedicated tasks, round-robin. -/
def runFile (path : System.FilePath) (n : Nat) : IO (Nat × Array String) := do
  let rs := (← records path).toArray
  let shards := (List.range n).map fun s =>
    Task.spawn (prio := .dedicated) fun _ =>
      (List.range rs.size).filterMap fun i =>
        if i % n = s then (evalLine rs[i]!).map (i, ·) else none
  let failures := (shards.map Task.get).flatten.toArray.qsort (fun a b => a.1 < b.1)
  let name := path.fileName.getD ""
  return (rs.size, failures.map fun (i, m) => s!"{name} case {i + 1}: {m}")

/-- Whether a runner's first argument is an official vector directory, `vectors-official` or
`vectors-full`, which `officialMain` reads. -/
def handles : List String → Bool
  | d :: _ => [some "vectors-official", some "vectors-full"].contains (System.FilePath.mk d).normalize.fileName
  | [] => false

def officialMain (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "vectors-official"
  let expected := expectedCounts ((dir.normalize.fileName).getD "")
  let n := ((← IO.getEnv "XWING_MLKEM_VECTORS_THREADS").bind String.toNat?).getD 4 |>.max 1
  let entries ← if ← dir.isDir then dir.readDir else pure #[]
  let files := (entries.filter (·.path.extension == some "txt")).map (·.fileName) |>.qsort (· < ·)
  let mut ok := true
  let mut total := 0
  for f in files do
    let start ← IO.monoMsNow
    let (cases, failures) ← runFile (dir / f) n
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

end XwingMlkemOfficial
