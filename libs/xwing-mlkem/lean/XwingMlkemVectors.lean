import XwingMlkem.Vectors.Ntt
import XwingMlkem.Vectors.X25519
import XwingMlkem.Vectors.MlKem
import XwingMlkem.Vectors.Hybrid
import XwingMlkemOfficialVectors

open XwingMlkem.Vectors XwingMlkem.Spec.MlKem

/-- The suites in groups, in the order they run. The ML-KEM suites read `mlkemData`, the ml-kem
crate's vectors; the others read `data`, the xwing-mlkem crate's. -/
def groups (data mlkemData : System.FilePath) : List (String × IO Bool) :=
  let all (suites : List (IO Bool)) : IO Bool := do
    let mut ok := true
    for suite in suites do
      ok := (← suite) && ok
    return ok
  let acvp (P : ParamSet) := all [acvpKeyGen mlkemData P, acvpEncaps mlkemData P,
    acvpDecaps mlkemData P, acvpKeyChecks mlkemData P]
  let wycheproof (P : ParamSet) (mlkemTest encapsTest : Nat) := all [wycheproofKeyGen mlkemData P,
    wycheproofDecaps mlkemData P mlkemTest, wycheproofEncaps mlkemData P encapsTest,
    wycheproofSemiExpanded mlkemData P]
  [("ntt", nttSuite), ("x25519", x25519Suite data),
    ("mlkem768-acvp", acvp MLKEM768), ("mlkem768-wycheproof", wycheproof MLKEM768 201 265),
    ("mlkem1024-acvp", acvp MLKEM1024), ("mlkem1024-wycheproof", wycheproof MLKEM1024 202 269),
    ("xwing", xwingSuite data), ("hybrid-x25519", hybridX25519Suite data),
    ("hybrid-p384", hybridP384Suite data), ("rfc7748-million", x25519MillionSuite)]

/-- Runs every suite. The first argument, if any, is the directory that holds the ml-kem and
xwing-mlkem crates; the default is `../crates`, relative to this package. The suites read each
crate's `tests/data` under it. Further arguments select the groups in `groups`
whose names start with one of them, and a selection that matches no group fails. A first
argument of `vectors-official` or `vectors-full` runs `XwingMlkemOfficialVectors` instead. -/
def main (args : List String) : IO UInt32 := do
  if XwingMlkemOfficial.handles args then return (← XwingMlkemOfficial.officialMain args)
  let crates : System.FilePath := args.headD "../crates"
  let data := crates / "xwing-mlkem" / "tests" / "data"
  let mlkemData := crates / "ml-kem" / "tests" / "data"
  let only := args.drop 1
  let selected := (groups data mlkemData).filter fun (name, _) => only.isEmpty || only.any (name.startsWith ·)
  let mut ok := !selected.isEmpty
  for (name, run) in selected do
    let began ← IO.monoMsNow
    ok := (← run) && ok
    IO.println s!"group {name}: {(← IO.monoMsNow) - began} ms"
  if ok then
    IO.println "all suites passed"
    return 0
  else
    IO.println "FAILED"
    return 1
