import MlDsa.Vectors.Primitives
import MlDsa.Vectors.Verify
import MlDsa.Vectors.KeyGenSign
import MlDsaOfficialVectors

open MlDsa.Vectors

/-- Runs every suite, or those whose name contains one of the arguments after the first. The
first argument, if any, is the vector directory; the default is `vectors`, relative to this
package. A first argument of `vectors-full` runs `MlDsaOfficialVectors` instead. -/
def main (args : List String) : IO UInt32 := do
  if MlDsaOfficial.handles args then return (← MlDsaOfficial.officialMain args)
  let data : System.FilePath := args.headD "vectors"
  let only := args.drop 1
  let suites : List (String × (System.FilePath → IO Bool)) := [
    ("zetas", zetasSuite), ("rounding", roundingSuite), ("exhaustive", exhaustiveSuite),
    ("hint", hintSuite), ("acvp-sigver", acvpSigVerSuite), ("bounds", boundsSuite),
    ("oracle-verify-44", (oracleVerifySuite · "44")),
    ("oracle-verify-65", (oracleVerifySuite · "65")),
    ("oracle-verify-87", (oracleVerifySuite · "87")), ("rfc9881", rfc9881Suite),
    ("acvp-keygen-a", acvpKeyGenSuite "acvp-keygen-a.txt"),
    ("acvp-keygen-b", acvpKeyGenSuite "acvp-keygen-b.txt")] ++
    ["44", "65", "87"].flatMap fun set => [
      (s!"acvp-siggen-{set}", acvpSigGenSuite set), (s!"oracle-sign-{set}", oracleSignSuite set),
      (s!"libcrux-pure-{set}", libcruxSuite false set 100),
      (s!"libcrux-prehash-{set}", libcruxSuite true set 100)]
  let mut ok := true
  for (name, suite) in suites do
    if only.isEmpty || only.any (name.startsWith ·) then
      ok := (← suite data) && ok
  if ok then
    IO.println "all suites passed"
    return 0
  else
    IO.println "FAILED"
    return 1
