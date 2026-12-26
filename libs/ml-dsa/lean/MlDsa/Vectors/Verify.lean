import MlDsa.Spec.External
import MlDsa.Vectors.Harness

/-!
# Verification vectors

NIST ACVP's ML-DSA sigVer internal projection (`vectors/acvp-sigver.txt`): ML-DSA.Verify_internal
on fifteen cases per parameter set, among them signatures with too many hints (HintBitUnpack's
rejections), a `z` too large, and a modified signature or message.

The lane's oracle cases (`vectors/oracle-verify-*.txt`): ML-DSA.Verify with contexts of 0 to 255
bytes, HashML-DSA.Verify with SHA-256, SHA-512 and SHAKE128, and refusals: another context or
message, a changed `c̃`, a 256-byte context (`⊥` for ML-DSA.Verify, `false` for HashML-DSA), each
malformed-hint class of Algorithm 21, `z` at `±(γ₁ − β)`, and wrong lengths (§3.6.2). The SHA-2
cases also carry the digest `PH(M)` that the oracle's SHA-2 computed, which each suite compares
with the SHA-2 library's specification before it checks the signature.

Each case also runs under `Bounds.profile`, ml-dsa-verify's Appendix C limits, which must give
the unbounded verdict. `boundsSuite` checks the limits against Table 3 and reaches each one.
-/

namespace MlDsa.Vectors

open MlDsa.Spec

/-- A verdict under some `Bounds`: `some v` for the unbounded specification's `v`, `⊥` and a loop
that never ends included, and `none` for a limit reached. -/
def verdictOf (x : Sampled Bool) : Option (Option Bool) :=
  match x.run with
  | some (.ok v) => some (some v)
  | some (.error _) => none
  | none => some none

/-- ACVP sigVer: Verify_internal(pk, message, signature) against `testPassed`, unbounded and
under `Bounds.profile`. -/
def acvpSigVerSuite (data : System.FilePath) : IO Bool := do
  let rs ← records (data / "acvp-sigver.txt")
  runSuite "ACVP sigVer (Verify_internal)" 45 rs fun r =>
    let P := paramSet r[1]!
    let want := r[2]! == "1"
    let (pk, M, σ) := (hex r[4]!, hex r[5]!, hex r[6]!)
    let profile := verdictOf (Verify_internalWith Bounds.profile P pk M σ)
    match Verify_internal P pk M σ with
    | some got =>
      if got != want then some s!"tcId {r[0]!} ({r[3]!}): got {got}"
      else if profile != some (some want) then some s!"tcId {r[0]!}: Bounds.profile gives {profile}"
      else none
    | none => some s!"tcId {r[0]!} ({r[3]!}): no result"

/-- The pre-hash a case names, `none` for ML-DSA. -/
def preHash (kind : String) : Option PreHash :=
  match kind with
  | "sha256" => some PreHash.SHA256
  | "sha512" => some PreHash.SHA512
  | "shake128" => some PreHash.SHAKE128
  | _ => none

/-- Whether `PH(M)` equals the digest a case carries (`-` when it carries none). -/
def digestMatches (PH : Option PreHash) (digest : String) (M : Bytes) : Bool :=
  match PH with
  | some PH => digest == "-" || PH.digest M == hex digest
  | none => digest == "-"

/-- The oracle's verification cases for one parameter set. -/
def oracleVerifySuite (data : System.FilePath) (set : String) : IO Bool := do
  let rs ← records (data / s!"oracle-verify-{set}.txt")
  let P := paramSet set
  let key := hex rs[0]![1]!
  runSuite s!"ML-DSA-{set} ML-DSA.Verify and HashML-DSA.Verify (oracle)" 25 (rs.extract 1) fun r =>
    let pk := if r[3]! == "=" then key else hex r[3]!
    let (M, ctx, σ) := (hex r[4]!, hex r[5]!, hex r[6]!)
    let PH := preHash r[1]!
    let got := match PH with
      | some PH => HashVerify P pk M σ ctx PH
      | none => Verify P pk M σ ctx
    let profile := verdictOf <| match PH with
      | some PH => HashVerifyWith Bounds.profile P pk M σ ctx PH
      | none => VerifyWith Bounds.profile P pk M σ ctx
    let want := match r[7]! with
      | "1" => some true
      | "0" => some false
      | _ => none
    if !digestMatches PH r[2]! M then some s!"case {r[0]!} {r[1]!}: digest"
    else if got != want then some s!"case {r[0]!} {r[8]!}: got {got}"
    else if profile != some want then some s!"case {r[0]!}: Bounds.profile gives {profile}"
    else none

/-- Appendix C's limits: `Bounds.profile` meets Table 3 and limits below it don't, and on the
oracle's first valid ML-DSA-44 case `Bounds.profile` accepts where a limit one draw short of what
every RejNTTPoly or SampleInBall needs gives `SamplingBound.reached`. -/
def boundsSuite (data : System.FilePath) : IO Bool := do
  let rs ← records (data / "oracle-verify-44.txt")
  let P := paramSet "44"
  let key := hex rs[0]![1]!
  let valid := (rs.extract 1).filter fun r => r[1]! == "pure" && r[3]! == "=" && r[7]! == "1"
  let r := valid[0]!
  let verdict (b : Bounds) := verdictOf (VerifyWith b P key (hex r[4]!) (hex r[6]!) (hex r[5]!))
  -- RejNTTPoly keeps at most one coefficient per three bytes and needs 256 of them, and
  -- SampleInBall reads eight sign bytes and then at least one byte for each of its τ draws.
  let cases : Array (String × Bool) := #[
    ("Bounds.profile meets Table 3", Bounds.profile.meetsTable3),
    ("893 bytes for RejNTTPoly fall short of Table 3", !(Bounds.mk (some 893) none).meetsTable3),
    ("220 bytes for SampleInBall fall short of Table 3", !(Bounds.mk none (some 220)).meetsTable3),
    ("Bounds.profile accepts the case", verdict Bounds.profile == some (some true)),
    ("255 candidates for RejNTTPoly reach the limit", verdict ⟨some (3 * 255), none⟩ == none),
    ("τ - 1 draws for SampleInBall reach the limit", verdict ⟨none, some (8 + P.τ - 1)⟩ == none)]
  runSuite "Appendix C limits (Bounds)" 6 cases fun (name, ok) => if ok then none else some name

end MlDsa.Vectors
