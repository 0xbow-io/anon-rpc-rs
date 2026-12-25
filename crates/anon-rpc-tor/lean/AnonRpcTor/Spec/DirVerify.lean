/-
When a client accepts a consensus, written from dir-spec (torspec `dir-spec/`):

- Signatures (§1.3 "Signing documents", §3.4.1 item `directory-signature`). A consensus ends
  with `directory-signature [Algorithm] identity signing-key-digest` items, each with a
  `SIGNATURE` object. The signature is RSA PKCS#1 v1.5 of the digest without the
  algorithmIdentifier, under the authority's signing key, of the document from the start of
  `network-status-version` through the space after `directory-signature`. The algorithm is `sha1`
  or `sha256`; an unrecognized one is ignored. "Only one signature from each authority should be
  counted", and a consensus is published when signed "by a majority of authorities"
  ("Publishing the signed consensus", `#publishing-signed-consensus`), where a majority is
  "more than half" (§3.8 "Computing a consensus from a set of votes"). `MajoritySigned` is that rule over the
  client's list of trusted authorities: a list of positions in it, more than half its length,
  each the first position of its identity, so that an authority listed twice is counted once,
  and each identity with a valid signature.
- Lifetime (§3.4.1 items `valid-after`, `valid-until`, `voting-delay`; §5.1 "Downloading
  network-status documents"). A consensus is live from `valid-after` to `valid-until`; clients
  may see it up to DistSeconds before `valid-after`. The crate widens the window by the clock
  skew tolerances of Arti's `DirTolerance` defaults, one day before and three days after
  (`PRE_VALID_TOLERANCE_S`, `POST_VALID_TOLERANCE_S`); the three days are longer than dir-spec
  §5.1's 24 hours of "reasonably live". Times are `i64` seconds, so the window's ends are
  clamped to `i64`, and a time past `i64::MAX` reads as `i64::MAX`.
-/
import Mathlib.Data.List.Basic

namespace AnonRpcTor.Spec.Dir

/-- The `i64` range. -/
def i64Min : Int := -2 ^ 63
def i64Max : Int := 2 ^ 63 - 1

/-- A time clamped to `i64`. -/
def clampI64 (x : Int) : Int := max i64Min (min i64Max x)

/-- One day before the window (`PRE_VALID_TOLERANCE_S`) and three after (`POST_VALID_TOLERANCE_S`). -/
def preTolerance : Int := 86400
def postTolerance : Int := 3 * 86400

/-- The first second the client accepts: DistSeconds and a day before `valid-after`. -/
def liveStart (validAfter distDelay : Int) : Int :=
  clampI64 (validAfter - distDelay - preTolerance)

/-- The last second the client accepts: three days after `valid-until`. -/
def liveEnd (validUntil : Int) : Int := clampI64 (validUntil + postTolerance)

/-- Where a time falls against a consensus's window. -/
inductive Lifetime where
  | notYetValid
  | expired
  | live
deriving DecidableEq

/-- The lifetime check: too early before `liveStart`, too late after `liveEnd`. -/
def lifetime (validAfter distDelay validUntil now : Int) : Lifetime :=
  let t := min now i64Max
  if t < liveStart validAfter distDelay then .notYetValid
  else if liveEnd validUntil < t then .expired
  else .live

/-- More than half of `n`. -/
def Majority (count n : Nat) : Prop := n < 2 * count

/-- More than half is at least `n / 2 + 1`, the count `verify_signatures_by` asks for. -/
theorem majority_iff (count n : Nat) : Majority count n ↔ n / 2 + 1 ≤ count := by
  unfold Majority; omega

/-- A position of `trusted` that is the first of its identity. -/
def FirstOf {α : Type} (trusted : List α) (i : Nat) : Prop :=
  ∃ h : i < trusted.length, ∀ j (hj : j < i), trusted[j] ≠ trusted[i]

/-- More than half of the trusted authorities signed, each counted once: distinct first positions
of their identities, each identity one `signedBy` holds for. -/
def MajoritySigned {α : Type} (trusted : List α) (signedBy : α → Prop) : Prop :=
  ∃ S : List Nat, S.Nodup ∧ Majority S.length trusted.length ∧
    ∀ i ∈ S, FirstOf trusted i ∧ ∃ h : i < trusted.length, signedBy trusted[i]

/-- First positions of distinct indices hold distinct identities. -/
theorem firstOf_ne {α : Type} (trusted : List α) (i j : Nat) (hi : FirstOf trusted i)
    (hj : FirstOf trusted j) (hne : i ≠ j) : trusted[i]'hi.1 ≠ trusted[j]'hj.1 := by
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact fun e => hj2 i h e
  · exact fun e => hi2 j h e.symm

/-! ## Authority key certificates

dir-spec creating-key-certificates.md, items `fingerprint`, `dir-key-published`,
`dir-key-expires`, `dir-key-crosscert` and `dir-key-certification`:

- `fingerprint` is SHA1(DER(KP_auth_id_rsa)).
- `dir-key-crosscert` is a signature by the signing key of the PKCS#1-padded
  SHA1(DER(KP_auth_id_rsa)), and implementations MUST verify it.
- `dir-key-certification` is the RSA signature of the document (netdoc §1.3) by the identity key.
- Implementations SHOULD reject certificates published too far in the future or expired, and MAY
  tolerate clock skew: the code tolerates `preTolerance` before `dir-key-published` and
  `postTolerance` after `dir-key-expires`, the same as the consensus.
-/

/-- The validity window of an authority certificate at `now`, both ends saturated to `i64`. -/
def certLifetime (published expires now : Int) : Lifetime :=
  let t := min now i64Max
  if t < clampI64 (published - preTolerance) then .notYetValid
  else if clampI64 (expires + postTolerance) < t then .expired
  else .live

end AnonRpcTor.Spec.Dir
