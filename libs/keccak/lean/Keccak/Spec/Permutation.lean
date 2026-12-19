import Keccak.Spec.StepMappings

/-!
# Keccak-p and Keccak-f (FIPS 202 sections 3.3 and 3.4)
-/

namespace Keccak.Spec

/-- FIPS 202 Algorithm 7, `KECCAK-p[b, n_r](S)` with `b = 25·2^ℓ`. Step 1 converts `S` to the
state array, which is the identity here (section 3.1.2). Step 2 applies
`A = Rnd(A, i_r)` for `i_r` from `12 + 2ℓ - n_r` to `12 + 2ℓ - 1`, an integer range that starts
below zero when `n_r > 12 + 2ℓ`. Step 3 converts back (section 3.1.3), again the identity, and
step 4 returns the string. -/
def keccakP (ℓ nr : Nat) (S : StateArray ℓ) : StateArray ℓ :=
  (List.range nr).foldl (fun A (k : Nat) => rnd A ((12 + 2 * ℓ : Int) - nr + k)) S

/-- `KECCAK-f[b] = KECCAK-p[b, 12 + 2ℓ]` (FIPS 202 section 3.4). -/
def keccakF (ℓ : Nat) (S : StateArray ℓ) : StateArray ℓ :=
  keccakP ℓ (12 + 2 * ℓ) S

/-- `KECCAK-p[1600, 24]`, the permutation of every SHA-3 function (FIPS 202 section 5.2). -/
def keccakP1600 (S : StateArray 6) : StateArray 6 :=
  keccakP 6 24 S

end Keccak.Spec
