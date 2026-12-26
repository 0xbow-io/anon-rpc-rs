import Keccak.Lanes

/-!
# The sponge construction, pad10*1 and KECCAK[c] (FIPS 202 sections 4 and 5)

`Keccak.Lanes` is imported, not only `Keccak.Spec.Permutation`, because the compiler applies a
`@[csimp]` lemma only to code compiled after it: with the lemmas in scope here, `keccakC` and
every function above it compile to the lane-level permutation, while their definitions and
proofs keep `keccakP1600`.
-/

namespace Keccak.Spec

open Bits (zeros trunc)

/-- Steps 8 to 10 of FIPS 202 Algorithm 8: step 8 sets `Z = Z || Trunc_r(S)`, step 9 returns
`Trunc_d(Z)` once `d ≤ |Z|`, and step 10 sets `S = f(S)` and goes back to step 8. Each pass adds
`r ≥ 1` bits to `Z`, so `fuel = d + 1` passes always reach step 9's return; the `fuel = 0` case
is reached only for `r = 0`, which the standard excludes. -/
def squeeze {bw : Nat} (f : Vector Bool bw → Vector Bool bw) (r d : Nat) :
    (fuel : Nat) → (S : Vector Bool bw) → (Z : Bits) → Bits
  | 0, _, Z => trunc d Z
  | fuel + 1, S, Z =>
    let Z := Z ++ trunc r S.toArray
    if d ≤ Z.size then trunc d Z else squeeze f r d fuel (f S) Z

/-- FIPS 202 Algorithm 8, `SPONGE[f, pad, r](N, d)` for a permutation `f` on strings of
`b = bw` bits and a rate `0 < r < b`.
Step 1: `P = N || pad(r, len(N))`. Step 2: `n = len(P)/r`. Step 3: `c = b - r`.
Step 4: `P_0, …, P_{n-1}` are the `r`-bit pieces of `P`. Step 5: `S = 0^b`.
Step 6: for `i` from 0 to `n - 1`, `S = f(S ⊕ (P_i || 0^c))`. Step 7: `Z` is the empty string.
Steps 8 to 10 are `squeeze`. -/
def sponge {bw : Nat} (f : Vector Bool bw → Vector Bool bw) (pad : Nat → Nat → Bits) (r : Nat)
    (N : Bits) (d : Nat) : Bits :=
  let P := N ++ pad r N.size
  let n := P.size / r
  let c := bw - r
  let block (i : Nat) : Bits := P.extract (i * r) ((i + 1) * r)
  let S : Vector Bool bw := Vector.replicate bw false
  let S := (List.range n).foldl
    (fun S i =>
      let Pi := block i ++ zeros c
      f (Vector.ofFn fun k => S[k] ^^ Pi.getD k.val false))
    S
  squeeze f r d (d + 1) S #[]

/-- FIPS 202 Algorithm 9, `pad10*1(x, m)`. Step 1: `j = (-m - 2) mod x`.
Step 2: return `P = 1 || 0^j || 1`. -/
def pad101 (x m : Nat) : Bits :=
  let j := ((-(m : Int) - 2) % (x : Int)).toNat
  #[true] ++ zeros j ++ #[true]

/-- `KECCAK[c](N, d) = SPONGE[KECCAK-p[1600, 24], pad10*1, 1600 - c](N, d)`
(FIPS 202 section 5.2). -/
def keccakC (c : Nat) (N : Bits) (d : Nat) : Bits :=
  sponge (bw := b 6) keccakP1600 pad101 (1600 - c) N d

end Keccak.Spec
