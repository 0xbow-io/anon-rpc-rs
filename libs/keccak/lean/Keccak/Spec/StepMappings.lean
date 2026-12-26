import Keccak.Spec.StateArray

/-!
# The step mappings θ, ρ, π, χ and ι (FIPS 202 section 3.2)

Coordinates `x` and `y` are `Fin 5`, whose arithmetic is already modulo 5, so `(x + 1) mod 5` in
the text is `x + 1` here.
-/

namespace Keccak.Spec

open StateArray (get ofFn)

/-- FIPS 202 Algorithm 1, θ(A). Step 1: `C[x, z] = A[x, 0, z] ⊕ A[x, 1, z] ⊕ … ⊕ A[x, 4, z]`.
Step 2: `D[x, z] = C[(x - 1) mod 5, z] ⊕ C[(x + 1) mod 5, (z - 1) mod w]`.
Step 3: `A'[x, y, z] = A[x, y, z] ⊕ D[x, z]`. -/
def theta {ℓ : Nat} (A : StateArray ℓ) : StateArray ℓ :=
  let C : Plane ℓ := Plane.ofFn fun x z =>
    get A x 0 z ^^ get A x 1 z ^^ get A x 2 z ^^ get A x 3 z ^^ get A x 4 z
  let D : Plane ℓ := Plane.ofFn fun x z => C.get (x - 1) z ^^ C.get (x + 1) (zSub z 1)
  ofFn fun x y z => get A x y z ^^ D.get x z

/-- The lanes and offsets FIPS 202 Algorithm 2 visits: step 2 sets `(x, y) = (1, 0)`, and for
`t` from 0 to 23 step 3a rotates lane `(x, y)` by `(t + 1)(t + 2)/2` and step 3b sets
`(x, y) = (y, (2x + 3y) mod 5)`. -/
def rhoSteps : List ((Fin 5 × Fin 5) × Nat) :=
  ((List.range 24).foldl
    (fun (acc : List ((Fin 5 × Fin 5) × Nat) × (Fin 5 × Fin 5)) t =>
      let (x, y) := acc.2
      (acc.1 ++ [((x, y), (t + 1) * (t + 2) / 2)], (y, 2 * x + 3 * y)))
    ([], (1, 0))).1

/-- The rotation offset of lane `(x, y)`, at index `5y + x`: the offset `rhoSteps` lists for the
lane, or 0 for lane `(0, 0)`, which FIPS 202 Algorithm 2 step 1 copies unrotated. -/
def rhoOffsets : Vector Nat 25 :=
  Vector.ofFn fun i =>
    match rhoSteps.lookup (⟨i.val % 5, by omega⟩, ⟨i.val / 5, by omega⟩) with
    | some offset => offset
    | none => 0

/-- `rhoOffsets` is FIPS 202 Table 2, the offsets Algorithm 2's step 3a computes, read
row by row from `y = 0` with `x` from 0 to 4. -/
theorem rhoOffsets_eq_table2 : rhoOffsets =
    #v[0, 1, 190, 28, 91,
      36, 300, 6, 55, 276,
      3, 10, 171, 153, 231,
      105, 45, 15, 21, 136,
      210, 66, 253, 120, 78] := by
  decide

/-- FIPS 202 Algorithm 2, ρ(A). Step 1 keeps lane `(0, 0)`: `A'[0, 0, z] = A[0, 0, z]`. Step 3a
sets `A'[x, y, z] = A[x, y, (z - (t + 1)(t + 2)/2) mod w]` for each lane `(x, y)` that
`rhoSteps` lists at step `t`. -/
def rho {ℓ : Nat} (A : StateArray ℓ) : StateArray ℓ :=
  ofFn fun x y z => get A x y (zSub z (rhoOffsets[5 * y.val + x.val]'(by omega)))

/-- FIPS 202 Algorithm 3, π(A): `A'[x, y, z] = A[(x + 3y) mod 5, x, z]`. -/
def pi {ℓ : Nat} (A : StateArray ℓ) : StateArray ℓ :=
  ofFn fun x y z => get A (x + 3 * y) x z

/-- FIPS 202 Algorithm 4, χ(A):
`A'[x, y, z] = A[x, y, z] ⊕ ((A[(x + 1) mod 5, y, z] ⊕ 1) · A[(x + 2) mod 5, y, z])`. -/
def chi {ℓ : Nat} (A : StateArray ℓ) : StateArray ℓ :=
  ofFn fun x y z => get A x y z ^^ ((get A (x + 1) y z ^^ true) && get A (x + 2) y z)

/-- FIPS 202 Algorithm 5, rc(t). Step 1 returns 1 when `t mod 255 = 0`. Otherwise step 2 sets
`R = 10000000` and step 3 repeats, for `i` from 1 to `t mod 255`: a. `R = 0 || R`;
b. `R[0] = R[0] ⊕ R[8]`; c. `R[4] = R[4] ⊕ R[8]`; d. `R[5] = R[5] ⊕ R[8]`;
e. `R[6] = R[6] ⊕ R[8]`; f. `R = Trunc_8(R)`. Step 4 returns `R[0]`. The rounds of
Keccak-p index `t` by the round index, which can be negative, so `t` is an integer and
`t mod 255` is the nonnegative residue. -/
def rc (t : Int) : Bool :=
  let n := (t % 255).toNat
  if n = 0 then true
  else
    let step (R : Vector Bool 8) : Vector Bool 8 :=
      let R : Vector Bool 9 := #v[false] ++ R |>.cast (by omega)
      let R := R.set 0 (R[0] ^^ R[8])
      let R := R.set 4 (R[4] ^^ R[8])
      let R := R.set 5 (R[5] ^^ R[8])
      let R := R.set 6 (R[6] ^^ R[8])
      Vector.ofFn fun (i : Fin 8) => R[i.val]
    let R := (List.range n).foldl (fun R _ => step R) #v[true, false, false, false, false, false, false, false]
    R[0]

/-- FIPS 202 Algorithm 6, ι(A, i_r). Step 2 sets `RC = 0^w`, step 3 sets
`RC[2^j - 1] = rc(j + 7 i_r)` for `j` from 0 to ℓ, and step 4 sets
`A'[0, 0, z] = A'[0, 0, z] ⊕ RC[z]`, leaving the other lanes as step 1 copied them. -/
def iota {ℓ : Nat} (A : StateArray ℓ) (ir : Int) : StateArray ℓ :=
  let RC : Fin (w ℓ) → Bool := fun z =>
    match (List.range (ℓ + 1)).find? (fun j => 2 ^ j - 1 = z.val) with
    | some j => rc (j + 7 * ir)
    | none => false
  ofFn fun x y z => if x = 0 ∧ y = 0 then get A x y z ^^ RC z else get A x y z

/-- The round of FIPS 202 section 3.3, `Rnd(A, i_r) = ι(χ(π(ρ(θ(A)))), i_r)`. -/
def rnd {ℓ : Nat} (A : StateArray ℓ) (ir : Int) : StateArray ℓ :=
  iota (chi (pi (rho (theta A)))) ir

end Keccak.Spec
