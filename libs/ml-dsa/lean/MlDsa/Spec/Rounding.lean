import MlDsa.Spec.Params

/-!
# High-order and low-order bits and hints

FIPS 204 §7.4, Algorithms 35 to 40. Each takes `r ∈ ℤ_q` and returns integers; §7.4 applies
them coefficient by coefficient to polynomials and vectors, which the `…Vec` forms below do.

The known pitfall here is Decompose's corner case: when `r⁺ − r₀ = q − 1`, the straightforward
rounding would give `r₁ = (q − 1)/(2γ₂)`, which Algorithm 36 lines 3 to 5 replace by `r₁ = 0` and
`r₀ − 1`. The rounding vectors cover every input around that boundary.
-/

namespace MlDsa.Spec

/-- FIPS 204 Algorithm 35 Power2Round(r): `(r₁, r₀)` with `r ≡ r₁·2^d + r₀ (mod q)`. -/
def Power2Round (r : Zq) : Int × Int :=
  let rPlus : Int := modNat r.val q
  let r₀ := modPM rPlus (2 ^ d)
  ((rPlus - r₀) / (2 ^ d : Nat), r₀)

/-- FIPS 204 Algorithm 36 Decompose(r): `(r₁, r₀)` with `r ≡ r₁(2γ₂) + r₀ (mod q)`. The division
in line 6 is exact, because `r⁺ − r₀ ≡ 0 (mod 2γ₂)` by line 2. -/
def Decompose (γ₂ : Nat) (r : Zq) : Int × Int :=
  let rPlus : Int := modNat r.val q
  let r₀ := modPM rPlus (2 * γ₂)
  if rPlus - r₀ = (q : Int) - 1 then
    (0, r₀ - 1)
  else
    ((rPlus - r₀) / (2 * γ₂ : Nat), r₀)

/-- FIPS 204 Algorithm 37 HighBits(r): `r₁` from Decompose(r). -/
def HighBits (γ₂ : Nat) (r : Zq) : Int := (Decompose γ₂ r).1

/-- FIPS 204 Algorithm 38 LowBits(r): `r₀` from Decompose(r). -/
def LowBits (γ₂ : Nat) (r : Zq) : Int := (Decompose γ₂ r).2

/-- FIPS 204 Algorithm 39 MakeHint(z, r): whether adding `z` to `r` changes the high bits of
`r`. -/
def MakeHint (γ₂ : Nat) (z r : Zq) : Bool :=
  let r₁ := HighBits γ₂ r
  let v₁ := HighBits γ₂ (r + z)
  r₁ != v₁

/-- FIPS 204 Algorithm 40 UseHint(h, r): the high bits of `r` adjusted by the hint `h`, in
`[0, (q − 1)/(2γ₂) − 1]`. -/
def UseHint (γ₂ : Nat) (h : Bool) (r : Zq) : Int :=
  let m : Nat := (q - 1) / (2 * γ₂)
  let (r₁, r₀) := Decompose γ₂ r
  if h && r₀ > 0 then (r₁ + 1) % m
  else if h && r₀ ≤ 0 then (r₁ - 1) % m
  else r₁

/-- FIPS 204 §7.4: Power2Round on a vector, coefficient by coefficient: `(𝐫₁, 𝐫₀)`. -/
def Power2RoundVec (r : PolyVec) : IntPolyVec × IntPolyVec :=
  (r.map fun p => p.map fun x => (Power2Round x).1,
   r.map fun p => p.map fun x => (Power2Round x).2)

/-- FIPS 204 §7.4: HighBits on a vector, coefficient by coefficient. -/
def HighBitsVec (γ₂ : Nat) (r : PolyVec) : IntPolyVec := r.map fun p => p.map (HighBits γ₂)

/-- FIPS 204 §7.4: LowBits on a vector, coefficient by coefficient. -/
def LowBitsVec (γ₂ : Nat) (r : PolyVec) : IntPolyVec := r.map fun p => p.map (LowBits γ₂)

/-- A hint: a vector of `k` polynomials with binary coefficients, element of `R₂ᵏ`. -/
abbrev Hint := Array (Vector Bool 256)

/-- FIPS 204 §7.4: MakeHint on vectors, coefficient by coefficient. -/
def MakeHintVec (γ₂ : Nat) (z r : PolyVec) : Hint :=
  (z.zip r).map fun (zp, rp) => Vector.zipWith (MakeHint γ₂) zp rp

/-- FIPS 204 §7.4: UseHint on vectors, coefficient by coefficient. -/
def UseHintVec (γ₂ : Nat) (h : Hint) (r : PolyVec) : IntPolyVec :=
  (h.zip r).map fun (hp, rp) => Vector.zipWith (UseHint γ₂) hp rp

/-- The number of `1`s in a hint, as Algorithm 7 line 28 counts them. -/
def Hint.ones (h : Hint) : Nat := h.foldl (fun n p => n + (p.toArray.filter id).size) 0

end MlDsa.Spec
