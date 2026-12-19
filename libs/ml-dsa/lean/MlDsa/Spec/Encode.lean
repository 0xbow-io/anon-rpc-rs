import MlDsa.Spec.Conversion
import MlDsa.Spec.Rounding

/-!
# Encodings of polynomials, keys and signatures

FIPS 204 §7.1 (Algorithms 14 to 21) and §7.2 (Algorithms 22 to 28).

HintBitUnpack (Algorithm 21) reads an untrusted signature, and its rejections are how verification
refuses a malformed hint, so each one is transcribed as its own line and the hint vectors reach
each of them. It never indexes outside `y`: line 4 bounds every `y[ω + i]` by `ω`, so `Index`
never exceeds `ω` and every `y[Index]` it reads lies below position `ω`.
-/

namespace MlDsa.Spec

/-- FIPS 204 Algorithm 14 CoeffFromThreeBytes(b₀, b₁, b₂): an element of `{0, …, q − 1}` from
three bytes with the top bit of `b₂` cleared, or `⊥` (`none`). -/
def CoeffFromThreeBytes (b₀ b₁ b₂ : UInt8) : Option Zq :=
  let b₂' := if b₂.toNat > 127 then b₂.toNat - 128 else b₂.toNat
  let z := 2 ^ 16 * b₂' + 2 ^ 8 * b₁.toNat + b₀.toNat
  if h : z < q then some ⟨z, h⟩ else none

/-- FIPS 204 Algorithm 15 CoeffFromHalfByte(b), for `η ∈ {2, 4}`: an element of `{−η, …, η}` from
`b ∈ {0, …, 15}`, or `⊥` (`none`). -/
def CoeffFromHalfByte (η b : Nat) : Option Int :=
  if η = 2 ∧ b < 15 then some (2 - ((b % 5 : Nat) : Int))
  else if η = 4 ∧ b < 9 then some (4 - (b : Int))
  else none

/-- FIPS 204 Algorithm 16 SimpleBitPack(w, b): a polynomial with coefficients in `[0, b]` as
`32 · bitlen b` bytes. -/
def SimpleBitPack (w : IntPoly) (b : Nat) : Bytes := Id.run do
  let mut z : Bits := #[]
  for i in [0:256] do
    z := z ++ IntegerToBits w[i]!.toNat (bitlen b)
  return BitsToBytes z

/-- FIPS 204 Algorithm 17 BitPack(w, a, b): a polynomial with coefficients in `[−a, b]` as
`32 · bitlen(a + b)` bytes. -/
def BitPack (w : IntPoly) (a b : Nat) : Bytes := Id.run do
  let mut z : Bits := #[]
  for i in [0:256] do
    z := z ++ IntegerToBits ((b : Int) - w[i]!).toNat (bitlen (a + b))
  return BitsToBytes z

/-- FIPS 204 Algorithm 18 SimpleBitUnpack(v, b): the polynomial with coefficients in
`[0, 2^c − 1]`, `c = bitlen b`, encoded by `32 · bitlen b` bytes. -/
def SimpleBitUnpack (v : Bytes) (b : Nat) : IntPoly :=
  let c := bitlen b
  let z := BytesToBits v
  Vector.ofFn fun i => (BitsToInteger (z.extract (i.val * c) (i.val * c + c)) c : Int)

/-- FIPS 204 Algorithm 19 BitUnpack(v, a, b): the polynomial with coefficients in
`[b − 2^c + 1, b]`, `c = bitlen(a + b)`, encoded by `32 · bitlen(a + b)` bytes. -/
def BitUnpack (v : Bytes) (a b : Nat) : IntPoly :=
  let c := bitlen (a + b)
  let z := BytesToBits v
  Vector.ofFn fun i => (b : Int) - (BitsToInteger (z.extract (i.val * c) (i.val * c + c)) c : Int)

/-- FIPS 204 Algorithm 20 HintBitPack(h): a hint with at most `ω` ones as `ω + k` bytes. The
first `ω` bytes list the positions of the ones, and `y[ω + i]` is how many of them lie in
`h[0], …, h[i]`. -/
def HintBitPack (P : ParamSet) (h : Hint) : Bytes := Id.run do
  let mut y : Array UInt8 := Array.replicate (P.ω + P.k) 0
  let mut index := 0
  for i in [0:P.k] do
    for j in [0:256] do
      if h[i]![j]! then
        y := y.set! index (UInt8.ofNat j)
        index := index + 1
    y := y.set! (P.ω + i) (UInt8.ofNat index)
  return y.toList

/-- FIPS 204 Algorithm 21 HintBitUnpack(y): the hint encoded by `ω + k` bytes, or `⊥` (`none`) for
a malformed encoding. Line 7's while loop advances `Index` by one from its current value up to
`y[ω + i]`, so it is the for loop over that range below. Rejections:
- line 4: `y[ω + i]` is below `Index` (the counts decrease) or above `ω`;
- line 9: two positions within one polynomial are not strictly increasing;
- line 17: a byte after the last position among the first `ω` is nonzero. -/
def HintBitUnpack (P : ParamSet) (yBytes : Bytes) : Option Hint := Id.run do
  let y : Array Nat := (yBytes.map UInt8.toNat).toArray
  let mut h : Hint := Array.replicate P.k (Vector.replicate 256 false)
  let mut index := 0
  for i in [0:P.k] do
    if y[P.ω + i]! < index ∨ y[P.ω + i]! > P.ω then return none
    let first := index
    for idx in [index:y[P.ω + i]!] do
      if idx > first then
        if y[idx - 1]! ≥ y[idx]! then return none
      h := h.set! i (h[i]!.set! y[idx]! true)
      index := idx + 1
  for i in [index:P.ω] do
    if y[i]! ≠ 0 then return none
  return some h

/-- The number of bytes `32 · (bitlen(q − 1) − d)` of one packed `t₁` polynomial. -/
def t1Bytes : Nat := 32 * (bitlen (q - 1) - d)

/-- FIPS 204 Algorithm 22 pkEncode(ρ, 𝐭₁): `ρ` followed by each `t₁[i]` packed with
SimpleBitPack into `bitlen(q − 1) − d = 10` bits per coefficient. -/
def pkEncode (P : ParamSet) (ρ : Bytes) (t₁ : IntPolyVec) : Bytes := Id.run do
  let mut pk := ρ
  for i in [0:P.k] do
    pk := pk ++ SimpleBitPack t₁[i]! (2 ^ (bitlen (q - 1) - d) - 1)
  return pk

/-- FIPS 204 Algorithm 23 pkDecode(pk): `(ρ, 𝐭₁)`. SimpleBitUnpack's output is always in range
here, because `2^(bitlen(q − 1) − d) − 1 + 1` is a power of two. -/
def pkDecode (P : ParamSet) (pk : Bytes) : Bytes × IntPolyVec :=
  let ρ := slice pk 0 32
  let t₁ := (Array.range P.k).map fun i =>
    SimpleBitUnpack (slice pk (32 + i * t1Bytes) (32 + (i + 1) * t1Bytes))
      (2 ^ (bitlen (q - 1) - d) - 1)
  (ρ, t₁)

/-- FIPS 204 Algorithm 24 skEncode(ρ, K, tr, 𝐬₁, 𝐬₂, 𝐭₀). -/
def skEncode (P : ParamSet) (ρ K tr : Bytes) (s₁ s₂ t₀ : IntPolyVec) : Bytes := Id.run do
  let mut sk := ρ ++ K ++ tr
  for i in [0:P.ℓ] do
    sk := sk ++ BitPack s₁[i]! P.η P.η
  for i in [0:P.k] do
    sk := sk ++ BitPack s₂[i]! P.η P.η
  for i in [0:P.k] do
    sk := sk ++ BitPack t₀[i]! (2 ^ (d - 1) - 1) (2 ^ (d - 1))
  return sk

/-- FIPS 204 Algorithm 25 skDecode(sk): `(ρ, K, tr, 𝐬₁, 𝐬₂, 𝐭₀)`. A malformed `sk` can give
coefficients of `𝐬₁` and `𝐬₂` outside `[−η, η]` (lines 3 and 6), so FIPS 204 runs skDecode only
on trusted keys. -/
def skDecode (P : ParamSet) (sk : Bytes) :
    Bytes × Bytes × Bytes × IntPolyVec × IntPolyVec × IntPolyVec :=
  let sBytes := 32 * bitlen (2 * P.η)
  let ρ := slice sk 0 32
  let K := slice sk 32 64
  let tr := slice sk 64 128
  let yStart := 128
  let zStart := yStart + P.ℓ * sBytes
  let wStart := zStart + P.k * sBytes
  let s₁ := (Array.range P.ℓ).map fun i =>
    BitUnpack (slice sk (yStart + i * sBytes) (yStart + (i + 1) * sBytes)) P.η P.η
  let s₂ := (Array.range P.k).map fun i =>
    BitUnpack (slice sk (zStart + i * sBytes) (zStart + (i + 1) * sBytes)) P.η P.η
  let t₀ := (Array.range P.k).map fun i =>
    BitUnpack (slice sk (wStart + i * 32 * d) (wStart + (i + 1) * 32 * d))
      (2 ^ (d - 1) - 1) (2 ^ (d - 1))
  (ρ, K, tr, s₁, s₂, t₀)

/-- FIPS 204 Algorithm 26 sigEncode(c̃, 𝐳, 𝐡): `c̃`, each `z[i]` packed with BitPack, and the
hint packed with HintBitPack. -/
def sigEncode (P : ParamSet) (cTilde : Bytes) (z : IntPolyVec) (h : Hint) : Bytes := Id.run do
  let mut σ := cTilde
  for i in [0:P.ℓ] do
    σ := σ ++ BitPack z[i]! (P.γ₁ - 1) P.γ₁
  σ := σ ++ HintBitPack P h
  return σ

/-- FIPS 204 Algorithm 27 sigDecode(σ): `(c̃, 𝐳, 𝐡)`, where `𝐡` is `⊥` (`none`) when
HintBitUnpack rejects. BitUnpack's output is in `[−γ₁ + 1, γ₁]` because `γ₁` is a power of two
(line 3). -/
def sigDecode (P : ParamSet) (σ : Bytes) : Bytes × IntPolyVec × Option Hint :=
  let cLen := P.lam / 4
  let xBytes := 32 * (1 + bitlen (P.γ₁ - 1))
  let cTilde := slice σ 0 cLen
  let z := (Array.range P.ℓ).map fun i =>
    BitUnpack (slice σ (cLen + i * xBytes) (cLen + (i + 1) * xBytes)) (P.γ₁ - 1) P.γ₁
  let yStart := cLen + P.ℓ * xBytes
  let h := HintBitUnpack P (slice σ yStart (yStart + P.ω + P.k))
  (cTilde, z, h)

/-- FIPS 204 Algorithm 28 w1Encode(𝐰₁): each `w₁[i]`, with coefficients in
`[0, (q − 1)/(2γ₂) − 1]`, packed with SimpleBitPack. -/
def w1Encode (P : ParamSet) (w₁ : IntPolyVec) : Bytes := Id.run do
  let mut w := []
  for i in [0:P.k] do
    w := w ++ SimpleBitPack w₁[i]! ((q - 1) / (2 * P.γ₂) - 1)
  return w

end MlDsa.Spec
