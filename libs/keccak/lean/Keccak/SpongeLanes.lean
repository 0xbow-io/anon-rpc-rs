import Keccak.Spec.Sponge

/-!
# KECCAK[c] on 64-bit lanes, and faster `h2b` and `b2h`

`keccakCL` absorbs and squeezes on the 25 lanes of `Keccak.Lanes`, so the state stays in lanes
from the first block to the last and no permutation call converts it to bits and back.
`keccakC_eq_keccakCL` proves it equal to `keccakC` for every capacity, message and output length.
`h2bFast` and `b2hFast` convert between bytes and bits with a loop instead of `Array.ofFn`, and
`h2b_eq_h2bFast` and `b2h_eq_b2hFast` prove them equal to `h2b` and `b2h`.

`@[csimp]` makes each the compiled form of the spec function. The compiler applies a `@[csimp]`
lemma only to code compiled after it, so `Keccak.Spec.Sha3` and `Keccak.Spec.Keccak256`, the first
callers of these functions, import this module, and `Keccak.Spec.Bytes` and
`Keccak.Spec.Sp800185` import it through `Keccak.Spec.Sha3`.
-/

namespace Keccak.Lanes

open Keccak.Spec
open Bits (zeros trunc)

/-! ## Bits into lanes and back -/

/-- The lane whose bit `z < n` is bit `base + z` of `P` when `z < lim`, and 0 otherwise. -/
def pack (P : Bits) (base lim : Nat) : (n : Nat) → UInt64
  | 0 => 0
  | n + 1 =>
    pack P base lim n ||| (if n < lim && P.getD (base + n) false then 1 <<< n.toUInt64 else 0)

theorem bit_pack (P : Bits) (base lim : Nat) (n : Nat) (hn : n ≤ 64) (z : Nat) :
    bit (pack P base lim n) z =
      (decide (z < n) && decide (z < lim) && P.getD (base + z) false) := by
  induction n with
  | zero => simp [pack, bit_zero]
  | succ n ih =>
    rw [pack, bit_or, ih (by omega)]
    by_cases hz : z = n
    · subst hz
      by_cases h1 : z < lim <;> cases h2 : P.getD (base + z) false <;>
        simp [h1, bit_zero, bit_one_shiftLeft (show z < 64 by omega)]
    · have hb : bit (if n < lim && P.getD (base + n) false then 1 <<< n.toUInt64 else 0) z =
          false := by
        split
        · rw [bit_one_shiftLeft (by omega)]; simp [hz]
        · exact bit_zero z
      rw [hb, Bool.or_false]
      by_cases h3 : z < n
      · simp [h3, show z < n + 1 by omega]
      · simp [h3, show ¬z < n + 1 by omega]

/-- `acc` followed by `f i, f (i + 1), …, f (i + fuel - 1)`. The compiled conversions use this loop
in place of `Array.ofFn`, which costs about three times as much per bit. -/
@[specialize] def pushFn (f : Nat → Bool) : (fuel i : Nat) → Bits → Bits
  | 0, _, acc => acc
  | fuel + 1, i, acc => pushFn f fuel (i + 1) (acc.push (f i))

theorem pushFn_eq (f : Nat → Bool) (fuel i : Nat) (acc : Bits) :
    pushFn f fuel i acc = acc ++ Array.ofFn (n := fuel) fun k => f (i + k.val) := by
  induction fuel generalizing i acc with
  | zero => simp [pushFn]
  | succ fuel ih =>
    rw [pushFn, ih]
    apply Array.toList_inj.1
    simp [List.ofFn_succ, Nat.add_assoc, Nat.add_comm 1]

/-- The first `min k 1600` bits of the string of the lanes. -/
def lanesBits (A : Lanes) (k : Nat) : Bits :=
  pushFn (fun i => bit (A.toArray.getD (i / 64) 0) (i % 64)) (min k 1600) 0
    (Array.emptyWithCapacity (min k 1600))

theorem lanesBits_eq (A : Lanes) (k : Nat) : lanesBits A k = trunc k (ofLanes A).toArray := by
  rw [lanesBits, pushFn_eq]
  apply Array.ext
  · simp [trunc, b_six]
  · intro i h1 _
    have hi : i < 1600 := by simp at h1; omega
    simp [trunc, ofLanes, Array.getD, show i / 64 < 25 by omega]

/-- `A` with the `r`-bit block of `P` that starts at bit `base` added into its first bits. -/
def xorBlock (A : Lanes) (P : Bits) (base r : Nat) : Lanes :=
  Vector.ofFn fun j => A[j] ^^^ pack P (base + 64 * j.val) (r - 64 * j.val) 64

theorem block_getD (P : Bits) (i r c k : Nat) :
    ((P.extract (i * r) ((i + 1) * r)) ++ zeros c).getD k false =
      if k < r then P.getD (i * r + k) false else false := by
  have e : (i + 1) * r = i * r + r := Nat.succ_mul i r
  have hz : ∀ j : Nat, (Array.replicate c false : Array Bool)[j]?.getD false = false := by
    intro j; rw [Array.getElem?_replicate]; split <;> rfl
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_extract,
    Array.getElem?_extract, zeros, e]
  split <;> split
  · rfl
  · omega
  · rw [hz, Array.getElem?_eq_none (by omega)]; rfl
  · exact hz _

/-- Step 6 of FIPS 202 Algorithm 8 before `f`, `S ⊕ (P_i || 0^c)`, on the lanes. -/
theorem xor_ofLanes (A : Lanes) (P : Bits) (i r : Nat) :
    (Vector.ofFn fun k : Fin (b 6) =>
      (ofLanes A)[k] ^^ (P.extract (i * r) ((i + 1) * r) ++ zeros (b 6 - r)).getD k.val false) =
      ofLanes (xorBlock A P (i * r) r) := by
  apply Vector.ext
  intro k hk
  have hk' : k < 1600 := hk
  have hz : k % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [Vector.getElem_ofFn, Fin.getElem_fin]
  unfold ofLanes xorBlock
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_ofFn]
  rw [block_getD, bit_xor, bit_pack _ _ _ 64 (Nat.le_refl _)]
  simp only [Fin.getElem_fin]
  have e : i * r + 64 * (k / 64) + k % 64 = i * r + k := by omega
  rw [e]
  by_cases h : k < r
  · simp [h, hz, show k % 64 < r - 64 * (k / 64) by omega]
  · simp [h, hz, show ¬k % 64 < r - 64 * (k / 64) by omega]

theorem ofLanes_zero : ofLanes (Vector.replicate 25 0) = Vector.replicate (b 6) false := by
  apply Vector.ext
  intro i _
  simp [ofLanes, bit_zero]

/-! ## The sponge on lanes -/

theorem trunc_append_trunc (Z X : Bits) (d r : Nat) (h : d - Z.size ≤ r) :
    trunc d (Z ++ trunc r X) = trunc d (Z ++ trunc (d - Z.size) X) := by
  apply Array.ext
  · simp [trunc]; omega
  · intro i h1 h2
    simp only [trunc, Array.getElem_extract, Array.getElem_append, Nat.zero_add]

/-- `squeeze keccakP1600` on the lanes: steps 8 to 10 of FIPS 202 Algorithm 8. The last pass
reads only the `d - |Z|` bits that step 9 keeps. -/
def squeezeL (r d : Nat) : (fuel : Nat) → (A : Lanes) → (Z : Bits) → Bits
  | 0, _, Z => trunc d Z
  | fuel + 1, A, Z =>
    if d ≤ Z.size + min r 1600 then trunc d (Z ++ lanesBits A (d - Z.size))
    else squeezeL r d fuel (keccakPL 24 A) (Z ++ lanesBits A r)

theorem squeeze_ofLanes (r d fuel : Nat) (A : Lanes) (Z : Bits) :
    squeeze (bw := b 6) keccakP1600 r d fuel (ofLanes A) Z = squeezeL r d fuel A Z := by
  induction fuel generalizing A Z with
  | zero => rfl
  | succ fuel ih =>
    have hs : (Z ++ trunc r (ofLanes A).toArray).size = Z.size + min r 1600 := by
      simp [trunc, b_six]
    simp only [squeeze, squeezeL, hs, lanesBits_eq]
    split
    · rename_i h
      exact trunc_append_trunc _ _ _ _ (by omega)
    · rw [keccakP1600, keccakP_ofLanes, ih]

/-- `keccakC` on the lanes: the absorbing loop of `sponge` adds each block into the lanes and
applies `keccakPL 24`, and `squeezeL` reads the output from the lanes. -/
def keccakCL (c : Nat) (N : Bits) (d : Nat) : Bits :=
  let r := 1600 - c
  let P := N ++ pad101 r N.size
  let A := (List.range (P.size / r)).foldl
    (fun A i => keccakPL 24 (xorBlock A P (i * r) r)) (Vector.replicate 25 0)
  squeezeL r d (d + 1) A #[]

@[csimp] theorem keccakC_eq_keccakCL : @keccakC = @keccakCL := by
  funext c N d
  simp only [keccakC, sponge, keccakCL]
  rw [← ofLanes_zero, List.foldl_hom ofLanes
    (g₁ := fun A i => keccakPL 24 (xorBlock A (N ++ pad101 (1600 - c) N.size) (i * (1600 - c))
      (1600 - c)))]
  · exact squeeze_ofLanes _ _ _ _ _
  · intro A i
    simp only [xor_ofLanes, keccakP1600, keccakP_ofLanes]

/-! ## Bytes and bits -/

/-- `h2b` through `pushFn`, without `Array.ofFn` and the copy that `trunc` makes. -/
def h2bFast (H : ByteArray) (n : Nat) : Bits :=
  pushFn (fun k => H[k / 8]!.toNat.testBit (k % 8)) (min n (8 * H.size)) 0
    (Array.emptyWithCapacity (min n (8 * H.size)))

@[csimp] theorem h2b_eq_h2bFast : @h2b = @h2bFast := by
  funext H n
  rw [h2bFast, pushFn_eq]
  apply Array.ext
  · simp [h2b, trunc]
  · intro k h1 _
    have hk : k / 8 < H.size := by simp [h2b, trunc] at h1; omega
    simp [h2b, trunc, hk]

/-- The byte whose bit `j` is `g j`. -/
@[inline] def byteOfFn (g : Nat → Bool) : UInt8 :=
  (if g 0 then 1 else 0) ||| (if g 1 then 2 else 0) ||| (if g 2 then 4 else 0) |||
    (if g 3 then 8 else 0) ||| (if g 4 then 16 else 0) ||| (if g 5 then 32 else 0) |||
    (if g 6 then 64 else 0) ||| (if g 7 then 128 else 0)

theorem byteOfFn_eq (g : Nat → Bool) :
    UInt8.ofNat ((List.range 8).foldl (fun acc j => acc + if g j then 2 ^ j else 0) 0) =
      byteOfFn g := by
  show UInt8.ofNat ([0, 1, 2, 3, 4, 5, 6, 7].foldl _ 0) = _
  simp only [List.foldl_cons, List.foldl_nil, byteOfFn]
  cases g 0 <;> cases g 1 <;> cases g 2 <;> cases g 3 <;> cases g 4 <;> cases g 5 <;>
    cases g 6 <;> cases g 7 <;> rfl

theorem getD_append_zeros (S : Bits) (p k : Nat) : (S ++ zeros p).getD k false = S.getD k false := by
  have hz : ∀ j : Nat, (Array.replicate p false : Array Bool)[j]?.getD false = false := by
    intro j; rw [Array.getElem?_replicate]; split <;> rfl
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, zeros]
  split
  · rfl
  · rw [hz, Array.getElem?_eq_none (by omega)]; rfl

/-- `b2h` a byte at a time, without the padded copy `T` of the string. -/
def b2hFast (S : Bits) : ByteArray :=
  ByteArray.mk <| Array.ofFn (n := (S.size + ((-(S.size : Int)) % 8).toNat) / 8) fun i =>
    byteOfFn fun j => S.getD (8 * i.val + j) false

@[csimp] theorem b2h_eq_b2hFast : @b2h = @b2hFast := by
  funext S
  simp only [b2h, b2hFast, getD_append_zeros, byteOfFn_eq]
  congr 1
  apply Array.ext
  · simp [zeros]
  · intro i _ _
    simp

end Keccak.Lanes
