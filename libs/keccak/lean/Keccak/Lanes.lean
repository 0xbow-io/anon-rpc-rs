import Keccak.Spec.Permutation

/-!
# Keccak-p[1600] on 64-bit lanes, proved equal to the bit-level spec

The spec's state is FIPS 202's string of 1600 bits, and every step mapping builds a new string
bit by bit, so one Keccak-f[1600] costs about 1.5e8 instructions compiled. Here the same rounds
act on the 25 lanes of section 3.1.2 as `UInt64` words: lane `5y + x` holds `A[x, y, z]` at bit
`z`, which is the string's bit `64(5y + x) + z`. `keccakP_ofLanes` proves that the lane-level
rounds commute with reading the lanes as a string, for every state and every round count, and the
`@[csimp]` lemmas at the end make compiled code evaluate the lane form wherever it calls
`keccakP`, `keccakF` or `keccakP1600`. Proofs still reason about the bit-level definitions, which
stay the spec.
-/

namespace Keccak.Lanes

open Keccak.Spec

theorem w_six : w 6 = 64 := rfl

theorem b_six : b 6 = 1600 := rfl

/-! ## Lanes and bits -/

/-- The 25 lanes of a Keccak-p[1600] state, lane `5y + x` at index `5y + x`. -/
abbrev Lanes := Vector UInt64 25

/-- Bit `z` of a lane, the bit FIPS 202 section 3.1.2 calls `Lane(x, y)[z]`. -/
def bit (a : UInt64) (z : Nat) : Bool := a.toBitVec.getLsbD z

/-- Lane `(x, y)`, inlined so that literal coordinates compile to a literal index. -/
@[inline] def lane (A : Lanes) (x y : Fin 5) : UInt64 := A[5 * y.val + x.val]

/-- The lanes whose lane `(x, y)` is `f x y`, written out lane by lane and inlined: the compiled
rounds take about a third of the instructions they take through `Vector.ofFn`. -/
@[inline] def ofLaneFn (f : Fin 5 → Fin 5 → UInt64) : Lanes :=
  #v[f 0 0, f 1 0, f 2 0, f 3 0, f 4 0,
    f 0 1, f 1 1, f 2 1, f 3 1, f 4 1,
    f 0 2, f 1 2, f 2 2, f 3 2, f 4 2,
    f 0 3, f 1 3, f 2 3, f 3 3, f 4 3,
    f 0 4, f 1 4, f 2 4, f 3 4, f 4 4]

theorem fin5_cases (x : Fin 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

theorem lane_ofLaneFn (f : Fin 5 → Fin 5 → UInt64) (x y : Fin 5) :
    lane (ofLaneFn f) x y = f x y := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases y with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The plane whose entry `x` is `f x`, written out and inlined as `ofLaneFn` is. -/
@[inline] def ofPlaneFn (f : Fin 5 → UInt64) : Vector UInt64 5 :=
  #v[f 0, f 1, f 2, f 3, f 4]

theorem getElem_ofPlaneFn (f : Fin 5 → UInt64) (x : Fin 5) : (ofPlaneFn f)[x] = f x := by
  rcases fin5_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The lane word whose bit `z` is `f z`, for `z < 64`. -/
def ofBits (f : Nat → Bool) : UInt64 :=
  (List.range 64).foldl (fun acc z => if f z then acc ||| (1 <<< z.toUInt64) else acc) 0

/-- The lanes of a string: bit `z` of lane `j` is bit `64j + z`. -/
def toLanes (S : StateArray 6) : Lanes :=
  Vector.ofFn fun j => ofBits fun z => S.toArray.getD (64 * j.val + z) false

/-- Rotation by `r` bits toward the more significant end, `ROT(W, r)` of the Keccak reference. -/
@[inline] def rotl (a r : UInt64) : UInt64 := (a <<< r) ||| (a >>> (64 - r))

/-! ### Bit lemmas -/

theorem bit_xor (a c : UInt64) (z : Nat) : bit (a ^^^ c) z = (bit a z ^^ bit c z) := by
  simp [bit]

theorem bit_and (a c : UInt64) (z : Nat) : bit (a &&& c) z = (bit a z && bit c z) := by
  simp [bit]

theorem bit_or (a c : UInt64) (z : Nat) : bit (a ||| c) z = (bit a z || bit c z) := by
  simp [bit]

theorem bit_not (a : UInt64) {z : Nat} (hz : z < 64) : bit (~~~a) z = !bit a z := by
  simp [bit, hz]

theorem bit_zero (z : Nat) : bit 0 z = false := by
  simp [bit]

theorem bit_ge (a : UInt64) {z : Nat} (hz : 64 ≤ z) : bit a z = false :=
  BitVec.getLsbD_of_ge _ _ hz

theorem bit_one (z : Nat) : bit 1 z = decide (z = 0) := by
  simp only [bit]
  show (1#64).getLsbD z = _
  simp

theorem toNat_toBitVec_mod64 (s : UInt64) : (s.toBitVec % 64).toNat = s.toNat % 64 := by
  rw [BitVec.toNat_umod]; rfl

theorem bit_shiftLeft (a s : UInt64) (z : Nat) :
    bit (a <<< s) z =
      (decide (z < 64) && !decide (z < s.toNat % 64) && bit a (z - s.toNat % 64)) := by
  simp only [bit, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft,
    toNat_toBitVec_mod64]

theorem bit_shiftRight (a s : UInt64) (z : Nat) :
    bit (a >>> s) z = bit a (s.toNat % 64 + z) := by
  simp only [bit, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight,
    toNat_toBitVec_mod64]

theorem bit_rotl (a r : UInt64) (hr : r.toNat < 64) {z : Nat} (hz : z < 64) :
    bit (rotl a r) z = bit a ((z + (64 - r.toNat)) % 64) := by
  have hsub : (64 - r).toNat = 64 - r.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
  rw [rotl, bit_or, bit_shiftLeft, bit_shiftRight, hsub, Nat.mod_eq_of_lt hr]
  by_cases h0 : r.toNat = 0
  · rw [h0]; simp [hz, Nat.mod_eq_of_lt hz]
  · have e3 : (64 - r.toNat) % 64 = 64 - r.toNat := Nat.mod_eq_of_lt (by omega)
    rw [e3]
    by_cases hzr : z < r.toNat
    · have e4 : (z + (64 - r.toNat)) % 64 = 64 - r.toNat + z := by omega
      simp [e4, hzr, hz]
    · have e4 : (z + (64 - r.toNat)) % 64 = z - r.toNat := by omega
      simp [e4, hzr, hz, bit_ge a (show 64 ≤ 64 - r.toNat + z by omega)]

theorem bit_one_shiftLeft {n z : Nat} (hn : n < 64) :
    bit (1 <<< n.toUInt64) z = decide (z = n) := by
  have : n.toUInt64.toNat = n := by simp; omega
  rw [bit_shiftLeft, this, Nat.mod_eq_of_lt hn, bit_one]
  by_cases h : z = n
  · subst h; simp [hn]
  · by_cases h2 : z < 64 <;> by_cases h3 : z < n <;> simp [h, h2, h3] <;> omega

theorem bit_ofBits_range (f : Nat → Bool) (n : Nat) (hn : n ≤ 64) (z : Nat) :
    bit ((List.range n).foldl
      (fun acc z => if f z then acc ||| (1 <<< z.toUInt64) else acc) 0) z =
      (decide (z < n) && f z) := by
  induction n with
  | zero => simp [bit_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := ih (by omega)
    split
    · rw [bit_or, ih, bit_one_shiftLeft (by omega)]
      by_cases h : z = n
      · subst h; simp [*]
      · by_cases h2 : z < n <;> simp [h, h2] <;> omega
    · rw [ih]
      by_cases h : z = n
      · subst h; simp [*]
      · by_cases h2 : z < n
        · simp [h2]; omega
        · simp [h2]; omega

theorem bit_ofBits (f : Nat → Bool) {z : Nat} (hz : z < 64) : bit (ofBits f) z = f z := by
  simp [ofBits, bit_ofBits_range f 64 (Nat.le_refl _) z, hz]

theorem and_one_ne_zero (c : UInt64) : ((c &&& 1) != 0) = bit c 0 := by
  have h : (c &&& 1).toNat = c.toNat % 2 := by
    rw [UInt64.toNat_and]; exact Nat.and_one_is_mod _
  have hb : bit c 0 = decide (c.toNat % 2 = 1) := by
    simp only [bit, BitVec.getLsbD, UInt64.toNat_toBitVec, Nat.testBit_zero]
  rw [hb]
  rcases Nat.mod_two_eq_zero_or_one c.toNat with h2 | h2
  · have : (c &&& 1) = 0 := UInt64.toNat_inj.1 (by rw [h, h2]; rfl)
    simp [this, h2]
  · have : (c &&& 1) ≠ 0 := fun e => by
      have := congrArg UInt64.toNat e; rw [h, h2] at this; exact absurd this (by decide)
    simp [this, h2]

/-- `bit` in word operations: `toBitVec` makes a `Nat`, a heap number for half of all words. -/
def bitFast (a : UInt64) (z : Nat) : Bool :=
  if z < 64 then (a >>> z.toUInt64) &&& 1 != 0 else false

@[csimp] theorem bit_eq_bitFast : @bit = @bitFast := by
  funext a z
  unfold bitFast
  split
  · rename_i hz
    have : z.toUInt64.toNat = z := by simp; omega
    rw [and_one_ne_zero, bit_shiftRight, this, Nat.mod_eq_of_lt hz, Nat.add_zero]
  · rename_i hz
    exact bit_ge a (by omega)

/-- The string of the lanes: bit `i` is bit `i mod 64` of lane `⌊i / 64⌋`. -/
def ofLanes (A : Lanes) : StateArray 6 :=
  Vector.ofFn fun i => bit (A[i.val / 64]'(by have h : i.val < 1600 := i.isLt; omega)) (i.val % 64)

/-! ### The state array through the lanes -/

theorem get_ofLanes (A : Lanes) (x y : Fin 5) (z : Fin (w 6)) :
    StateArray.get (ofLanes A) x y z = bit (lane A x y) z.val := by
  have hz : z.val < 64 := z.isLt
  simp only [StateArray.get, ofLanes, lane, Vector.getElem_ofFn]
  have e1 : (w 6 * (5 * y.val + x.val) + z.val) / 64 = 5 * y.val + x.val := by
    change (64 * (5 * y.val + x.val) + z.val) / 64 = _; omega
  have e2 : (w 6 * (5 * y.val + x.val) + z.val) % 64 = z.val := by
    change (64 * (5 * y.val + x.val) + z.val) % 64 = _; omega
  simp only [e1, e2]

theorem ext_get {ℓ : Nat} {A B : StateArray ℓ}
    (h : ∀ x y z, StateArray.get A x y z = StateArray.get B x y z) : A = B := by
  apply Vector.ext
  intro i hi
  have hw := w_pos ℓ
  have hq : i / w ℓ < 25 := (Nat.div_lt_iff_lt_mul hw).2 (by unfold b at hi; omega)
  have := h ⟨i / w ℓ % 5, by omega⟩ ⟨i / w ℓ / 5, by omega⟩ ⟨i % w ℓ, Nat.mod_lt _ hw⟩
  simp only [StateArray.get] at this
  have e : w ℓ * (5 * (i / w ℓ / 5) + i / w ℓ % 5) + i % w ℓ = i := by
    rw [Nat.div_add_mod (i / w ℓ) 5, Nat.div_add_mod i (w ℓ)]
  simp only [e] at this
  exact this

theorem get_ofFn {ℓ : Nat} (f : Fin 5 → Fin 5 → Fin (w ℓ) → Bool) (x y : Fin 5) (z : Fin (w ℓ)) :
    StateArray.get (StateArray.ofFn f) x y z = f x y z := by
  have hw := w_pos ℓ
  simp only [StateArray.get, StateArray.ofFn, Vector.getElem_ofFn]
  have e : (w ℓ * (5 * y.val + x.val) + z.val) / w ℓ = 5 * y.val + x.val := by
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt z.isLt, Nat.add_zero]
  have e2 : (w ℓ * (5 * y.val + x.val) + z.val) % w ℓ = z.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
  congr 1
  · apply Fin.ext; simp only [e]; omega
  · apply Fin.ext; simp only [e]; omega
  · apply Fin.ext; simp only [e2]

theorem Plane.get_ofFn {ℓ : Nat} (f : Fin 5 → Fin (w ℓ) → Bool) (x : Fin 5) (z : Fin (w ℓ)) :
    Plane.get (Plane.ofFn f) x z = f x z := by
  have hw := w_pos ℓ
  simp only [Plane.get, Plane.ofFn, Vector.getElem_ofFn]
  have e : (w ℓ * x.val + z.val) / w ℓ = x.val := by
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt z.isLt, Nat.add_zero]
  have e2 : (w ℓ * x.val + z.val) % w ℓ = z.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
  congr 1
  · apply Fin.ext; simp only [e]
  · apply Fin.ext; simp only [e2]

theorem zSub_val (z : Fin (w 6)) (k : Nat) : (zSub z k).val = (z.val + (64 - k % 64)) % 64 := rfl

theorem bit_rotl_zSub (a r : UInt64) (hr : r.toNat < 64) (z : Fin (w 6)) :
    bit (rotl a r) z.val = bit a (zSub z r.toNat).val := by
  rw [bit_rotl a r hr z.isLt, zSub_val, Nat.mod_eq_of_lt hr]

/-! ## The step mappings on lanes -/

/-- θ on lanes (FIPS 202 Algorithm 1): `C[x] = A[x, 0] ⊕ … ⊕ A[x, 4]`,
`D[x] = C[x - 1] ⊕ ROT(C[x + 1], 1)`, `A'[x, y] = A[x, y] ⊕ D[x]`. -/
def thetaL (A : Lanes) : Lanes :=
  let C : Vector UInt64 5 := ofPlaneFn fun x =>
    lane A x 0 ^^^ lane A x 1 ^^^ lane A x 2 ^^^ lane A x 3 ^^^ lane A x 4
  let D : Vector UInt64 5 := ofPlaneFn fun x => C[x - 1] ^^^ rotl C[x + 1] 1
  ofLaneFn fun x y => lane A x y ^^^ D[x]

/-- FIPS 202 Table 2's offsets modulo 64, the rotation ρ applies to lane `5y + x`. -/
def rhoRot : Vector UInt64 25 :=
  #v[0, 1, 62, 28, 27,
    36, 44, 6, 55, 20,
    3, 10, 43, 25, 39,
    41, 45, 15, 21, 8,
    18, 2, 61, 56, 14]

theorem rhoRot_spec (i : Fin 25) :
    rhoRot[i].toNat < 64 ∧ rhoRot[i].toNat = rhoOffsets[i] % 64 := by
  rw [rhoOffsets_eq_table2]
  revert i
  decide

/-- ρ on lanes (FIPS 202 Algorithm 2): lane `(x, y)` rotated by its offset. -/
def rhoL (A : Lanes) : Lanes :=
  ofLaneFn fun x y => rotl (lane A x y) (rhoRot[5 * y.val + x.val]'(by omega))

/-- π on lanes (FIPS 202 Algorithm 3): `A'[x, y] = A[(x + 3y) mod 5, x]`. -/
def piL (A : Lanes) : Lanes :=
  ofLaneFn fun x y => lane A (x + 3 * y) x

/-- χ on lanes (FIPS 202 Algorithm 4): `A'[x, y] = A[x, y] ⊕ (¬A[x + 1, y] ∧ A[x + 2, y])`. -/
def chiL (A : Lanes) : Lanes :=
  ofLaneFn fun x y => lane A x y ^^^ (~~~(lane A (x + 1) y) &&& lane A (x + 2) y)

/-- The round constant's bit `z` for round `i_r`: FIPS 202 Algorithm 6's `RC[z]` with `ℓ = 6`. -/
def rcBit (ir : Int) (z : Nat) : Bool :=
  match (List.range (6 + 1)).find? (fun j => 2 ^ j - 1 = z) with
  | some j => rc (j + 7 * ir)
  | none => false

/-- FIPS 202 Algorithm 6's `RC` for round `i_r` as a lane word. -/
def rcLaneBits (ir : Int) : UInt64 := ofBits (rcBit ir)

/-- The round constants of rounds 0 to 23, the rounds of Keccak-f[1600]. -/
def rcTable : Vector UInt64 24 :=
  #v[0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

theorem rcTable_spec : ∀ i : Fin 24, rcTable[i] = rcLaneBits i.val := by
  decide +kernel

/-- The round constant of round `i_r`: the table for rounds 0 to 23, else Algorithm 5 bit by
bit (Keccak-p with more than 24 rounds starts at negative round indices). -/
def rcLane (ir : Int) : UInt64 :=
  if h : 0 ≤ ir ∧ ir < 24 then rcTable[ir.toNat]'(by omega) else rcLaneBits ir

theorem rcLane_eq (ir : Int) : rcLane ir = rcLaneBits ir := by
  unfold rcLane
  split
  · rename_i h
    have := rcTable_spec ⟨ir.toNat, by omega⟩
    simp only [Fin.getElem_fin] at this
    rw [this, Int.toNat_of_nonneg h.1]
  · rfl

/-- ι on lanes (FIPS 202 Algorithm 6): lane `(0, 0)` xor the round constant. -/
def iotaL (A : Lanes) (ir : Int) : Lanes :=
  A.set 0 (A[0] ^^^ rcLane ir)

/-- The round on lanes, `ι(χ(π(ρ(θ(A)))), i_r)`. -/
def rndL (A : Lanes) (ir : Int) : Lanes :=
  iotaL (chiL (piL (rhoL (thetaL A)))) ir

/-- Keccak-p[1600, n_r] on lanes, the rounds of FIPS 202 Algorithm 7 with `ℓ = 6`. -/
def keccakPL (nr : Nat) (A : Lanes) : Lanes :=
  (List.range nr).foldl (fun A (k : Nat) => rndL A ((12 + 2 * 6 : Int) - nr + k)) A

/-! ## Each step mapping commutes with `ofLanes` -/

theorem theta_ofLanes (A : Lanes) : theta (ofLanes A) = ofLanes (thetaL A) := by
  apply ext_get
  intro x y z
  have hz : z.val < 64 := z.isLt
  simp only [theta, get_ofFn, Plane.get_ofFn, get_ofLanes, thetaL, lane_ofLaneFn,
    getElem_ofPlaneFn]
  rw [bit_xor, bit_xor, bit_rotl_zSub _ _ (by decide)]
  simp only [bit_xor]
  rfl

theorem rho_ofLanes (A : Lanes) : rho (ofLanes A) = ofLanes (rhoL A) := by
  apply ext_get
  intro x y z
  have h := rhoRot_spec ⟨5 * y.val + x.val, by omega⟩
  simp only [Fin.getElem_fin] at h
  simp only [rho, get_ofFn, get_ofLanes, rhoL, lane_ofLaneFn]
  rw [bit_rotl_zSub _ _ h.1]
  congr 2
  apply Fin.ext
  simp only [zSub_val, h.2]
  rw [Nat.mod_mod]

theorem pi_ofLanes (A : Lanes) : pi (ofLanes A) = ofLanes (piL A) := by
  apply ext_get
  intro x y z
  simp only [pi, get_ofFn, get_ofLanes, piL, lane_ofLaneFn]

theorem chi_ofLanes (A : Lanes) : chi (ofLanes A) = ofLanes (chiL A) := by
  apply ext_get
  intro x y z
  have hz : z.val < 64 := z.isLt
  simp only [chi, get_ofFn, get_ofLanes, chiL, lane_ofLaneFn, bit_xor, bit_and, bit_not _ hz,
    Bool.xor_true]

theorem iota_ofLanes (A : Lanes) (ir : Int) : iota (ofLanes A) ir = ofLanes (iotaL A ir) := by
  apply ext_get
  intro x y z
  have hz : z.val < 64 := z.isLt
  simp only [iota, get_ofFn, get_ofLanes, iotaL, lane, Vector.getElem_set]
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ↓reduceIte, Fin.val_zero, Nat.mul_zero, Nat.add_zero]
    rw [bit_xor, rcLane_eq, rcLaneBits, bit_ofBits _ hz]
    rfl
  · have h' : ¬(0 = 5 * y.val + x.val) := by
      intro e; apply h; constructor <;> apply Fin.ext <;> simp <;> omega
    simp only [h, ↓reduceIte, h']

theorem rnd_ofLanes (A : Lanes) (ir : Int) : rnd (ofLanes A) ir = ofLanes (rndL A ir) := by
  simp only [rnd, rndL, theta_ofLanes, rho_ofLanes, pi_ofLanes, chi_ofLanes, iota_ofLanes]

/-- The lane-level rounds equal the bit-level rounds of Keccak-p[1600, n_r] on every state. -/
theorem keccakP_ofLanes (nr : Nat) (A : Lanes) :
    keccakP 6 nr (ofLanes A) = ofLanes (keccakPL nr A) := by
  unfold keccakP keccakPL
  exact List.foldl_hom ofLanes fun A k => rnd_ofLanes A _

theorem ofLanes_toLanes (S : StateArray 6) : ofLanes (toLanes S) = S := by
  apply Vector.ext
  intro i hi
  have hi' : i < 1600 := hi
  simp only [ofLanes, toLanes, Vector.getElem_ofFn]
  rw [bit_ofBits _ (Nat.mod_lt _ (by decide))]
  have e : 64 * (i / 64) + i % 64 = i := Nat.div_add_mod i 64
  rw [e]
  simp only [Array.getD, Vector.size_toArray, hi, ↓reduceDIte]
  rfl

/-! ## The compiled forms -/

/-- `keccakP`'s text, for the widths the lanes do not cover. -/
def keccakPBits (ℓ nr : Nat) (S : StateArray ℓ) : StateArray ℓ :=
  (List.range nr).foldl (fun A (k : Nat) => rnd A ((12 + 2 * ℓ : Int) - nr + k)) S

/-- `keccakP` on lanes for `b = 1600`, else bit by bit. -/
def keccakPFast (ℓ nr : Nat) (S : StateArray ℓ) : StateArray ℓ :=
  if h : ℓ = 6 then h ▸ ofLanes (keccakPL nr (toLanes (h ▸ S))) else keccakPBits ℓ nr S

@[csimp] theorem keccakP_eq_keccakPFast : @keccakP = @keccakPFast := by
  funext ℓ nr S
  unfold keccakPFast
  split
  · rename_i h
    subst h
    show keccakP 6 nr S = ofLanes (keccakPL nr (toLanes S))
    rw [← keccakP_ofLanes, ofLanes_toLanes]
  · rfl

/-- `keccakF` through `keccakPFast`. -/
def keccakFFast (ℓ : Nat) (S : StateArray ℓ) : StateArray ℓ :=
  keccakPFast ℓ (12 + 2 * ℓ) S

@[csimp] theorem keccakF_eq_keccakFFast : @keccakF = @keccakFFast := by
  funext ℓ S
  simp only [keccakF, keccakFFast, keccakP_eq_keccakPFast]

/-- `keccakP1600` on lanes. -/
def keccakP1600Fast (S : StateArray 6) : StateArray 6 :=
  ofLanes (keccakPL 24 (toLanes S))

@[csimp] theorem keccakP1600_eq_keccakP1600Fast : @keccakP1600 = @keccakP1600Fast := by
  funext S
  rw [keccakP1600Fast, ← keccakP_ofLanes, ofLanes_toLanes]
  rfl

end Keccak.Lanes
