/-
The fixed-base tables' points, checked in the kernel: every entry of `basePoints` and
`oddPoints` (`Ecc25519/BaseTable.lean`, generated from `src/base_table/data.rs`) is on the curve
with coordinates below `p`, row `r` starts at `32^r B`, each entry is the previous one plus the
row's first, a row's last doubled is the next row's first, and the odd multiples step by `2B`.
Each step is the addition law with its denominators multiplied out, which the kernel checks on
natural numbers modulo `p`; completeness then makes it the law itself. So
`basePoints[r][j] = [(j + 1) 32^r] B` and `oddPoints[j] = [2 j + 1] B`.
-/
import Ecc25519.BaseTable
import Ecc25519.Proofs.EdwardsGroup
import Ecc25519.Proofs.EdwardsSpec

namespace Ecc25519.BaseData

open Ecc25519.BaseTable Ecc25519.Edwards Ecc.Spec ecc_25519

/-- `p` as a literal, so the kernel evaluates it as one. -/
def pN : Nat := 57896044618658097711785492504343953926634992332820282019728792003956564819949

theorem pN_eq : pN = p := by unfold pN p; norm_num

/-- `d` of RFC 8032. -/
def dN : Nat := Ed25519.d

/-- On the curve `−x^2 + y^2 = 1 + d x^2 y^2`, with both coordinates below `p`. -/
def onN (q : Nat × Nat) : Bool :=
  q.1 < pN && q.2 < pN && (q.2 * q.2) % pN == (1 + dN * q.1 * q.1 * q.2 * q.2 + q.1 * q.1) % pN

/-- `c = a + b` by the addition law with its denominators multiplied out. -/
def addN (a b c : Nat × Nat) : Bool :=
  (c.1 + dN * a.1 * b.1 * a.2 * b.2 * c.1) % pN == (a.1 * b.2 + b.1 * a.2) % pN &&
    c.2 % pN == (a.2 * b.2 + a.1 * b.1 + dN * a.1 * b.1 * a.2 * b.2 * c.2) % pN

/-- `BASE_POINTS[r][j]`, as `FunsExternal.lean` reads it. -/
def bp (r j : Nat) : Nat × Nat := (basePoints[r]!)[j]!

/-- `ODD_POINTS[j]`, as `FunsExternal.lean` reads it. -/
def op (j : Nat) : Nat × Nat := oddPoints[j]!

/-- Every check the tables' facts follow from. -/
def checkAll : Bool :=
  (bp 0 0 == (Ed25519.gx, Ed25519.gy)) &&
  (List.range 52).all (fun r => (List.range 16).all fun j => onN (bp r j)) &&
  (List.range 52).all (fun r => (List.range 15).all fun j => addN (bp r j) (bp r 0) (bp r (j + 1))) &&
  (List.range 51).all (fun r => addN (bp r 15) (bp r 15) (bp (r + 1) 0)) &&
  (List.range 64).all (fun j => onN (op j)) &&
  (op 0 == bp 0 0) &&
  (List.range 63).all (fun j => addN (op j) (bp 0 1) (op (j + 1)))

theorem checkAll_eq : checkAll = true := by decide +kernel

theorem all_range {n : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) {i : Nat}
    (hi : i < n) : f i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem checks :
    bp 0 0 = (Ed25519.gx, Ed25519.gy) ∧
    (∀ r < 52, ∀ j < 16, onN (bp r j) = true) ∧
    (∀ r < 52, ∀ j < 15, addN (bp r j) (bp r 0) (bp r (j + 1)) = true) ∧
    (∀ r < 51, addN (bp r 15) (bp r 15) (bp (r + 1) 0) = true) ∧
    (∀ j < 64, onN (op j) = true) ∧
    op 0 = bp 0 0 ∧
    (∀ j < 63, addN (op j) (bp 0 1) (op (j + 1)) = true) := by
  have h := checkAll_eq
  unfold checkAll at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h0, fun r hr j hj => all_range (all_range h1 hr) hj,
    fun r hr j hj => all_range (all_range h2 hr) hj, fun r hr => all_range h3 hr,
    fun j hj => all_range h4 hj, h5, fun j hj => all_range h6 hj⟩

/-- A pair of naturals as a point of `F`. -/
def toF (q : Nat × Nat) : Pt := ⟨(q.1 : F), (q.2 : F)⟩

theorem cast_eq {a b : Nat} (h : (a % pN == b % pN) = true) : (a : F) = (b : F) := by
  rw [beq_iff_eq, pN_eq] at h
  exact (ZMod.natCast_eq_natCast_iff' a b p).mpr h

theorem onN_lt {q : Nat × Nat} (h : onN q = true) : q.1 < p ∧ q.2 < p := by
  unfold onN at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← pN_eq]
  exact h.1

theorem onE_of_onN {q : Nat × Nat} (h : onN q = true) : OnE dE (toF q) := by
  unfold onN at h
  simp only [Bool.and_eq_true] at h
  have e := cast_eq h.2
  push_cast at e
  unfold OnE toF dE
  unfold dN at e
  linear_combination e

theorem add_of_addN {a b c : Nat × Nat} (ha : OnE dE (toF a)) (hb : OnE dE (toF b))
    (h : addN a b c = true) : toF c = addE dE (toF a) (toF b) := by
  unfold addN at h
  simp only [Bool.and_eq_true] at h
  have h1 := cast_eq h.1
  have h2 := cast_eq h.2
  push_cast at h1 h2
  have d1 := complete_add dE_not_sq sqrt_neg_one two_ne_zero_F ha hb
  have d2 := complete_sub dE_not_sq sqrt_neg_one two_ne_zero_F ha hb
  unfold addE
  unfold toF at d1 d2 ⊢
  simp only at d1 d2 ⊢
  unfold dN at h1 h2
  rw [EdwardsPoint.mk.injEq]
  constructor
  · rw [eq_div_iff d1]
    unfold dE
    linear_combination h1
  · rw [eq_div_iff d2]
    unfold dE
    linear_combination h2

/-- The base point `B`. -/
def Bpt : Pt := toF (Ed25519.gx, Ed25519.gy)

theorem Bpt_eq : Bpt = toPt Ed25519.curve.g := by
  show toF _ = ⟨Ecc25519.toZ (Fp.ofNat Ed25519.gx : Ed25519.curve.F),
    Ecc25519.toZ (Fp.ofNat Ed25519.gy : Ed25519.curve.F)⟩
  rw [toZ_ofNat, toZ_ofNat]
  rfl

theorem bp_onE {r j : Nat} (hr : r < 52) (hj : j < 16) : OnE dE (toF (bp r j)) :=
  onE_of_onN (checks.2.1 r hr j hj)

theorem onE_B : OnE dE Bpt := by
  have h := bp_onE (r := 0) (j := 0) (by norm_num) (by norm_num)
  rwa [checks.1] at h

theorem bp_zero : toF (bp 0 0) = Bpt := by rw [checks.1]; rfl

theorem bp_row {r : Nat} (hr : r < 52) (h0 : toF (bp r 0) = smulE (32 ^ r) Bpt) :
    ∀ j < 16, toF (bp r j) = smulE ((j + 1) * 32 ^ r) Bpt := by
  intro j
  induction j with
  | zero => intro _; rw [h0, Nat.zero_add, Nat.one_mul]
  | succ j ih =>
    intro hj
    rw [add_of_addN (bp_onE hr (by omega)) (bp_onE hr (by omega)) (checks.2.2.1 r hr j (by omega)),
      ih (by omega), h0, ← smul_add onE_B]
    congr 1
    ring

theorem bp_start : ∀ r < 52, toF (bp r 0) = smulE (32 ^ r) Bpt := by
  intro r
  induction r with
  | zero => intro _; rw [bp_zero, pow_zero, smul_one]
  | succ r ih =>
    intro hr
    have h15 := bp_row (r := r) (by omega) (ih (by omega)) 15 (by norm_num)
    rw [add_of_addN (bp_onE (by omega) (by norm_num)) (bp_onE (by omega) (by norm_num))
      (checks.2.2.2.1 r (by omega)), h15, ← smul_add onE_B]
    congr 1
    ring

/-- `basePoints[r][j] = [(j + 1) 32^r] B`. -/
theorem bp_smul {r j : Nat} (hr : r < 52) (hj : j < 16) :
    toF (bp r j) = smulE ((j + 1) * 32 ^ r) Bpt :=
  bp_row hr (bp_start r hr) j hj

theorem bp_lt {r j : Nat} (hr : r < 52) (hj : j < 16) : (bp r j).1 < p ∧ (bp r j).2 < p :=
  onN_lt (checks.2.1 r hr j hj)

theorem op_onE {j : Nat} (hj : j < 64) : OnE dE (toF (op j)) := onE_of_onN (checks.2.2.2.2.1 j hj)

theorem op_lt {j : Nat} (hj : j < 64) : (op j).1 < p ∧ (op j).2 < p :=
  onN_lt (checks.2.2.2.2.1 j hj)

/-- `oddPoints[j] = [2 j + 1] B`. -/
theorem op_smul : ∀ j < 64, toF (op j) = smulE (2 * j + 1) Bpt := by
  intro j
  induction j with
  | zero => intro _; rw [checks.2.2.2.2.2.1, bp_zero, smul_one]
  | succ j ih =>
    intro hj
    rw [add_of_addN (op_onE (by omega)) (bp_onE (by norm_num) (by norm_num))
      (checks.2.2.2.2.2.2 j (by omega)), ih (by omega),
      bp_smul (r := 0) (j := 1) (by norm_num) (by norm_num), ← smul_add onE_B]
    congr 1

end Ecc25519.BaseData
