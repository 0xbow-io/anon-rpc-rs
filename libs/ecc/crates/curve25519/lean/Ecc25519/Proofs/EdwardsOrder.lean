/-
The order of Edwards25519's group. The points on the curve over `F` number at most `2 p`, because
the curve fixes `x²` for each `y` and the two roots differ in parity. `B` has order `L` and
`OrderChain.torsionPoint` has order 8, both by double-and-add chains (`Ecc25519/OrderChain.lean`)
whose every step the kernel checks against the addition law. So `8 L` divides the group's order,
which is below `16 L`: the group has `8 L` points, and `[8 L] P = O` for every point on the curve.
-/
import Ecc25519.OrderChain
import Ecc25519.Proofs.BaseData
import Ecc25519.Proofs.Primes

open Aeneas Aeneas.Std

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec Ecc25519.BaseData Ecc25519.OrderChain

/-- One step of a chain: the doubled point, the next point, and the bit. -/
abbrev Step := (Nat × Nat) × (Nat × Nat) × Bool

/-- Every step doubles the current point, then adds `base` when its bit is set. -/
def chainOK (base : Nat × Nat) : Nat × Nat → List Step → Bool
  | _, [] => true
  | cur, (d, n, b) :: rest =>
    onN d && onN n && addN cur cur d && (if b then addN d base n else n == d) &&
      chainOK base n rest

/-- The multiple of `base` a chain reaches from the `k`-th. -/
def chainVal : Nat → List Step → Nat
  | k, [] => k
  | k, (_, _, b) :: rest => chainVal (2 * k + if b then 1 else 0) rest

/-- The point a chain ends at. -/
def chainEnd : Nat × Nat → List Step → Nat × Nat
  | cur, [] => cur
  | _, (_, n, _) :: rest => chainEnd n rest

theorem chain_spec {base : Nat × Nat} (hb : OnE dE (toF base)) :
    ∀ (steps : List Step) (cur : Nat × Nat) (k : Nat), OnE dE (toF cur) →
      toF cur = smulE k (toF base) → chainOK base cur steps = true →
      toF (chainEnd cur steps) = smulE (chainVal k steps) (toF base)
  | [], _, _, _, hk, _ => hk
  | (d, n, b) :: rest, cur, k, hc, hk, h => by
    simp only [chainOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hd, hn⟩, hdbl⟩, hstep⟩, hrest⟩ := h
    have hD : toF d = smulE (2 * k) (toF base) := by
      rw [add_of_addN hc hc hdbl, hk, two_mul, smul_add hb]
    have hN : toF n = smulE (2 * k + if b then 1 else 0) (toF base) := by
      cases b with
      | true =>
        simp only [↓reduceIte] at hstep ⊢
        rw [add_of_addN (onE_of_onN hd) hb hstep, hD]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep ⊢
        rw [beq_iff_eq.mp hstep, hD]
    exact chain_spec hb rest n _ (onE_of_onN hn) hN hrest

/-- `B` as a pair. -/
def bN : Nat × Nat := (Ed25519.gx, Ed25519.gy)

/-- The four steps of `torsionChain` that reach `[4] torsionPoint`. -/
def torsionFour : List Step := torsionChain.take 2

/-- Every fact the orders follow from. -/
def checkOrder : Bool :=
  onN bN && bN.2 != 1 && chainOK bN bN baseChain && chainVal 1 baseChain == Ed25519.L &&
    chainEnd bN baseChain == (0, 1) &&
  onN torsionPoint && chainOK torsionPoint torsionPoint torsionChain &&
    chainVal 1 torsionChain == 8 && chainEnd torsionPoint torsionChain == (0, 1) &&
  chainOK torsionPoint torsionPoint torsionFour && chainVal 1 torsionFour == 4 &&
    (chainEnd torsionPoint torsionFour).2 != 1 && onN (chainEnd torsionPoint torsionFour)

theorem checkOrder_eq : checkOrder = true := by decide +kernel

theorem order_checks :
    onN bN = true ∧ bN.2 ≠ 1 ∧ chainOK bN bN baseChain = true ∧
    chainVal 1 baseChain = Ed25519.L ∧ chainEnd bN baseChain = (0, 1) ∧
    onN torsionPoint = true ∧ chainOK torsionPoint torsionPoint torsionChain = true ∧
    chainVal 1 torsionChain = 8 ∧ chainEnd torsionPoint torsionChain = (0, 1) ∧
    chainOK torsionPoint torsionPoint torsionFour = true ∧ chainVal 1 torsionFour = 4 ∧
    (chainEnd torsionPoint torsionFour).2 ≠ 1 ∧ onN (chainEnd torsionPoint torsionFour) = true := by
  have h := checkOrder_eq
  unfold checkOrder at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem toF_identity : toF (0, 1) = O := by
  unfold toF O
  simp

theorem toF_ne_O {q : Nat × Nat} (hq : onN q = true) (h1 : q.2 ≠ 1) : toF q ≠ O := by
  intro h
  have hy : ((q.2 : Nat) : F) = ((1 : Nat) : F) := by
    have := congrArg EdwardsPoint.y h
    simpa [toF, O] using this
  have := (ZMod.natCast_eq_natCast_iff' q.2 1 p).mp hy
  rw [Nat.mod_eq_of_lt (onN_lt hq).2, Nat.mod_eq_of_lt (by unfold p; norm_num)] at this
  exact h1 this

/-- `[L] B = O`. -/
theorem L_smul_B : smulE Ed25519.L Bpt = O := by
  obtain ⟨h0, -, h2, h3, h4, -⟩ := order_checks
  have hB : OnE dE (toF bN) := onE_of_onN h0
  have h := chain_spec hB baseChain bN 1 hB (smul_one _).symm h2
  rw [h3, h4, toF_identity] at h
  exact h.symm

/-! ## The group's order -/

instance : Finite CPt :=
  Finite.of_injective (fun P : CPt => (P.1.x, P.1.y)) (by
    rintro ⟨⟨x1, y1⟩, _⟩ ⟨⟨x2, y2⟩, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl)

theorem x_sq_eq {P Q : Pt} (hP : OnE dE P) (hQ : OnE dE Q) (hy : P.y = Q.y) :
    P.x ^ 2 = Q.x ^ 2 := by
  have hne := one_add_d_sq_ne dE_not_sq sqrt_neg_one P.y
  unfold OnE at hP hQ
  rw [← hy] at hQ
  apply mul_right_cancel₀ hne
  linear_combination hQ - hP

theorem p_odd : p % 2 = 1 := by unfold p; norm_num

/-- Each `y` has at most two points, whose `x` differ in parity. -/
theorem card_le : Nat.card CPt ≤ 2 * p := by
  have hinj : Function.Injective (fun P : CPt => (P.1.y, decide (P.1.x.val % 2 = 1))) := by
    rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨hy, hpar⟩ := h
    apply Subtype.ext
    show P = Q
    have hx : P.x = Q.x := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (x_sq_eq hP hQ hy) with e | e
      · exact e
      · by_cases hq0 : Q.x = 0
        · rw [e, hq0, neg_zero]
        · exfalso
          rw [e, ZMod.neg_val, ite_eq_right_of_eq_false _ _ (eq_false hq0)] at hpar
          have hlt := ZMod.val_lt Q.x
          have hpos : 0 < Q.x.val := by
            rw [Nat.pos_iff_ne_zero]; intro hz; exact hq0 ((ZMod.val_eq_zero _).mp hz)
          have := p_odd
          omega
    obtain ⟨_, _⟩ := P
    obtain ⟨_, _⟩ := Q
    simp only at hx hy
    rw [hx, hy]
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    at this
  omega

/-- `B` on the curve. -/
def Bord : CPt := ⟨Bpt, onE_B⟩

/-- The point of order 8 on the curve. -/
def Tord : CPt := ⟨toF torsionPoint, onE_of_onN order_checks.2.2.2.2.2.1⟩

theorem Bc_order : addOrderOf Bord = Ed25519.L := by
  have := Fact.mk Ecc25519.Primes.L_prime
  apply addOrderOf_eq_prime
  · exact Subtype.ext (by rw [CPt.nsmul_val]; exact L_smul_B)
  · intro h
    exact toF_ne_O order_checks.1 order_checks.2.1 (congrArg Subtype.val h)

theorem Tc_order : addOrderOf Tord = 2 ^ (2 + 1) := by
  have := Fact.mk Nat.prime_two
  obtain ⟨-, -, -, -, -, h5, h6, h7, h8, h9, h10, h11, h12⟩ := order_checks
  have hT : OnE dE (toF torsionPoint) := onE_of_onN h5
  have h1 : toF torsionPoint = smulE 1 (toF torsionPoint) := (smul_one _).symm
  apply addOrderOf_eq_prime_pow
  · intro h
    have e := congrArg Subtype.val h
    rw [CPt.nsmul_val, CPt.zero_val] at e
    change smulE (2 ^ 2) (toF torsionPoint) = O at e
    rw [show 2 ^ 2 = chainVal 1 torsionFour by rw [h10]; norm_num,
      ← chain_spec hT torsionFour torsionPoint 1 hT h1 h9] at e
    exact toF_ne_O h12 h11 e
  · apply Subtype.ext
    rw [CPt.nsmul_val, CPt.zero_val]
    change smulE (2 ^ (2 + 1)) (toF torsionPoint) = O
    rw [show 2 ^ (2 + 1) = chainVal 1 torsionChain by rw [h7]; norm_num,
      ← chain_spec hT torsionChain torsionPoint 1 hT h1 h6, h8, toF_identity]

/-- The group has `8 L` points. -/
theorem card_CPt : Nat.card CPt = 8 * Ed25519.L := by
  have h8 : 8 ∣ Nat.card CPt := by
    have h := addOrderOf_dvd_natCard Tord
    rwa [Tc_order] at h
  have hL : Ed25519.L ∣ Nat.card CPt := by
    have h := addOrderOf_dvd_natCard Bord
    rwa [Bc_order] at h
  have hcop : Nat.Coprime 8 Ed25519.L := by unfold Nat.Coprime Ed25519.L; decide +kernel
  obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd h8 hL
  have hpos : 0 < Nat.card CPt := Nat.card_pos
  have hle := card_le
  have h16 : 2 * p < 16 * Ed25519.L := by unfold p Ed25519.L; norm_num
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

/-- `[8 L] P = O` for every point on the curve. -/
theorem smul_8L {P : Pt} (hP : OnE dE P) : smulE (8 * Ed25519.L) P = O := by
  have h := card_nsmul_eq_zero' (G := CPt) (x := ⟨P, hP⟩)
  rw [card_CPt] at h
  have e := congrArg Subtype.val h
  rwa [CPt.nsmul_val, CPt.zero_val] at e

end ecc_25519
