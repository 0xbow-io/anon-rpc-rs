/-
The order of secp256k1's group `E(F_p)` is `n`, without Hasse's bound. Each `x` has at most two
points, whose `y` differ in parity, so `#E ≤ 2p + 1`; `G` has order `n`, so `n` divides `#E`;
the cubic has no root, so no point has order two and `#E` is odd. The only odd multiple of `n`
up to `2p + 1` is `n` itself. Every point other than `O` then has order `n`, so `k P ≠ O` for
`0 < k < n`: the hybrid KEM's `Exp` with a scalar from `RandomScalar` never reaches `O`.
-/
import EccK256.Proofs.Smul
import EccK256.Proofs.Primes

namespace EccK256.Curve

open Ecc.Spec EccK256.Group

/-- A point as its `x` and the parity of its `y`, `none` for `O`. -/
def xParity : E → Option (Z × Bool)
  | 0 => none
  | .some x y _ => some (x, decide (y.val % 2 = 1))

theorem y_sq {x y : Z} (h : (Wc (Secp256k1.b : Z)).Nonsingular x y) :
    y ^ 2 = x ^ 3 + (Secp256k1.b : Z) := by
  have he := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at he
  simp only [Wc] at he
  linear_combination he

theorem p_odd : Secp256k1.p % 2 = 1 := by decide +kernel

theorem xParity_injective : Function.Injective xParity := by
  intro P Q h
  match P, Q with
  | 0, 0 => rfl
  | 0, .some _ _ _ => simp [xParity] at h
  | .some _ _ _, 0 => simp [xParity] at h
  | .some x1 y1 h1, .some x2 y2 h2 =>
    simp only [xParity, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hpar⟩ := h
    have hsq : y1 ^ 2 = y2 ^ 2 := by rw [y_sq h1, y_sq h2]
    have hy : y1 = y2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e
      · exact e
      · by_cases h0 : y2 = 0
        · rw [e, h0, neg_zero]
        · exfalso
          rw [e, ZMod.neg_val, ite_eq_right h0] at hpar
          have hlt := ZMod.val_lt y2
          have hpos : 0 < y2.val := by
            rw [Nat.pos_iff_ne_zero]; intro hz; exact h0 ((ZMod.val_eq_zero _).mp hz)
          have := p_odd
          omega
    subst hy
    rfl

instance : Finite E := Finite.of_injective _ xParity_injective

/-- `#E ≤ 2p + 1`. -/
theorem card_le : Nat.card E ≤ 2 * Secp256k1.p + 1 := by
  have := Nat.card_le_card_of_injective _ xParity_injective
  rw [Finite.card_option, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at this
  omega

/-- No point has order two: `Q = −Q` makes `y = 0`, a root of the cubic. -/
theorem no_order_two (Q : E) : addOrderOf Q ≠ 2 := by
  intro h
  have h2 : 2 • Q = 0 := by rw [← h]; exact addOrderOf_nsmul_eq_zero Q
  have hQ : Q ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at h; omega
  match Q, hQ, h2 with
  | 0, hQ, _ => exact hQ rfl
  | .some x y hs, _, h2 =>
    rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
    injection h2 with hx hy2
    simp only [WeierstrassCurve.Affine.negY, Wc] at hy2
    have hy : y = 0 := by
      have : 2 * y = 0 := by linear_combination hy2
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e two_ne_zero'
      · exact e
    have := y_sq hs
    rw [hy] at this
    exact no_root x (by linear_combination -this)

theorem ιg_ne_zero : ι Secp256k1.curve.g ≠ 0 := by
  intro h
  rw [← ι_inf] at h
  exact EccK256.Order.g_ne_infinity (ι_inj onC_g onC_inf h)

theorem ιg_order : addOrderOf (ι Secp256k1.curve.g) = Secp256k1.n := by
  have := Fact.mk EccK256.Primes.n_prime
  exact addOrderOf_eq_prime n_smul_ιg ιg_ne_zero

/-- **`E(F_p)` has `n` points.** -/
theorem card_E : Nat.card E = Secp256k1.n := by
  have hn : Secp256k1.n ∣ Nat.card E := by
    have h := addOrderOf_dvd_natCard (ι Secp256k1.curve.g)
    rwa [ιg_order] at h
  have hodd : ¬ 2 ∣ Nat.card E := by
    intro h2
    have := Fact.mk Nat.prime_two
    obtain ⟨Q, hQ⟩ := exists_prime_addOrderOf_dvd_card' 2 h2
    exact no_order_two Q hQ
  obtain ⟨k, hk⟩ := hn
  have hle := card_le
  have h3 : 2 * Secp256k1.p + 1 < 3 * Secp256k1.n := by decide +kernel
  have hnodd : Secp256k1.n % 2 = 1 := by decide +kernel
  have hpos : 0 < Nat.card E := Nat.card_pos
  rw [hk] at hle hodd hpos
  rcases k with _ | _ | _ | k
  · omega
  · rw [hk]; ring
  · exact absurd (Dvd.intro_left _ rfl) hodd
  · nlinarith

/-- **`k P ≠ O` for a point `P ≠ O` of the curve and `0 < k < n`.** -/
theorem smul_ne_infinity {P : Point Secp256k1.curve.F} (hP : OnC P) (hP0 : P ≠ .infinity) {k : Nat}
    (hk0 : 0 < k) (hkn : k < Secp256k1.n) : Secp256k1.curve.smul k P ≠ .infinity := by
  intro h
  have hι : ι P ≠ 0 := by
    intro h0
    rw [← ι_inf] at h0
    exact hP0 (ι_inj hP onC_inf h0)
  have hord : addOrderOf (ι P) = Secp256k1.n := by
    have hd := addOrderOf_dvd_natCard (ι P)
    rw [card_E] at hd
    rcases (Nat.Prime.eq_one_or_self_of_dvd EccK256.Primes.n_prime _ hd) with e | e
    · have h1 := addOrderOf_nsmul_eq_zero (ι P)
      rw [e, one_nsmul] at h1
      exact absurd h1 hι
    · exact e
  have hz : k • ι P = 0 := by rw [← ι_smul hP, h, ι_inf]
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord] at hz
  exact absurd (Nat.le_of_dvd hk0 hz) (by omega)

/-- **`n P = O` for every point of the curve.** -/
theorem n_smul {P : Point Secp256k1.curve.F} (hP : OnC P) : Secp256k1.curve.smul Secp256k1.curve.n P = .infinity := by
  apply ι_inj (onC_smul hP _) onC_inf
  rw [ι_smul hP, ι_inf, show Secp256k1.curve.n = Secp256k1.n from rfl, ← card_E]
  exact card_nsmul_eq_zero'

end EccK256.Curve
