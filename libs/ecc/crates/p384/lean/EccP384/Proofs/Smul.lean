/-
The specification's points of P-384 in Mathlib's group, and its scalar multiplication there.

`ι` sends a point of the specification's curve to Mathlib's point of `y² = x³ − 3x + b` over
`ZMod p` (`Group.toW`). On points of the curve it is injective and turns `Curve.add` into `+`,
`Curve.neg` into `-` and `Curve.smul k` into `k •`, so an algorithm that reaches a point by
additions and doublings reaches `k P` when the multiples it adds sum to `k` in the group.
-/
import EccP384.Proofs.Curve
import EccP384.Proofs.GroupLaw
import EccP384.Proofs.BaseTable
import EccP384.Proofs.Order

namespace EccP384.Curve

open Ecc.Spec EccP384.Group

/-- `P` is a point of the specification's P-384. -/
abbrev OnC (P : Point P384.curve.F) : Prop := P384.curve.onCurve P = true

/-- Mathlib's group of points of P-384. -/
abbrev E := (Wc (P384.b : Z)).Point

/-- A point of the specification's curve in Mathlib's group. -/
noncomputable def ι (P : Point P384.curve.F) : E := toW (P384.b : Z) (mapP P)

theorem ι_inf : ι .infinity = 0 := rfl

theorem ι_add {P Q : Point P384.curve.F} (hP : OnC P) (hQ : OnC Q) :
    ι (P384.curve.add P Q) = ι P + ι Q := by
  unfold ι
  rw [mapP_add]
  exact toW_add _ no_root two_ne_zero' ((onCurve_iff P).mp hP) ((onCurve_iff Q).mp hQ)

theorem ι_neg {P : Point P384.curve.F} (hP : OnC P) : ι (P384.curve.neg P) = -ι P := by
  unfold ι
  rw [mapP_neg]
  exact toW_neg _ no_root two_ne_zero' ((onCurve_iff P).mp hP)

theorem ι_inj {P Q : Point P384.curve.F} (hP : OnC P) (hQ : OnC Q) (h : ι P = ι Q) : P = Q :=
  mapP_injective (toW_injective _ no_root two_ne_zero' ((onCurve_iff P).mp hP)
    ((onCurve_iff Q).mp hQ) h)

theorem onC_inf : OnC .infinity := rfl

/-- The specification's `smul k P` stays on the curve and is `k • P` in the group. -/
theorem smul_spec {P : Point P384.curve.F} (hP : OnC P) :
    ∀ k : Nat, OnC (P384.curve.smul k P) ∧ ι (P384.curve.smul k P) = k • ι P := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [Curve.smul]
    split
    · rename_i h0
      subst h0
      exact ⟨rfl, by rw [ι_inf, zero_nsmul]⟩
    · rename_i h0
      obtain ⟨hh, ιh⟩ := ih (k / 2) (by omega)
      have htw := onCurve_add hh hh
      have ιtw : ι (P384.curve.add (P384.curve.smul (k / 2) P) (P384.curve.smul (k / 2) P)) =
          (k / 2 + k / 2) • ι P := by
        rw [ι_add hh hh, ιh, add_smul]
      split
      · rename_i h1
        refine ⟨onCurve_add htw hP, ?_⟩
        rw [ι_add htw hP, ιtw, ← succ_nsmul]
        congr 1; omega
      · rename_i h1
        refine ⟨htw, ?_⟩
        rw [ιtw]
        congr 1; omega

theorem onC_smul {P : Point P384.curve.F} (hP : OnC P) (k : Nat) :
    OnC (P384.curve.smul k P) := (smul_spec hP k).1

theorem ι_smul {P : Point P384.curve.F} (hP : OnC P) (k : Nat) :
    ι (P384.curve.smul k P) = k • ι P := (smul_spec hP k).2

/-- `G` is on the curve. -/
theorem onC_g : OnC P384.curve.g := by decide +kernel

/-- `n G = O` in the group. -/
theorem n_smul_ιg : P384.n • ι P384.curve.g = 0 := by
  rw [← ι_smul onC_g, EccP384.Order.n_smul_g, ι_inf]

/-- The comb table's entries in the group: entry `j` of row `i` is `(j + 1) 2^(56 i) G`. -/
theorem base_entry {i j : Nat} (hi : i < 7) (hj : j < 8) :
    let e := (EccP384.BaseTable.basePoints[i]!)[j]!
    OnC (.affine (Fp.ofNat e.1) (Fp.ofNat e.2)) ∧
      ι (.affine (Fp.ofNat e.1) (Fp.ofNat e.2)) = ((j + 1) * 2 ^ (56 * i)) • ι P384.curve.g := by
  have h := EccP384.BaseTable.basePoints_spec i hi j hj
  obtain ⟨-, -, hs⟩ := h
  intro e
  rw [← hs]
  exact smul_spec onC_g _

end EccP384.Curve
