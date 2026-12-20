/-
The specification's points of secp256k1 in Mathlib's group, and its scalar multiplication there.

`ι` sends a point of the specification's curve to Mathlib's point of `y² = x³ + 7` over
`ZMod p` (`Group.toW`). On points of the curve it is injective and turns `Curve.add` into `+`,
`Curve.neg` into `-` and `Curve.smul k` into `k •`, so an algorithm that reaches a point by
additions and doublings reaches `k P` when the multiples it adds sum to `k` in the group.
-/
import EccK256.Proofs.Curve
import EccK256.Proofs.GroupLaw
import EccK256.Proofs.BaseTable
import EccK256.Proofs.Order

namespace EccK256.Curve

open Ecc.Spec EccK256.Group

/-- `P` is a point of the specification's secp256k1. -/
abbrev OnC (P : Point Secp256k1.curve.F) : Prop := Secp256k1.curve.onCurve P = true

/-- Mathlib's group of points of secp256k1. -/
abbrev E := (Wc (Secp256k1.b : Z)).Point

/-- A point of the specification's curve in Mathlib's group. -/
noncomputable def ι (P : Point Secp256k1.curve.F) : E := toW (Secp256k1.b : Z) (mapP P)

theorem ι_inf : ι .infinity = 0 := rfl

theorem ι_add {P Q : Point Secp256k1.curve.F} (hP : OnC P) (hQ : OnC Q) :
    ι (Secp256k1.curve.add P Q) = ι P + ι Q := by
  unfold ι
  rw [mapP_add]
  exact toW_add _ no_root two_ne_zero' ((onCurve_iff P).mp hP) ((onCurve_iff Q).mp hQ)

theorem ι_neg {P : Point Secp256k1.curve.F} (hP : OnC P) : ι (Secp256k1.curve.neg P) = -ι P := by
  unfold ι
  rw [mapP_neg]
  exact toW_neg _ no_root two_ne_zero' ((onCurve_iff P).mp hP)

theorem ι_inj {P Q : Point Secp256k1.curve.F} (hP : OnC P) (hQ : OnC Q) (h : ι P = ι Q) : P = Q :=
  mapP_injective (toW_injective _ no_root two_ne_zero' ((onCurve_iff P).mp hP)
    ((onCurve_iff Q).mp hQ) h)

theorem onC_inf : OnC .infinity := rfl

/-- The specification's `smul k P` stays on the curve and is `k • P` in the group. -/
theorem smul_spec {P : Point Secp256k1.curve.F} (hP : OnC P) :
    ∀ k : Nat, OnC (Secp256k1.curve.smul k P) ∧ ι (Secp256k1.curve.smul k P) = k • ι P := by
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
      have ιtw : ι (Secp256k1.curve.add (Secp256k1.curve.smul (k / 2) P) (Secp256k1.curve.smul (k / 2) P)) =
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

theorem onC_smul {P : Point Secp256k1.curve.F} (hP : OnC P) (k : Nat) :
    OnC (Secp256k1.curve.smul k P) := (smul_spec hP k).1

theorem ι_smul {P : Point Secp256k1.curve.F} (hP : OnC P) (k : Nat) :
    ι (Secp256k1.curve.smul k P) = k • ι P := (smul_spec hP k).2

/-- `G` is on the curve. -/
theorem onC_g : OnC Secp256k1.curve.g := by decide +kernel

/-- `n G = O` in the group. -/
theorem n_smul_ιg : Secp256k1.n • ι Secp256k1.curve.g = 0 := by
  rw [← ι_smul onC_g, EccK256.Order.n_smul_g, ι_inf]

/-- `EccK256.BaseTable.dbl` in the group. -/
theorem dbl_spec {P : Point Secp256k1.curve.F} (hP : OnC P) :
    OnC (EccK256.BaseTable.dbl P) ∧ ι (EccK256.BaseTable.dbl P) = 2 • ι P :=
  ⟨onCurve_add hP hP, by rw [EccK256.BaseTable.dbl, ι_add hP hP, two_nsmul]⟩

/-- A row whose first entry is `Q` holds `(j + 1) Q` at `j`. -/
theorem row_entry {i : Nat} (hi : i < 33) (h0 : OnC (EccK256.BaseTable.entryPt i 0)) :
    ∀ j < 8, OnC (EccK256.BaseTable.entryPt i j) ∧
      ι (EccK256.BaseTable.entryPt i j) = (j + 1) • ι (EccK256.BaseTable.entryPt i 0) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨h0, by rw [zero_add, one_nsmul]⟩
  | succ j ih =>
    intro hj
    obtain ⟨hc, hι⟩ := ih (by omega)
    have h := (EccK256.BaseTable.rows_ok i hi).2 j (by show j < 8 - 1; omega)
    rw [← h]
    exact ⟨onCurve_add hc h0, by rw [ι_add hc h0, hι, ← succ_nsmul]⟩

/-- The first entry of row `i` is `256^i G`. -/
theorem row_first : ∀ i < 33, OnC (EccK256.BaseTable.entryPt i 0) ∧
    ι (EccK256.BaseTable.entryPt i 0) = 256 ^ i • ι Secp256k1.curve.g := by
  intro i
  induction i with
  | zero => intro _; rw [EccK256.BaseTable.first_ok]; exact ⟨onC_g, by rw [pow_zero, one_nsmul]⟩
  | succ i ih =>
    intro hi
    obtain ⟨hc, hι⟩ := ih (by omega)
    obtain ⟨h7, hι7⟩ := row_entry (by omega) hc 7 (by omega)
    rw [← EccK256.BaseTable.next_ok i (by show i < 33 - 1; omega)]
    obtain ⟨c1, e1⟩ := dbl_spec h7
    obtain ⟨c2, e2⟩ := dbl_spec c1
    obtain ⟨c3, e3⟩ := dbl_spec c2
    obtain ⟨c4, e4⟩ := dbl_spec c3
    obtain ⟨c5, e5⟩ := dbl_spec c4
    refine ⟨c5, ?_⟩
    rw [e5, e4, e3, e2, e1, hι7, hι]
    simp only [← mul_nsmul']
    congr 1
    rw [pow_succ]; ring

/-- The comb table's entries in the group: entry `j` of row `i` is `(j + 1) 256^i G`. -/
theorem base_entry {i j : Nat} (hi : i < 33) (hj : j < 8) :
    let e := (EccK256.BaseTable.basePoints[i]!)[j]!
    OnC (.affine (Fp.ofNat e.1) (Fp.ofNat e.2)) ∧
      ι (.affine (Fp.ofNat e.1) (Fp.ofNat e.2)) = ((j + 1) * 256 ^ i) • ι Secp256k1.curve.g := by
  obtain ⟨h0, hι0⟩ := row_first i hi
  obtain ⟨hc, hι⟩ := row_entry hi h0 j hj
  exact ⟨hc, by rw [mul_nsmul', ← hι0]; exact hι⟩

end EccK256.Curve
