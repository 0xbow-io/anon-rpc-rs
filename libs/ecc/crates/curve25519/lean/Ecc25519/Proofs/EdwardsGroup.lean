/-
The group of Edwards25519's points over `F = ZMod p` that the code's proofs use: the identity
`O = (0, 1)`, negation, and `[k]P` as `k` additions of `P`, with the laws that follow from
associativity (`CurveAssoc.addE_assoc`). `smul_spec` relates `[k]P` to the specification's
double-and-add `curve.smul`.
-/
import Ecc25519.Proofs.EdwardsSpec
import Ecc25519.Proofs.CurveAssoc

open Aeneas Aeneas.Std Result

namespace ecc_25519

open Ecc25519 Ecc25519.Edwards Ecc.Spec

/-- The identity `(0, 1)`. -/
def O : Pt := ⟨0, 1⟩

/-- `[k]P` as `k` additions of `P`. -/
def smulE : Nat → Pt → Pt
  | 0, _ => O
  | k + 1, P => addE dE (smulE k P) P

theorem onE_O : OnE dE O := by unfold OnE O; simp

theorem addE_O (P : Pt) : addE dE P O = P := by
  unfold addE O; simp

theorem O_addE (P : Pt) : addE dE O P = P := by rw [addE_comm, addE_O]

theorem addE_assoc' {P Q R : Pt} (hP : OnE dE P) (hQ : OnE dE Q) (hR : OnE dE R) :
    addE dE (addE dE P Q) R = addE dE P (addE dE Q R) :=
  addE_assoc dE_not_sq sqrt_neg_one two_ne_zero_F hP hQ hR

theorem onE_add' {P Q : Pt} (hP : OnE dE P) (hQ : OnE dE Q) : OnE dE (addE dE P Q) :=
  onE_add dE_not_sq sqrt_neg_one two_ne_zero_F hP hQ

theorem addE_negE {P : Pt} (hP : OnE dE P) : addE dE P (negE P) = O := by
  have hm := complete_sub dE_not_sq sqrt_neg_one two_ne_zero_F hP (onE_neg hP)
  unfold OnE at hP
  unfold addE negE O at *
  simp only at hm ⊢
  rw [EdwardsPoint.mk.injEq]
  refine ⟨by ring, ?_⟩
  rw [div_eq_one_iff_eq hm]
  linear_combination hP

theorem onE_smul {P : Pt} (hP : OnE dE P) : ∀ k, OnE dE (smulE k P)
  | 0 => onE_O
  | k + 1 => onE_add' (onE_smul hP k) hP

theorem smul_one (P : Pt) : smulE 1 P = P := by
  show addE dE O P = P
  exact O_addE P

theorem smul_add {P : Pt} (hP : OnE dE P) (a : Nat) :
    ∀ b, smulE (a + b) P = addE dE (smulE a P) (smulE b P)
  | 0 => by rw [Nat.add_zero]; exact (addE_O _).symm
  | b + 1 => by
    show addE dE (smulE (a + b) P) P = addE dE (smulE a P) (addE dE (smulE b P) P)
    rw [smul_add hP a b, addE_assoc' (onE_smul hP a) (onE_smul hP b) hP]

theorem smul_two (P : Pt) : smulE 2 P = addE dE P P := by
  show addE dE (addE dE O P) P = _
  rw [O_addE]

theorem smul_mul {P : Pt} (hP : OnE dE P) (b : Nat) :
    ∀ a, smulE (a * b) P = smulE a (smulE b P)
  | 0 => by rw [Nat.zero_mul]; rfl
  | a + 1 => by
    rw [Nat.succ_mul, smul_add hP, smul_mul hP b a]
    rfl

theorem smul_O : ∀ k, smulE k O = O
  | 0 => rfl
  | k + 1 => by show addE dE (smulE k O) O = O; rw [smul_O k, addE_O]

/-- The specification's double-and-add `[k]Q` is `k` additions of `Q`, for `Q` on the curve. -/
theorem smul_spec (Q : Ed25519.Point) (hQ : OnE dE (toPt Q)) :
    ∀ k, toPt (Ed25519.curve.smul k Q) = smulE k (toPt Q) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [EdwardsCurve.smul]
    split_ifs with h0 h1
    · rw [toPt_identity, h0]; rfl
    · rw [toPt_add, toPt_add, ih (k / 2) (by omega), ← smul_add (hQ), ← smul_one (toPt Q),
        smul_one, ← smul_one (toPt Q), smul_one]
      have : k / 2 + k / 2 = k - 1 := by omega
      rw [this]
      conv_rhs => rw [show k = (k - 1) + 1 by omega]
      rfl
    · rw [toPt_add, ih (k / 2) (by omega), ← smul_add hQ]
      congr 1
      omega

/-! ## The group of points on the curve -/

/-- A point on the curve. -/
abbrev CPt := { P : Pt // OnE dE P }

instance : Add CPt := ⟨fun a b => ⟨addE dE a.1 b.1, onE_add' a.2 b.2⟩⟩
instance : Zero CPt := ⟨⟨O, onE_O⟩⟩
instance : Neg CPt := ⟨fun a => ⟨negE a.1, onE_neg a.2⟩⟩

instance : AddCommGroup CPt where
  add_assoc a b c := Subtype.ext (addE_assoc' a.2 b.2 c.2)
  zero_add a := Subtype.ext (O_addE a.1)
  add_zero a := Subtype.ext (addE_O a.1)
  neg_add_cancel a := Subtype.ext (by
    show addE dE (negE a.1) a.1 = O
    rw [addE_comm]; exact addE_negE a.2)
  add_comm a b := Subtype.ext (addE_comm dE a.1 b.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

theorem CPt.add_val (a b : CPt) : (a + b).1 = addE dE a.1 b.1 := rfl
theorem CPt.neg_val (a : CPt) : (-a).1 = negE a.1 := rfl
theorem CPt.zero_val : (0 : CPt).1 = O := rfl

theorem CPt.nsmul_val (a : CPt) : ∀ n : Nat, (n • a).1 = smulE n a.1
  | 0 => by rw [zero_nsmul]; rfl
  | n + 1 => by rw [succ_nsmul, CPt.add_val, CPt.nsmul_val a n]; rfl

end ecc_25519
