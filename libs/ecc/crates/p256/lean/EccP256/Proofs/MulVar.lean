/-
`src/mul.rs`'s variable-base multiplication against the specification's `smul`.

`multiples` holds `0 P, P, …, 15 P`, and `mul_variable` runs Horner's rule over the 64 four-bit
windows of the canonical scalar, from the top: four doublings, then the table's entry for the next
window, which `lookup` reads by passing over every entry. The sums are taken in Mathlib's group of
points (`Curve.ι`), where they are multiples of `P`, so nothing here depends on the order of `P`.
-/
import EccP256.Proofs.MulBase

open Aeneas Aeneas.Std Result WP
open Ecc.Spec EccP384.Group EccP256.Curve

namespace ecc_p256

theorem getElem?_set_if {α : Type} (l : List α) (w j : Nat) (d : α) (hw : w < l.length) :
    (l.set w d)[j]? = if j = w then some d else l[j]? := by
  by_cases h : j = w
  · subst h; rw [ite_eq_left rfl, List.getElem?_set_self hw]
  · rw [ite_eq_right h, List.getElem?_set_ne (Ne.symm h)]

theorem get_of_some {α : Type} {l : List α} {i : Nat} {h : i < l.length} {e : α}
    (he : l[i]? = some e) : l[i] = e := by
  rw [List.getElem?_eq_getElem h] at he; exact Option.some.inj he

theorem window_entries_eq : mul.WINDOW_ENTRIES = ok 16#usize := by
  have h : mul.WINDOW_ENTRIES ⦃ r => r = 16#usize ⦄ := by
    unfold mul.WINDOW_ENTRIES
    rw [show mul.WINDOW_BITS = 4#usize by unfold mul.WINDOW_BITS; rfl]
    step as ⟨r, hr, _⟩
    case hy => rcases System.Platform.numBits_eq with h | h <;> simp [h]
    apply UScalar.eq_of_val_eq
    have h16 : (16#usize : Std.Usize).val = 16 := by simp
    rw [h16, hr, Usize.size_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨v, hv, hv'⟩ := eq_ok_of_spec h
  rw [hv, hv']

/-- Entry `j` of the table stands for `j P`. -/
def TabOk (P : Point P256.curve.F) (t : Array point.ProjectivePoint 16#usize) : Prop :=
  ∀ j : Nat, j < 16 → ∃ e, t.val[j]? = some e ∧ MultP P e (j : Int)

theorem multP_zero (P : Point P256.curve.F) {r : point.ProjectivePoint}
    (hr : PointRepr r .infinity) : MultP P r 0 :=
  ⟨_, hr, onC_inf, by rw [ι_inf]; exact (zero_zsmul _).symm⟩

/-- `add` on multiples of `P`. -/
theorem add_multP {P : Point P256.curve.F} {p q : point.ProjectivePoint} {y z : Int}
    (hp : MultP P p y) (hq : MultP P q z) :
    point.ProjectivePoint.add p q ⦃ r => MultP P r (y + z) ⦄ := by
  obtain ⟨Q, hQ, hQc, hQι⟩ := hp
  obtain ⟨R, hR, hRc, hRι⟩ := hq
  apply spec_mono (add_spec hQ hR hQc hRc)
  intro r hr
  exact ⟨_, hr, onCurve_add hQc hRc, by rw [ι_add hQc hRc, hQι, hRι, ← add_zsmul]⟩

theorem multP_one {P : Point P256.curve.F} {p : point.ProjectivePoint} (hp : PointRepr p P)
    (hP : OnC P) : MultP P p 1 := ⟨P, hp, hP, (one_zsmul _).symm⟩

theorem multiples_loop_spec (base : point.ProjectivePoint) (P : Point P256.curve.F)
    (hb : PointRepr base P) (hP : OnC P) (t : Array point.ProjectivePoint 16#usize)
    (m : Std.Usize) (hm1 : 1 ≤ m.val) (hm : m.val ≤ 16)
    (ht : ∀ j < m.val, ∃ e, t.val[j]? = some e ∧ MultP P e (j : Int)) :
    mul.multiples_loop base t m ⦃ r => TabOk P r ⦄ := by
  unfold mul.multiples_loop
  apply loop.spec_decr_nat
    (fun (s : Array point.ProjectivePoint 16#usize × Std.Usize) => 16 - s.2.val)
    (fun s => 1 ≤ s.2.val ∧ s.2.val ≤ 16 ∧
      ∀ j < s.2.val, ∃ e, s.1.val[j]? = some e ∧ MultP P e (j : Int))
  · rintro ⟨t, m⟩ ⟨hm1, hm, ht⟩
    simp only at hm1 hm ht ⊢
    unfold mul.multiples_loop.body
    rw [window_entries_eq, bind_ok]
    split
    · rename_i hlt
      have hm16 : m.val < 16 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨pp, hpp⟩
      obtain ⟨e, he, hem⟩ := ht i1.val (by omega)
      have hpe : pp = e := by rw [hpp]; exact get_of_some he
      subst hpe
      step with add_multP hem (multP_one hb hP) as ⟨pp1, S, hS, hSc, hSι⟩
      step as ⟨a, ha⟩
      step as ⟨m1, hm1'⟩
      refine ⟨by omega, by omega, fun j hj => ?_, by omega⟩
      rw [ha, Array.set_val_eq, getElem?_set_if _ _ _ _ (by rw [Array.length_eq]; scalar_tac)]
      by_cases hjm : j = m.val
      · rw [ite_eq_left hjm]
        refine ⟨pp1, rfl, ?_⟩
        rw [show (j : Int) = (i1.val : Int) + 1 by omega]
        exact ⟨S, hS, hSc, hSι⟩
      · rw [ite_eq_right hjm]; exact ht j (by omega)
    · rw [WP.spec_ok]
      have : m.val = 16 := by scalar_tac
      rw [this] at ht
      exact ht
  · exact ⟨hm1, hm, ht⟩

/-- `multiples` holds `0 P` to `15 P`. -/
theorem multiples_spec {base : point.ProjectivePoint} {P : Point P256.curve.F}
    (hb : PointRepr base P) (hP : OnC P) : mul.multiples base ⦃ r => TabOk P r ⦄ := by
  unfold mul.multiples
  step with identity_spec as ⟨pp, hpp⟩
  apply multiples_loop_spec base P hb hP _ 1#usize (by simp) (by simp)
  intro j hj
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  exact ⟨pp, by simp [Array.repeat], multP_zero P hpp⟩

/-- `lookup` reads entry `digit`. -/
theorem lookup_spec {P : Point P256.curve.F} {t : Array point.ProjectivePoint 16#usize}
    (ht : TabOk P t) (digit : Std.U64) (hd : digit.val < 16) :
    mul.lookup t digit ⦃ r => MultP P r (digit.val : Int) ⦄ := by
  unfold mul.lookup
  step with identity_spec as ⟨pp, hpp⟩
  unfold mul.lookup_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => 16 - s.2.val)
    (fun s => s.2.val ≤ 16 ∧ MultP P s.1 ((if digit.val < s.2.val then digit.val else 0 : Nat) : Int))
  · rintro ⟨out, e⟩ ⟨he, hout⟩
    simp only at he hout ⊢
    unfold mul.lookup_loop.body
    rw [window_entries_eq, bind_ok]
    split
    · rename_i hlt
      have he16 : e.val < 16 := by scalar_tac
      step as ⟨c, hc⟩
      step with _root_.ecc_field.choice_from_eq_spec c digit as ⟨hit, hhit, hhiti⟩
      step as ⟨a, ha⟩
      obtain ⟨ent, hent, hem⟩ := ht e.val he16
      have hae : a = ent := by rw [ha]; exact get_of_some hent
      subst hae
      obtain ⟨Q, hQ, hQc, hQι⟩ := hout
      obtain ⟨R, hR, hRc, hRι⟩ := hem
      step with select_spec hQ hR hit hhit as ⟨out1, hout1⟩
      step as ⟨e1, he1⟩
      have hcv : c.val = e.val := by
        rw [hc]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      refine ⟨by omega, ?_, by omega⟩
      by_cases hh : hit.val = 0
      · have hne : digit.val ≠ e.val := fun h =>
          (hhiti.mpr (UScalar.eq_of_val_eq (by rw [hcv, h]))) hh
        rw [ite_eq_left hh] at hout1
        refine ⟨Q, hout1, hQc, hQι.trans ?_⟩
        congr 2
        split <;> split <;> omega
      · have heq : digit.val = e.val := by rw [← hcv, hhiti.mp hh]
        rw [ite_eq_right hh] at hout1
        refine ⟨R, hout1, hRc, hRι.trans ?_⟩
        rw [ite_eq_left (by omega), heq]
    · rw [WP.spec_ok]
      have : e.val = 16 := by scalar_tac
      rw [this, ite_eq_left hd] at hout
      exact hout
  · refine ⟨by simp, ?_⟩
    simpa using multP_zero P hpp

theorem n_lt256 : P256.n < 2^256 := by decide +kernel

/-- **`mul_variable` is the specification's `k P`** for every point `P` of the curve. -/
theorem mul_variable_spec {base : point.ProjectivePoint} {P : Point P256.curve.F}
    (hb : PointRepr base P) (hP : OnC P)
    (k : _root_.ecc_field.element.Fe field.ScalarField 4#usize) (a : P256.Fn) (hk : ReprS k a) :
    mul.mul_variable base k ⦃ r => PointRepr r (P256.curve.smul a.val P) ⦄ := by
  unfold mul.mul_variable
  step with multiples_spec hb hP as ⟨t, ht⟩
  step with to_canonicalS k a hk as ⟨v, hv⟩
  step with identity_spec as ⟨pp, hpp⟩
  rw [windows_eq, bind_ok]
  have hfin : ∀ r, MultP P r ((a.val / 16^0 : Nat) : Int) →
      PointRepr r (P256.curve.smul a.val P) := by
    rintro r ⟨R, hR, hRc, hRι⟩
    have : R = P256.curve.smul a.val P := by
      apply ι_inj hRc (onC_smul hP _)
      rw [hRι, ι_smul hP, pow_zero, Nat.div_one, natCast_zsmul]
    rwa [← this]
  unfold mul.mul_variable_loop
  apply loop.spec_decr_nat (fun (s : point.ProjectivePoint × Std.Usize) => s.2.val)
    (fun s => s.2.val ≤ 64 ∧ MultP P s.1 ((a.val / 16^s.2.val : Nat) : Int))
  · rintro ⟨acc, w⟩ ⟨hw, hacc⟩
    simp only at hw hacc ⊢
    unfold mul.mul_variable_loop.body
    split
    · step as ⟨w1, hw1⟩
      step with double_window_spec acc _ hacc as ⟨acc1, S1, hS1, hS1c, hS1ι⟩
      step with window_of_spec v w1 (by scalar_tac) as ⟨d, hd⟩
      step with lookup_spec ht d (by rw [hd]; exact Nat.mod_lt _ (by norm_num)) as ⟨e, S2, hS2, hS2c, hS2ι⟩
      step with add_multP ⟨S1, hS1, hS1c, hS1ι⟩ ⟨S2, hS2, hS2c, hS2ι⟩ as
        ⟨acc2, S3, hS3, hS3c, hS3ι⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have h : (16 * ((a.val / 16^w.val : Nat) : Int) + (d.val : Int)) =
          ((a.val / 16^w1.val : Nat) : Int) := by
        rw [hd, hv, show w.val = w1.val + 1 by scalar_tac, pow_succ, ← Nat.div_div_eq_div_mul]
        have := Nat.div_add_mod (a.val / 16^w1.val) 16
        exact_mod_cast this
      rw [← h]; exact ⟨S3, hS3, hS3c, hS3ι⟩
    · rw [WP.spec_ok]
      have : w.val = 0 := by scalar_tac
      rw [this] at hacc
      exact hfin _ hacc
  · refine ⟨by simp, ?_⟩
    have h0 : a.val / 16^(64#usize : Std.Usize).val = 0 := by
      apply Nat.div_eq_of_lt
      have h := lt_trans a.isLt n_lt256
      calc a.val < 2^256 := h
        _ = 16^(64#usize : Std.Usize).val := by norm_num
    rw [h0]
    exact multP_zero P hpp

end ecc_p256
