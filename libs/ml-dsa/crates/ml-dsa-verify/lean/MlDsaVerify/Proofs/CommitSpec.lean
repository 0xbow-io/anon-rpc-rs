/-
The specification facts behind the commitment `w₁'` (FIPS 204 Algorithm 8 lines 9 to 12): NTT⁻¹
commutes with a scalar factor, UseHint's range, and w1Encode row by row.
-/
import MlDsaVerify.Proofs.ExpandSpec
import MlDsaVerify.Proofs.NttSpec
import MlDsaVerify.Proofs.Zq
import MlDsa.Spec.Rounding
import MlDsa.Spec.Encode
import Mathlib.Tactic.SplitIfs

open MlDsa.Spec

namespace MlDsaVerify

/-! ## NTT⁻¹ of a multiple -/

theorem zq_mul_add (c a b : Zq) : c * a + c * b = c * (a + b) := by
  rw [← toZq_natCast c, ← toZq_natCast a, ← toZq_natCast b]
  simp only [← toZq_mul, ← toZq_add, Int.mul_add]

theorem zq_mul_sub (c a b : Zq) : c * a - c * b = c * (a - b) := by
  rw [← toZq_natCast c, ← toZq_natCast a, ← toZq_natCast b]
  simp only [← toZq_mul, ← toZq_sub, Int.mul_sub]

theorem zq_mul_left_comm (z c a : Zq) : z * (c * a) = c * (z * a) := by
  rw [← toZq_natCast c, ← toZq_natCast a, ← toZq_natCast z]
  simp only [← toZq_mul, Int.mul_left_comm]

/-- `c · b`, coefficient by coefficient. -/
def scale (c : Zq) (b : Poly) : Poly := b.map (c * ·)

theorem scale_get (c : Zq) (b : Poly) (j : Nat) : (scale c b)[j]! = c * b[j]! := by
  by_cases h : j < 256
  · simp [scale, h]
  · rw [getElem!_neg (scale c b) j h, getElem!_neg b j h]
    exact (Fin.mul_zero c).symm

theorem scale_set (c : Zq) (b : Poly) (j : Nat) (x : Zq) :
    (scale c b).set! j (c * x) = scale c (b.set! j x) := by
  apply Vector.ext
  intro i hi
  simp only [scale, Vector.getElem_map, Vector.getElem_set!]
  split <;> rfl

theorem gs_scale (c z : Zq) (len : Nat) (b : Poly) (j : Nat) :
    gs z len (scale c b) j = scale c (gs z len b j) := by
  simp only [gs, scale_get, zq_mul_add, scale_set, zq_mul_sub, zq_mul_left_comm]

theorem foldl_scale {β : Type} (c : Zq) (f : Poly × Nat → β → Poly × Nat)
    (h : ∀ st s, f (scale c st.1, st.2) s = (scale c (f st s).1, (f st s).2)) (l : List β)
    (st : Poly × Nat) :
    l.foldl f (scale c st.1, st.2) = (scale c (l.foldl f st).1, (l.foldl f st).2) := by
  induction l generalizing st with
  | nil => rfl
  | cons s l ih => rw [List.foldl_cons, List.foldl_cons, h, ih]

theorem invBlock_scale (c : Zq) (len : Nat) (st : Poly × Nat) (s : Nat) :
    invBlock len (scale c st.1, st.2) s =
      (scale c (invBlock len st s).1, (invBlock len st s).2) := by
  unfold invBlock
  dsimp only
  generalize List.range' (2 * len * s) len = l
  generalize st.1 = b
  congr 1
  induction l generalizing b with
  | nil => rfl
  | cons j l ih => rw [List.foldl_cons, List.foldl_cons, gs_scale, ih]

/-- `NTT⁻¹(c · w) = c · NTT⁻¹(w)`. -/
theorem nttInv_scale (c : Zq) (w : Poly) : NTTInv (scale c w) = scale c (NTTInv w) := by
  rw [NTTInv_eq, NTTInv_eq]
  have h := foldl_scale c invLayer
    (fun st s => foldl_scale c _ (fun st s => invBlock_scale c _ st s) _ st)
    (List.range' 0 8) (w, 256)
  rw [show ((scale c w, 256) : Poly × Nat) = (scale c (w, 256).1, (w, 256).2) from rfl, h]
  apply Vector.ext
  intro i hi
  simp only [scale, Vector.getElem_map, zq_mul_left_comm]

/-! ## UseHint's range -/

theorem useHint_range (γ : Nat) (hγ : γ = 95232 ∨ γ = 261888) (h : Bool) (r : Zq) :
    0 ≤ UseHint γ h r ∧ UseHint γ h r < (((q - 1) / (2 * γ) : Nat) : Int) := by
  have hr := r.isLt
  have hd : 0 ≤ (Decompose γ r).1 ∧ (Decompose γ r).1 < (((q - 1) / (2 * γ) : Nat) : Int) := by
    simp only [q] at hr
    have key : ∃ r₀ : Int, modPM (modNat r.val q) (2 * γ) = r₀ ∧ -(γ : Int) < r₀ ∧ r₀ ≤ γ ∧
        ((r.val : Int) - r₀) % (2 * γ) = 0 := by
      refine ⟨_, rfl, ?_⟩
      rcases hγ with rfl | rfl <;>
      · simp only [modNat, modPM, q]
        push_cast
        split_ifs <;> omega
    obtain ⟨r₀, e, h1, h2, h3⟩ := key
    have hm : modNat r.val q = r.val := by simp only [modNat, q]; push_cast; omega
    rw [hm] at e
    simp only [Decompose, hm, e, q]
    rcases hγ with rfl | rfl <;>
    · split_ifs with hne
      · constructor <;> norm_num
      · push_cast at h1 h2 h3 hne ⊢
        constructor <;> omega
  simp only [UseHint]
  have hm : 0 < (((q - 1) / (2 * γ) : Nat) : Int) := by rcases hγ with rfl | rfl <;> decide
  split
  · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
  · split
    · exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
    · exact hd

/-! ## w1Encode -/

/-- `f 0 ‖ … ‖ f (n - 1)`. -/
def catTo (f : Nat → Bytes) : Nat → Bytes
  | 0 => []
  | n + 1 => catTo f n ++ f n

theorem catTo_iter (f : Nat → Bytes) (n : Nat) :
    iter (fun i (w : Bytes) => w ++ f i) 0 n [] = catTo f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ', ih, Nat.zero_add]; rfl

theorem w1Encode_eq (P : ParamSet) (w : IntPolyVec) :
    w1Encode P w = catTo (fun i => SimpleBitPack w[i]! ((q - 1) / (2 * P.γ₂) - 1)) P.k := by
  rw [← catTo_iter]
  simp only [w1Encode, Id.run, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact forIn_yield _ _ _ _

end MlDsaVerify
