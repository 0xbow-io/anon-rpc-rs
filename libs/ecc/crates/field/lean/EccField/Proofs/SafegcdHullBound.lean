/-
The 590-step and 885-step bounds from the hull checks: the port of Bernstein's hull-light proof, as HOL Light
checks it in `DIVSTEP_ENDTOEND_BITS_SIMPLE` (jrh13/hol-light, Divstep/, 709290c7), in its rational
form. A run of division steps is a sequence `(i n, f n, g n)` with `delta = i + 1/2`. `W i` is a
polygon for each `i`, built from the two stable hulls `H0` and `H1`; after `n` steps from a start
inside `u H1`, `(f n, g n) / (u s^n)` lies in `W (i n)`. A nonzero integer point in `W i` for
`i ≥ 0` needs `u s^n` above a lattice constant, so `g` reaches 0 within the steps where `u s^n`
drops below it.
-/
import EccField.Proofs.SafegcdHull

namespace ecc_field.Hull

theorem mem_eq {cs : Cs} {a b a' b' : ℚ} (h : Mem cs a b) (ha : a = a') (hb : b = b') :
    Mem cs a' b' := ha ▸ hb ▸ h

/-! ## Convexity -/

theorem H1_nonneg : ∀ c ∈ H1, 0 ≤ c.2.2 := by decide +kernel

/-- `H1` holds the origin and is convex, so it holds `t p` for `p` in it and `0 ≤ t ≤ 1`. -/
theorem H1_shrink {x y t : ℚ} (h : Mem H1 x y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Mem H1 (t * x) (t * y) := by
  intro c hc
  have h1 := h c hc
  have h2 : (0 : ℚ) ≤ c.2.2 := by exact_mod_cast H1_nonneg c hc
  have h3 := mul_le_mul_of_nonneg_left h1 ht0
  nlinarith

theorem mem_hconvex {cs : Cs} {x0 x1 y t : ℚ} (h0 : Mem cs x0 y) (h1 : Mem cs x1 y) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : Mem cs ((1 - t) * x0 + t * x1) y := by
  intro c hc
  have k0 := mul_le_mul_of_nonneg_left (h0 c hc) (sub_nonneg.mpr ht1)
  have k1 := mul_le_mul_of_nonneg_left (h1 c hc) ht0
  nlinarith

/-! ## The inclusions in the forms the transitions use -/

theorem T0 {x y : ℚ} (h : Mem H0 x y) : Mem H1 (x / s) (y / (2 * s)) := by
  refine mem_eq (t0_holds x y h) ?_ ?_ <;> simp [t0]
  field_simp [s_ne]

theorem T1 {x y : ℚ} (h : Mem H0 x y) : Mem H1 (x / s) ((y + x) / (2 * s)) := by
  refine mem_eq (t1_holds x y h) ?_ ?_ <;> simp [t1]
  field_simp [s_ne]
  ring

theorem T3 {x y : ℚ} (h : Mem H1 x y) : Mem H1 (y / s) ((y - x) / (2 * s)) := by
  refine mem_eq (t3_holds x y h) ?_ ?_ <;> simp [t3]
  field_simp [s_ne]
  ring

theorem T5 {x y : ℚ} (h : Mem H1 x y) : Mem H0 (y / (2 * s ^ 2)) ((y - 2 * x) / (4 * s ^ 2)) := by
  refine mem_eq (t5_holds x y h) ?_ ?_ <;> simp [t5] <;> field_simp [s_ne] <;> ring

theorem Tm2 {x y : ℚ} (h : Mem H1 x y) : Mem H0 (y / (4 * s ^ 4)) ((y - 4 * x) / (16 * s ^ 4)) := by
  refine mem_eq (tm2_holds x y h) ?_ ?_ <;> simp [tm2] <;> field_simp [s_ne] <;> ring

theorem Tm1 {x y : ℚ} (h : Mem H1 x y) :
    Mem H0 (y / (4 * s ^ 4)) ((3 * y - 4 * x) / (16 * s ^ 4)) := by
  refine mem_eq (tm1_holds x y h) ?_ ?_ <;> simp [tm1] <;> field_simp [s_ne] <;> ring

/-- The two scaled inclusions without their `33/32`: `H1` is convex, so it holds `32/33` of a
point of `H1`. -/
theorem Tm4 {x y : ℚ} (h : Mem H1 x y) : Mem H1 ((x / 2 + y / 16) / s ^ 2) (y / 2 / s ^ 2) := by
  have h' := tm4_holds _ _ (H1_shrink h (t := 32 / 33) (by norm_num) (by norm_num))
  refine mem_eq h' ?_ ?_ <;> simp [tm4] <;> field_simp [s_ne] <;> ring

theorem Tm3 {x y : ℚ} (h : Mem H1 x y) : Mem H1 ((x / 2 - y / 16) / s ^ 2) (y / 2 / s ^ 2) := by
  have h' := tm3_holds _ _ (H1_shrink h (t := 32 / 33) (by norm_num) (by norm_num))
  refine mem_eq h' ?_ ?_ <;> simp [tm3] <;> field_simp [s_ne] <;> ring

/-- Between the two: any shear coefficient `c` with `|c| ≤ 1/16`. -/
theorem Tmix {x y c : ℚ} (h : Mem H1 x y) (hc : |c| ≤ 1 / 16) :
    Mem H1 ((x / 2 + c * y) / s ^ 2) (y / 2 / s ^ 2) := by
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have := mem_hconvex (Tm4 h) (Tm3 h) (t := (1 - 16 * c) / 2) (by linarith) (by linarith)
  refine mem_eq this ?_ rfl
  field_simp [s_ne]
  ring

/-! ## The polygons `W i` and their transitions -/

/-- hull-light's `divsteps_W`: where `(f, g) / (u s^n)` lies after `n` steps with `i n = i`.
`i = -1` is `H0`; `i ≥ 0` and `i ≤ -2` are linear images of `H1`, shrunk by `32/33` from `3` and
from `-3` on, which is the slack the `33/32` inclusions spend. -/
def W : ℤ → ℚ → ℚ → Prop
  | .ofNat k, x, y =>
    if k ≤ 2 then Mem H1 (x * s ^ k) (y * (2 * s) ^ k)
    else Mem H1 (32 / 33 * x * s ^ k) (32 / 33 * y * (2 * s) ^ k)
  | .negSucc 0, x, y => Mem H0 x y
  | .negSucc 1, x, y => Mem H1 ((x - 2 * y) * s ^ 3) (4 * x * s ^ 3)
  | .negSucc (m + 2), x, y =>
    Mem H1 (32 / 33 * (x - 2 * y) * s ^ (m + 4)) (32 / 33 * x * s ^ (m + 4) * 2 ^ (m + 3))

theorem negSucc_succ (m : Nat) : Int.negSucc (m + 1) + 1 = Int.negSucc m := by
  rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring

/-- The step that halves `g`. -/
theorem W_half : ∀ (i : ℤ) (x y : ℚ), W i x y → W (i + 1) (x / s) (y / (2 * s))
  | .ofNat k, x, y, h => by
    show W (.ofNat (k + 1)) _ _
    simp only [W] at h ⊢
    by_cases hk : k ≤ 2
    · simp only [hk, ↓reduceIte] at h
      by_cases hk1 : k + 1 ≤ 2
      · simp only [hk1, ↓reduceIte]
        refine mem_eq h ?_ ?_ <;> field_simp [s_ne] <;> ring
      · simp only [hk1, ↓reduceIte]
        refine mem_eq (H1_shrink h (t := 32 / 33) (by norm_num) (by norm_num)) ?_ ?_ <;>
          field_simp [s_ne] <;> ring
    · simp only [hk, ↓reduceIte] at h
      split_ifs with hk1
      · omega
      · refine mem_eq h ?_ ?_ <;> field_simp [s_ne] <;> ring
  | .negSucc 0, x, y, h => by
    show W (.ofNat 0) _ _
    simp only [W, (by norm_num : (0 : Nat) ≤ 2), ↓reduceIte, pow_zero, mul_one]
    exact T0 h
  | .negSucc 1, x, y, h => by
    rw [negSucc_succ]
    simp only [W] at h ⊢
    refine mem_eq (Tm2 h) ?_ ?_ <;> field_simp [s_ne]
    ring
  | .negSucc 2, x, y, h => by
    rw [negSucc_succ]
    simp only [W] at h ⊢
    refine mem_eq (tm4_holds _ _ h) ?_ ?_ <;> simp [tm4] <;> field_simp [s_ne] <;> ring
  | .negSucc (m + 3), x, y, h => by
    rw [negSucc_succ]
    simp only [W] at h ⊢
    have hc : |(1 / 2 ^ (m + 5) : ℚ)| ≤ 1 / 16 := by
      rw [abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num)
        (by calc (16 : ℚ) = 2 ^ 4 := by norm_num
                _ ≤ 2 ^ (m + 5) := pow_le_pow_right₀ (by norm_num) (by omega))
    refine mem_eq (Tmix h hc) ?_ ?_ <;> field_simp [s_ne] <;> ring

/-- The step that adds `f` to an odd `g`, for `i < 0`. -/
theorem W_add : ∀ (i : ℤ) (x y : ℚ), i < 0 → W i x y → W (i + 1) (x / s) ((y + x) / (2 * s))
  | .ofNat k, _, _, hi, _ => absurd hi (Int.not_lt.mpr (Int.natCast_nonneg k))
  | .negSucc 0, x, y, _, h => by
    show W (.ofNat 0) _ _
    simp only [W, (by norm_num : (0 : Nat) ≤ 2), ↓reduceIte, pow_zero, mul_one]
    exact T1 h
  | .negSucc 1, x, y, _, h => by
    rw [negSucc_succ]
    simp only [W] at h ⊢
    refine mem_eq (Tm1 h) ?_ ?_ <;> field_simp [s_ne]
    ring
  | .negSucc 2, x, y, _, h => by
    rw [negSucc_succ]
    simp only [W] at h ⊢
    refine mem_eq (tm3_holds _ _ h) ?_ ?_ <;> simp [tm3] <;> field_simp [s_ne] <;> ring
  | .negSucc (m + 3), x, y, _, h => by
    rw [negSucc_succ]
    simp only [W] at h ⊢
    have hc : |(-1 / 2 ^ (m + 5) : ℚ)| ≤ 1 / 16 := by
      rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num)
        (by calc (16 : ℚ) = 2 ^ 4 := by norm_num
                _ ≤ 2 ^ (m + 5) := pow_le_pow_right₀ (by norm_num) (by omega))
    refine mem_eq (Tmix h hc) ?_ ?_ <;> field_simp [s_ne] <;> ring

/-- The step that swaps `f` and an odd `g` and subtracts, for `i ≥ 0`. -/
theorem W_swap : ∀ (k : Nat) (x y : ℚ), W (.ofNat k) x y → W (-(.ofNat k)) (y / s) ((y - x) / (2 * s))
  | 0, x, y, h => by
    show W (.ofNat 0) _ _
    simp only [W, (by norm_num : (0 : Nat) ≤ 2), ↓reduceIte, pow_zero, mul_one] at h ⊢
    exact T3 h
  | 1, x, y, h => by
    show W (.negSucc 0) _ _
    simp only [W, (by norm_num : (1 : Nat) ≤ 2), ↓reduceIte, pow_one] at h ⊢
    refine mem_eq (T5 h) ?_ ?_ <;> field_simp [s_ne]
    ring
  | 2, x, y, h => by
    show W (.negSucc 1) _ _
    simp only [W, le_refl, ↓reduceIte] at h ⊢
    refine mem_eq h ?_ ?_ <;> field_simp [s_ne] <;> ring
  | m + 3, x, y, h => by
    show W (.negSucc (m + 2)) _ _
    simp only [W] at h ⊢
    refine mem_eq h ?_ ?_ <;> field_simp [s_ne] <;> ring

theorem W_eq {i : ℤ} {a b a' b' : ℚ} (h : W i a b) (ha : a = a') (hb : b = b') : W i a' b' :=
  ha ▸ hb ▸ h

/-! ## Runs of division steps -/

/-- One division step on `(i, f, g)`, `delta = i + 1/2`, in hull-light's form: halve an even `g`;
for odd `g`, add `f` to it where `i < 0`, else swap `f` and `g` and subtract. Each branch then
halves `g`. The first branch may stand for any step, which only weakens the hypothesis. -/
def Step (i f g i' f' g' : ℤ) : Prop :=
  (i' = i + 1 ∧ f' = f ∧ 2 * g' = g) ∨ (i < 0 ∧ i' = i + 1 ∧ f' = f ∧ 2 * g' = g + f) ∨
    (0 ≤ i ∧ i' = -i ∧ f' = g ∧ 2 * g' = g - f)

theorem half_cast {g g' : ℤ} (h : 2 * g' = g) : (g' : ℚ) = g / 2 := by
  have := congrArg (Int.cast : ℤ → ℚ) h; push_cast at this; linarith

/-- hull-light's `iteration_stability`: from a start in `u H1`, every step stays in `W`. -/
theorem stability (i f g : ℕ → ℤ) (u : ℚ) (hu : 0 < u) (hi0 : i 0 = 0)
    (hstep : ∀ n, Step (i n) (f n) (g n) (i (n + 1)) (f (n + 1)) (g (n + 1)))
    (h0 : Mem H1 (f 0 / u) (g 0 / u)) :
    ∀ n, W (i n) (f n / (u * s ^ n)) (g n / (u * s ^ n))
  | 0 => by
    rw [hi0]
    show W (.ofNat 0) _ _
    simp only [W, (by norm_num : (0 : Nat) ≤ 2), ↓reduceIte, pow_zero, mul_one]
    exact h0
  | n + 1 => by
    have ih := stability i f g u hu hi0 hstep h0 n
    have hsn : s ^ (n + 1) = s ^ n * s := pow_succ s n
    have hsp : 0 < s ^ n := pow_pos s_pos n
    rcases hstep n with ⟨hi, hf, hg⟩ | ⟨hneg, hi, hf, hg⟩ | ⟨hpos, hi, hf, hg⟩
    · rw [hi]
      refine W_eq (W_half _ _ _ ih) ?_ ?_
      · rw [hf, hsn]; field_simp
      · rw [half_cast hg, hsn]; field_simp
    · rw [hi]
      refine W_eq (W_add _ _ _ hneg ih) ?_ ?_
      · rw [hf, hsn]; field_simp
      · rw [(by have := congrArg (Int.cast : ℤ → ℚ) hg; push_cast at this; linarith :
          (g (n + 1) : ℚ) = (g n + f n) / 2), hsn]
        field_simp
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [hk] at ih hi
      rw [hi]
      refine W_eq (W_swap k _ _ ih) ?_ ?_
      · rw [hf, hsn]; field_simp
      · rw [(by have := congrArg (Int.cast : ℤ → ℚ) hg; push_cast at this; linarith :
          (g (n + 1) : ℚ) = (g n - f n) / 2), hsn]
        field_simp

/-! ## Lattice points -/

/-- hull-light's `latticescale`: a nonzero integer point `(x, y)` in `W i (x/t) (y/t)` with
`i ≥ 0` needs `t s^i > L`. -/
def L : ℚ := 3047 / 2048

/-- `H1` lies in the box `|x| ≤ 8193/8192`, `|y| ≤ 379/512`. -/
theorem H1_box {a b : ℚ} (h : Mem H1 a b) : |a| ≤ 8193 / 8192 ∧ |b| ≤ 379 / 512 := by
  have hb := outer_holds a b h
  simp only [outer, Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add,
    pow_zero, mul_one, div_one] at hb
  have h1 := hb (8192, 0, 8193) (by simp [box])
  have h2 := hb (-8192, 0, 8193) (by simp [box])
  have h3 := hb (0, 512, 379) (by simp [box])
  have h4 := hb (0, -512, 379) (by simp [box])
  push_cast at h1 h2 h3 h4
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Some constraint of `H1` excludes `(X, Y) / den`. -/
def violates (X Y den : ℤ) : Bool := H1.any fun c => decide (c.2.2 * den < c.1 * X + c.2.1 * Y)

theorem not_mem_of_violates {X Y den : ℤ} (hd : 0 < den) (h : violates X Y den = true) :
    ¬ Mem H1 (X / den) (Y / den) := by
  obtain ⟨c, hc, hv⟩ := List.any_eq_true.mp h
  intro hm
  have h1 := hm c hc
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  have hv' : (c.2.2 : ℚ) * den < c.1 * X + c.2.1 * Y := by exact_mod_cast of_decide_eq_true hv
  have key : (c.1 : ℚ) * (X / den) + c.2.1 * (Y / den) = (c.1 * X + c.2.1 * Y) / den := by
    field_simp
  rw [key, div_le_iff₀ hd'] at h1
  linarith

/-- Every point `(x Xn, y Yn) / den` with `|x| ≤ Kx`, `|y| ≤ Ky` and `y ≠ 0` lies outside `H1`. -/
def latticeCheck (Xn Yn den : ℤ) (Kx Ky : Nat) : Bool :=
  (List.range (2 * Kx + 1)).all fun a => (List.range (2 * Ky + 1)).all fun b =>
    ((b : ℤ) - Ky == 0) || violates (((a : ℤ) - Kx) * Xn) (((b : ℤ) - Ky) * Yn) den

theorem abs_lt_of_box {x : ℤ} {X B : ℚ} {K : Nat} (hX : 0 < X) (hb : |x * X| ≤ B)
    (hK : B < (K + 1) * X) : |x| ≤ K := by
  rw [abs_mul, abs_of_pos hX] at hb
  have : ((|x| : ℤ) : ℚ) < K + 1 := by
    push_cast; by_contra hc; nlinarith [le_of_not_gt hc]
  have : (|x| : ℤ) < K + 1 := by exact_mod_cast this
  omega

theorem lattice_small {Xn Yn den : ℤ} {Kx Ky : Nat} (hc : latticeCheck Xn Yn den Kx Ky = true)
    (hd : 0 < den) (hX : 0 < Xn) (hY : 0 < Yn) (hbx : (8193 / 8192 : ℚ) < (Kx + 1) * (Xn / den))
    (hby : (379 / 512 : ℚ) < (Ky + 1) * (Yn / den)) {x y : ℤ} (hy : y ≠ 0)
    (h : Mem H1 (x * (Xn / den)) (y * (Yn / den))) : False := by
  have hd' : (0 : ℚ) < den := by exact_mod_cast hd
  obtain ⟨hbx', hby'⟩ := H1_box h
  have hx := abs_lt_of_box (div_pos (by exact_mod_cast hX) hd') hbx' hbx
  have hy' := abs_lt_of_box (div_pos (by exact_mod_cast hY) hd') hby' hby
  rw [abs_le] at hx hy'
  simp only [latticeCheck, List.all_eq_true, List.mem_range] at hc
  have := hc (x + Kx).toNat (by omega) (y + Ky).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
  simp only [add_sub_cancel_right, Bool.or_eq_true, beq_iff_eq, hy, false_or] at this
  apply not_mem_of_violates hd this
  push_cast
  refine mem_eq h ?_ ?_ <;> ring

theorem two_s_sq : 1 ≤ 2 * s ^ 2 := by unfold s; norm_num

/-- For `i ≥ 2` the box alone leaves no room: `|y|` would be below 1. -/
theorem lattice_big {k : Nat} (hk : 2 ≤ k) {y : ℤ} (hy : y ≠ 0) {a : ℚ}
    (h : Mem H1 a (32 / 33 * y * (2 * s ^ 2) ^ k / L)) : False := by
  have hb := (H1_box h).2
  have hq : (2 * s ^ 2) ^ 2 ≤ (2 * s ^ 2) ^ k := pow_le_pow_right₀ two_s_sq hk
  have hq0 : 0 < (2 * s ^ 2) ^ 2 := by have := s_pos; positivity
  have hy1 : (1 : ℚ) ≤ |(y : ℚ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hy
  have hnum : (379 / 512 : ℚ) < 32 / 33 * (2 * s ^ 2) ^ 2 / L := by unfold s L; norm_num
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 32 / 33),
    abs_of_pos (pow_pos (by have := s_pos; positivity) k : (0 : ℚ) < (2 * s ^ 2) ^ k),
    abs_of_pos (by unfold L; norm_num : (0 : ℚ) < L)] at hb
  have hL : (0 : ℚ) < L := by unfold L; norm_num
  rw [div_le_iff₀ hL] at hb
  rw [lt_div_iff₀ hL] at hnum
  nlinarith

theorem shrink_by {x y t : ℚ} (ht : 0 < t) (htL : t ≤ L) (h : Mem H1 x y) :
    Mem H1 (t / L * x) (t / L * y) :=
  H1_shrink h (div_nonneg ht.le (by unfold L; norm_num)) (by rw [div_le_one (by unfold L; norm_num)]; exact htL)

/-- hull-light's `latticetheorem`. -/
theorem lattice (k : Nat) {x y : ℤ} (hy : y ≠ 0) {t : ℚ} (ht : 0 < t)
    (h : W (.ofNat k) (x / t) (y / t)) : L < t * s ^ k := by
  by_contra hle
  replace hle := le_of_not_gt hle
  have hts : 0 < t * s ^ k := mul_pos ht (pow_pos s_pos k)
  match k, h, hle, hts with
  | 0, h, hle, _ =>
    simp only [W, (by norm_num : (0 : Nat) ≤ 2), ↓reduceIte, pow_zero, mul_one] at h hle
    have := shrink_by ht hle h
    refine lattice_small (x := x) (y := y) (Xn := 2048) (Yn := 2048) (den := 3047) (Kx := 1) (Ky := 1)
      (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hy (mem_eq this ?_ ?_)
    · unfold L; push_cast; field_simp
    · unfold L; push_cast; field_simp
  | 1, h, hle, hts =>
    simp only [W, (by norm_num : (1 : Nat) ≤ 2), ↓reduceIte, pow_one] at h hle hts
    have := shrink_by hts hle h
    refine lattice_small (x := x) (y := y) (Xn := sN ^ 2 * 2048) (Yn := 2 * sN ^ 2 * 2048) (den := sD ^ 2 * 3047)
      (Kx := 2) (Ky := 1) (by decide +kernel) (by unfold sD; norm_num) (by unfold sN; norm_num)
      (by unfold sN; norm_num) (by unfold sN sD; norm_num) (by unfold sN sD; norm_num)
      hy (mem_eq this ?_ ?_)
    · unfold L s sN sD; push_cast; field_simp; ring
    · unfold L s sN sD; push_cast; field_simp; ring
  | k + 2, h, hle, hts =>
    have h' : Mem H1 (32 / 33 * (x / t) * s ^ (k + 2)) (32 / 33 * (y / t) * (2 * s) ^ (k + 2)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [W, le_refl, ↓reduceIte] at h
        exact mem_eq (H1_shrink h (t := 32 / 33) (by norm_num) (by norm_num)) (by ring) (by ring)
      · simp only [W] at h
        split_ifs at h with hk2
        · omega
        · exact h
    have := shrink_by hts hle h'
    refine lattice_big (k := k + 2) (by omega) hy (mem_eq this rfl ?_)
    rw [mul_pow]
    field_simp
    ring

/-! ## The size bound and the end-to-end theorem -/

/-- The steps the lattice bound looks ahead: `i` for `i ≥ 0`, else `-i - 1`. -/
def ahead (i : ℤ) : Nat := if i < 0 then (-i - 1).toNat else i.toNat

/-- hull-light's `iteration_sizebound`: while `g` stays nonzero, `u s^(m + ahead (i m))` stays
above the lattice constant. -/
theorem sizebound (i f g : ℕ → ℤ) (u : ℚ) (hu : 0 < u) (hi0 : i 0 = 0)
    (hstep : ∀ n, Step (i n) (f n) (g n) (i (n + 1)) (f (n + 1)) (g (n + 1)))
    (h0 : Mem H1 (f 0 / u) (g 0 / u)) :
    ∀ m, (∀ n ≤ m, g n ≠ 0) → L < u * s ^ (m + ahead (i m)) := by
  have hW := stability i f g u hu hi0 hstep h0
  have key : ∀ m, 0 ≤ i m → g m ≠ 0 → L < u * s ^ (m + ahead (i m)) := by
    intro m hpos hg
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos
    have hw := hW m
    rw [hk] at hw
    have := lattice k hg (mul_pos hu (pow_pos s_pos m)) hw
    have ha : ahead (i m) = k := by rw [hk]; simp [ahead]
    rw [ha, pow_add, ← mul_assoc]
    exact this
  intro m
  induction m with
  | zero => intro hg; exact key 0 (by rw [hi0]) (hg 0 le_rfl)
  | succ m ih =>
    intro hg
    by_cases hpos : 0 ≤ i (m + 1)
    · exact key (m + 1) hpos (hg (m + 1) le_rfl)
    · have hlt := ih (fun n hn => hg n (by omega))
      have he : m + 1 + ahead (i (m + 1)) = m + ahead (i m) := by
        rcases hstep m with ⟨hi, -, -⟩ | ⟨-, hi, -, -⟩ | ⟨-, hi, -, -⟩ <;>
          simp only [ahead] <;> split_ifs <;> omega
      rw [he]
      exact hlt

theorem sizebound_simple (i f g : ℕ → ℤ) (u : ℚ) (hu : 0 < u) (hi0 : i 0 = 0)
    (hstep : ∀ n, Step (i n) (f n) (g n) (i (n + 1)) (f (n + 1)) (g (n + 1)))
    (h0 : Mem H1 (f 0 / u) (g 0 / u)) (m : Nat) (hg : ∀ n ≤ m, g n ≠ 0) : L < u * s ^ m := by
  have h := sizebound i f g u hu hi0 hstep h0 m hg
  have : s ^ (m + ahead (i m)) ≤ s ^ m := pow_le_pow_of_le_one s_pos.le s_le_one (by omega)
  nlinarith

/-- hull-light's `endtoend`: from `0 ≤ g ≤ f ≤ M`, `g` reaches 0 within `m` steps once
`M s^m` is at most the fuzziness `L * 2753/4096`, where `2753/4096` is the stretch that puts the
starting triangle inside `H1`. -/
theorem endtoend (i f g : ℕ → ℤ) (M : ℚ) (m : Nat) (hi0 : i 0 = 0) (hM : 0 < M)
    (hg0 : 0 ≤ g 0) (hgf : g 0 ≤ f 0) (hfM : (f 0 : ℚ) ≤ M)
    (hstep : ∀ n, Step (i n) (f n) (g n) (i (n + 1)) (f (n + 1)) (g (n + 1)))
    (hMs : M * s ^ m ≤ L * (2753 / 4096)) : ∃ n ≤ m, g n = 0 := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have htri : Mem tri (f 0 / M) (g 0 / M) := by
    have hg0' : (0 : ℚ) ≤ g 0 := by exact_mod_cast hg0
    have hgf' : (g 0 : ℚ) ≤ f 0 := by exact_mod_cast hgf
    intro c hc
    simp only [tri, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> push_cast
    · have := div_nonneg hg0' hM.le; linarith
    · rw [one_mul, zero_mul, add_zero]; exact (div_le_one hM).mpr hfM
    · have := div_le_div_of_nonneg_right hgf' hM.le; linarith
  have hu : 0 < M * (4096 / 2753) := by positivity
  have h0 : Mem H1 (f 0 / (M * (4096 / 2753))) (g 0 / (M * (4096 / 2753))) := by
    refine mem_eq (init_holds _ _ htri) ?_ ?_ <;> simp [init] <;> field_simp
  have := sizebound_simple i f g _ hu hi0 hstep h0 m hne
  nlinarith

/-- `safegcdLimit * s^590` is within the fuzziness: 590 steps cover `f` up to about
`2^256.08`, so the limit of about `2^256.01` that safegcd-bounds gives at 590 steps. -/
theorem limit590 :
    (116598219975581070071883298065196158969310383137833836574946009125721210552002 : ℚ) *
      s ^ 590 ≤ L * (2753 / 4096) := by
  have h : (116598219975581070071883298065196158969310383137833836574946009125721210552002 : Nat) *
      30902639 ^ 590 * 8388608 ≤ 8388391 * 41749730 ^ 590 := by decide +kernel
  have h' : ((116598219975581070071883298065196158969310383137833836574946009125721210552002 *
      30902639 ^ 590 * 8388608 : Nat) : ℚ) ≤ ((8388391 * 41749730 ^ 590 : Nat) : ℚ) := by
    exact_mod_cast h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  have hd : (0 : ℚ) < 41749730 ^ 590 := by positivity
  unfold s L
  rw [div_pow, mul_div_assoc', div_le_iff₀ hd]
  generalize (30902639 : ℚ) ^ 590 = A at h' ⊢
  generalize (41749730 : ℚ) ^ 590 = B at h' ⊢
  linarith

/-- The end-to-end bound at 590 steps, for `f` up to `safegcdLimit`. -/
theorem steps590 (i f g : ℕ → ℤ) (hi0 : i 0 = 0) (hg0 : 0 ≤ g 0) (hgf : g 0 ≤ f 0)
    (hfM : f 0 ≤ 116598219975581070071883298065196158969310383137833836574946009125721210552002)
    (hstep : ∀ n, Step (i n) (f n) (g n) (i (n + 1)) (f (n + 1)) (g (n + 1))) :
    ∃ n ≤ 590, g n = 0 :=
  endtoend i f g _ 590 hi0 (by norm_num) hg0 hgf (by exact_mod_cast hfM) hstep limit590

set_option exponentiation.threshold 400 in
/-- `2^384 * s^885` is within the fuzziness: 885 steps cover `f` up to about `2^384.12`. -/
theorem limit885 : (2^384 : ℚ) * s ^ 885 ≤ L * (2753 / 4096) := by
  have h : 2^384 * 30902639 ^ 885 * 8388608 ≤ 8388391 * 41749730 ^ 885 := by decide +kernel
  have h' : ((2^384 * 30902639 ^ 885 * 8388608 : Nat) : ℚ) ≤
      ((8388391 * 41749730 ^ 885 : Nat) : ℚ) := by
    exact_mod_cast h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
  have hd : (0 : ℚ) < 41749730 ^ 885 := by positivity
  unfold s L
  rw [div_pow, mul_div_assoc', div_le_iff₀ hd]
  generalize (30902639 : ℚ) ^ 885 = A at h' ⊢
  generalize (41749730 : ℚ) ^ 885 = B at h' ⊢
  linarith

/-- The end-to-end bound at 885 steps, for `f` up to `2^384`. -/
theorem steps885 (i f g : ℕ → ℤ) (hi0 : i 0 = 0) (hg0 : 0 ≤ g 0) (hgf : g 0 ≤ f 0)
    (hfM : f 0 ≤ 2^384)
    (hstep : ∀ n, Step (i n) (f n) (g n) (i (n + 1)) (f (n + 1)) (g (n + 1))) :
    ∃ n ≤ 885, g n = 0 :=
  endtoend i f g _ 885 hi0 (by positivity) hg0 hgf (by exact_mod_cast hfM) hstep limit885

end ecc_field.Hull
