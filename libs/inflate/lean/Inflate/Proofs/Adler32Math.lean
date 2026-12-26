/-
The arithmetic behind the portable Adler-32: RFC 1950's two sums over a list of bytes in closed
form, and the four-lane split of a run of bytes that `run_sums` sums.
-/
import Inflate.Proofs.Basic
import Inflate.Checksum

namespace inflate_decoder

/-- RFC 1950's step on its two sums, modulo 65521. -/
def adlerStep (s : Nat × Nat) (b : Nat) : Nat × Nat :=
  ((s.1 + b) % 65521, (s.2 + (s.1 + b) % 65521) % 65521)

/-- The bytes' sum, each weighted by its index counted from `k`. -/
def isumFrom : Nat → List Nat → Nat
  | _, [] => 0
  | k, b :: t => k * b + isumFrom (k + 1) t

theorem isumFrom_succ (k : Nat) (l : List Nat) : isumFrom (k + 1) l = isumFrom k l + l.sum := by
  induction l generalizing k with
  | nil => rfl
  | cons b t ih =>
    simp only [isumFrom, ih, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem isumFrom_add (k j : Nat) (l : List Nat) : isumFrom (k + j) l = isumFrom k l + j * l.sum := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc, isumFrom_succ, ih, Nat.add_mul, Nat.one_mul]; omega

theorem isumFrom_append (k : Nat) (l m : List Nat) :
    isumFrom k (l ++ m) = isumFrom k l + isumFrom (k + l.length) m := by
  induction l generalizing k with
  | nil => simp [isumFrom]
  | cons b t ih =>
    simp only [List.cons_append, isumFrom, ih, List.length_cons]
    rw [show k + 1 + t.length = k + (t.length + 1) by omega]; omega

theorem isumFrom_le (k : Nat) (l : List Nat) : isumFrom k l ≤ (k + l.length) * l.sum := by
  induction l generalizing k with
  | nil => simp [isumFrom]
  | cons b t ih =>
    have := ih (k + 1)
    simp only [isumFrom, List.sum_cons, List.length_cons]
    have h1 : (k + (t.length + 1)) * (b + t.sum) =
        k * b + (t.length + 1) * b + (k + 1 + t.length) * t.sum := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : (k + 1 + t.length) * t.sum = k * t.sum + (t.length + 1) * t.sum := by
        rw [show k + 1 + t.length = k + (t.length + 1) by omega, Nat.add_mul]
      rw [this]; omega
    rw [h1]; omega

/-- RFC 1950's sums after a list of bytes, in closed form, from any two sums reduced first. -/
theorem fold_sums (l : List Nat) : ∀ lo hi : Nat, l.foldl adlerStep (lo % 65521, hi % 65521) =
    ((lo + l.sum) % 65521, (hi + l.length * lo + (l.length * l.sum - isumFrom 0 l)) % 65521) := by
  induction l with
  | nil => intro lo hi; simp [isumFrom]
  | cons b t ih =>
    intro lo hi
    have hs : adlerStep (lo % 65521, hi % 65521) b = ((lo + b) % 65521, (hi + lo + b) % 65521) := by
      simp only [adlerStep, Nat.mod_add_mod, Nat.add_mod_mod]
      congr 1; omega
    rw [List.foldl_cons, hs, ih]
    have hle := isumFrom_le 0 t
    have hI : isumFrom 0 (b :: t) = isumFrom 0 t + t.sum := by
      simp only [isumFrom, Nat.zero_mul, Nat.zero_add]; rw [isumFrom_succ]
    simp only [List.sum_cons, List.length_cons, hI, Nat.zero_add] at hle ⊢
    congr 1
    · congr 1; omega
    · congr 1
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.one_mul]
      omega

/-- One run of the portable loop: from reduced sums, the run's total and index-weighted sum give
RFC 1950's sums after it. -/
theorem fold_run (l : List Nat) (lo hi : Nat) (hlo : lo < 65521) (hhi : hi < 65521) :
    l.foldl adlerStep (lo, hi) =
      ((lo + l.sum) % 65521, (hi + l.length * (lo + l.sum) - isumFrom 0 l) % 65521) := by
  have h := fold_sums l lo hi
  rw [Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi] at h
  rw [h]
  have := isumFrom_le 0 l
  simp only [Nat.zero_add] at this
  congr 2
  rw [Nat.mul_add]; omega

/-- One lane's running sum and its sum of running sums. -/
def laneStep (s : Nat × Nat) (v : Nat) : Nat × Nat := (s.1 + v, s.2 + s.1 + v)

theorem lane_fold (x : List Nat) : ∀ L P : Nat, x.foldl laneStep (L, P) =
    (L + x.sum, P + x.length * L + (x.length * x.sum - isumFrom 0 x)) := by
  induction x with
  | nil => intro L P; simp [isumFrom]
  | cons v t ih =>
    intro L P
    rw [List.foldl_cons]
    simp only [laneStep]
    rw [ih]
    have hle := isumFrom_le 0 t
    have hI : isumFrom 0 (v :: t) = isumFrom 0 t + t.sum := by
      simp only [isumFrom, Nat.zero_mul, Nat.zero_add]; rw [isumFrom_succ]
    simp only [List.sum_cons, List.length_cons, hI, Nat.zero_add] at hle ⊢
    congr 1
    · omega
    · rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.one_mul]
      omega

/-- Lane `o` of a list of groups. -/
def col (gs : List (List Nat)) (o : Nat) : List Nat := gs.map (·.getD o 0)

/-- Four lanes of groups of four bytes, laid end to end: their total and weighted sum by lanes. -/
theorem flatten_sums (gs : List (List Nat)) (h4 : ∀ g ∈ gs, g.length = 4) (k : Nat) :
    gs.flatten.sum = (col gs 0).sum + (col gs 1).sum + (col gs 2).sum + (col gs 3).sum ∧
    isumFrom (4 * k) gs.flatten =
      4 * isumFrom k (col gs 0) + (4 * isumFrom k (col gs 1) + (col gs 1).sum) +
        (4 * isumFrom k (col gs 2) + 2 * (col gs 2).sum) +
        (4 * isumFrom k (col gs 3) + 3 * (col gs 3).sum) := by
  induction gs generalizing k with
  | nil => simp [col, isumFrom]
  | cons g t ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun g hg => h4 g (List.mem_cons_of_mem _ hg)) (k + 1)
    have hg := h4 g List.mem_cons_self
    match g, hg with
    | [a, b, c, d], _ =>
    simp only [List.flatten_cons, col, List.map_cons, List.sum_cons, List.getD_cons_zero,
      List.getD_cons_succ] at ih1 ih2 ⊢
    refine ⟨by simp only [List.cons_append, List.nil_append, List.sum_cons] at *; omega, ?_⟩
    simp only [List.cons_append, List.nil_append, isumFrom]
    rw [show 4 * k + 1 + 1 + 1 + 1 = 4 * (k + 1) by omega, ih2]
    simp only [col] at *
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_assoc]
    omega

/-- Twice the index-weighted sum of bytes below 256, bounded by the weights' sum. -/
theorem isumFrom_bound (k : Nat) (l : List Nat) (h : ∀ x ∈ l, x ≤ 255) :
    2 * isumFrom k l ≤ 255 * (l.length * (2 * k + l.length - 1)) := by
  induction l generalizing k with
  | nil => simp [isumFrom]
  | cons b t ih =>
    have hb := h b List.mem_cons_self
    have ht := ih (k + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [isumFrom, List.length_cons]
    have e : (t.length + 1) * (2 * k + (t.length + 1) - 1) =
        t.length * (2 * (k + 1) + t.length - 1) + 2 * k := by
      rcases Nat.eq_zero_or_pos t.length with h0 | h0
      · rw [h0]; simp
      · obtain ⟨n, hn⟩ : ∃ n, t.length = n + 1 := ⟨t.length - 1, by omega⟩
        rw [hn, show 2 * k + (n + 1 + 1) - 1 = 2 * k + n + 1 by omega,
          show 2 * (k + 1) + (n + 1) - 1 = 2 * k + n + 2 by omega]
        ring
    rw [e, Nat.mul_add]
    have : k * b ≤ k * 255 := Nat.mul_le_mul_left _ hb
    omega

theorem sum_le (l : List Nat) (h : ∀ x ∈ l, x ≤ 255) : l.sum ≤ 255 * l.length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    have := h b List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons, List.length_cons]; omega

/-- A run of at most `RUN_BYTES` bytes keeps its index-weighted sum below 2^32. -/
theorem isum_run_fits (l : List Nat) (h : ∀ x ∈ l, x ≤ 255) (hl : l.length ≤ 5552) :
    isumFrom 0 l ≤ 4294967295 := by
  have hb := isumFrom_bound 0 l h
  have : l.length * (2 * 0 + l.length - 1) ≤ 5552 * 5551 := by
    simp only [Nat.mul_zero, Nat.zero_add]
    exact Nat.mul_le_mul hl (by omega)
  omega

theorem fold_append (l m : List Nat) (s : Nat × Nat) :
    (l ++ m).foldl adlerStep s = m.foldl adlerStep (l.foldl adlerStep s) := List.foldl_append

end inflate_decoder
