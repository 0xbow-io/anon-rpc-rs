/-
The rejection step of a weighted draw (path-spec "Weighting node selection": a relay is chosen
with probability proportional to its weight). One 64-bit word `x` gives the number `x * T / 2^64`
below `T` (the high word of the product), and is refused when the low word of the product is
under `2^64 mod T` (Lemire's method, the one Arti uses through `rand`'s `UniformInt`). A refused
word is followed by another.

`pick_count`: each number below `T` is given by exactly `2^64 / T` accepted words.
`weighted_count`: so the words that give index `i` of weights `w` number `w i * (2^64 / T)`,
proportional to `w i`; `rejected_count`: the `2^64 mod T` other words are refused, and every
attempt draws from the same split, so the index returned is drawn with probability `w i / T`.
-/
import AnonRpcTor.Spec.Fenwick

namespace AnonRpcTor.Spec.Rejection

open AnonRpcTor.Spec

@[irreducible] def WORDS : Nat := 2 ^ 64

theorem words_eq : WORDS = 2 ^ 64 := by unfold WORDS; rfl

theorem words_pos : 0 < WORDS := by rw [words_eq]; decide

/-- The low words that are refused: those under `2^64 mod T`. -/
def thresh (T : Nat) : Nat := WORDS % T

def accepts (T x : Nat) : Bool := decide (thresh T ≤ x * T % WORDS)

/-- The number a word gives: the high word of `x * T`. -/
def pick (T x : Nat) : Nat := x * T / WORDS

/-- The number the first accepted word of `xs` gives, if one is. -/
def firstPick (T : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if accepts T x then some (pick T x) else firstPick T xs

theorem ceil_le (a x R : Nat) (hR : 0 < R) : (a + R - 1) / R ≤ x ↔ a ≤ x * R := by
  constructor
  · intro h
    have := (Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_of_le h)
    rw [Nat.succ_mul] at this
    omega
  · intro h
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hR, Nat.succ_mul]
    omega

/-- Of the numbers `x < N`, those with `x * R` in `[a, a + R * q)` are `q`, when that interval
is below `N * R`. -/
theorem multiples_count (N R a q : Nat) (hR : 0 < R) (hN : a + R * q ≤ N * R) :
    ((Finset.range N).filter (fun x => a ≤ x * R ∧ x * R < a + R * q)).card = q := by
  have hk : (a + R * q + R - 1) / R = (a + R - 1) / R + q := by
    rw [show a + R * q + R - 1 = (a + R - 1) + q * R by rw [Nat.mul_comm]; omega,
      Nat.add_mul_div_right _ _ hR]
  have hset : (Finset.range N).filter (fun x => a ≤ x * R ∧ x * R < a + R * q) =
      Finset.Ico ((a + R - 1) / R) ((a + R - 1) / R + q) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have h1 := ceil_le a x R hR
    have h2 := ceil_le (a + R * q) x R hR
    rw [hk] at h2
    constructor
    · rintro ⟨-, ha, hb⟩
      exact ⟨h1.mpr ha, Nat.lt_of_not_le (fun h => absurd (h2.mp h) (by omega))⟩
    · rintro ⟨ha, hb⟩
      have hx1 := h1.mp ha
      have hx2 : x * R < a + R * q := Nat.lt_of_not_le (fun h => absurd (h2.mpr h) (by omega))
      refine ⟨?_, hx1, hx2⟩
      by_contra hc
      have : N * R ≤ x * R := Nat.mul_le_mul_right R (by omega)
      omega
  rw [hset, Nat.card_Ico]
  omega

theorem window (y M c t L : Nat) (hM : 0 < M) (hL : t + L = M) :
    (t ≤ y % M ∧ y / M = c) ↔ (c * M + t ≤ y ∧ y < c * M + t + L) := by
  have h1 := Nat.div_add_mod y M
  have h2 := Nat.mod_lt y hM
  rw [Nat.mul_comm] at h1
  constructor
  · rintro ⟨ha, rfl⟩
    generalize y / M * M = A at *
    generalize y % M = r at *
    omega
  · rintro ⟨ha, hb⟩
    have hq : y / M = c := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.succ_mul]; omega
    refine ⟨?_, hq⟩
    rw [hq] at h1
    generalize c * M = A at *
    generalize y % M = r at *
    omega

/-- Each number below `T` is the pick of exactly `2^64 / T` accepted words. -/
theorem pick_count (T c : Nat) (hT : 0 < T) (hc : c < T) :
    ((Finset.range WORDS).filter (fun x => accepts T x = true ∧ pick T x = c)).card =
      WORDS / T := by
  have hdm := Nat.div_add_mod WORDS T
  have hset : (Finset.range WORDS).filter (fun x => accepts T x = true ∧ pick T x = c) =
      (Finset.range WORDS).filter (fun x => c * WORDS + thresh T ≤ x * T ∧
        x * T < c * WORDS + thresh T + T * (WORDS / T)) := by
    apply Finset.filter_congr
    intro x _
    simp only [accepts, pick]
    rw [decide_eq_true_iff]
    exact window (x * T) WORDS c (WORDS % T) (T * (WORDS / T)) words_pos (by omega)
  rw [hset]
  apply multiples_count _ _ _ _ hT
  have : c * WORDS + thresh T + T * (WORDS / T) = (c + 1) * WORDS := by
    simp only [thresh]; rw [Nat.succ_mul]; omega
  rw [this, Nat.mul_comm WORDS T]
  exact Nat.mul_le_mul_right _ hc

theorem pick_lt (T x : Nat) (hx : x < WORDS) : pick T x < T ∨ T = 0 := by
  rcases Nat.eq_zero_or_pos T with h | h
  · exact Or.inr h
  · left
    unfold pick
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm WORDS T, Nat.mul_comm T WORDS]
    exact Nat.mul_lt_mul_of_pos_right hx h

/-- The words a single attempt accepts and turns into index `i` of weights `w` (total `T`)
number `w i * (2^64 / T)`. -/
theorem weighted_count (w : List Nat) (i : Nat) (hi : i < w.length) (hT : 0 < w.sum) :
    ((Finset.range WORDS).filter
      (fun x => accepts w.sum x = true ∧ draw w (pick w.sum x) = some i)).card =
      w.getD i 0 * (WORDS / w.sum) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := pick w.sum)
    (t := (Finset.range w.sum).filter (fun r => draw w r = some i))]
  · rw [← draw_count w i hi, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    rw [← pick_count w.sum c hT hc.1, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨⟨ha, -⟩, hp⟩; exact ⟨ha, hp⟩
    · rintro ⟨ha, hp⟩; exact ⟨⟨ha, by rw [hp]; exact hc.2⟩, hp⟩
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
      Set.mem_setOf_eq] at hx ⊢
    refine ⟨?_, hx.2.2⟩
    rcases pick_lt w.sum x hx.1 with h | h
    · exact h
    · omega

/-- The other `2^64 mod T` words are refused. -/
theorem rejected_count (T : Nat) (hT : 0 < T) (hT2 : T ≤ WORDS) :
    ((Finset.range WORDS).filter (fun x => accepts T x = false)).card = WORDS % T := by
  have hacc : ((Finset.range WORDS).filter (fun x => accepts T x = true)).card =
      T * (WORDS / T) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := pick T) (t := Finset.range T)]
    · rw [Finset.sum_congr rfl (g := fun _ => WORDS / T), Finset.sum_const, Finset.card_range,
        smul_eq_mul]
      intro c hc
      rw [Finset.mem_range] at hc
      rw [← pick_count T c hT hc, Finset.filter_filter]
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        Set.mem_setOf_eq, Finset.coe_range, Set.mem_Iio] at hx ⊢
      rcases pick_lt T x hx.1 with h | h
      · exact h
      · omega
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.range WORDS) (fun x => accepts T x = true)
  simp only [Bool.not_eq_true, Finset.card_range] at hsum
  have := Nat.div_add_mod WORDS T
  omega

example : thresh 3 = 1 := by simp [thresh, words_eq]
example : accepts 3 0 = false := by simp [accepts, thresh, words_eq]
example : firstPick 3 [0, 2 ^ 63] = some 1 := by
  simp [firstPick, accepts, pick, thresh, words_eq]

end AnonRpcTor.Spec.Rejection
