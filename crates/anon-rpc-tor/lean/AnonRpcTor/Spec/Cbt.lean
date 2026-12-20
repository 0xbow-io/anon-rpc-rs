/-
Circuit build timeouts, written from torspec path-spec "Learning when to give up ('timeout') on
circuit construction" (`learning-timeouts.md`) with Mathlib's real numbers.

- Build times go into a histogram of 10 ms bins; a bin is represented by its midpoint
  (`binCenter`).
- `Xm` is the weighted average of the midpoints of the `cbtnummodes` most frequent bins
  (`xmOfModes`).
- The shape is the maximum-likelihood estimate
  `alpha = n / (Σ ln(max(Xm, x_i)) - n ln Xm)` (`alphaMle`).
- The timeout for quantile `q` is the inverse of the Pareto distribution,
  `F(q) = Xm / (1 - q)^(1 / alpha)` (`paretoQuantile`), at `cbtquantile` for the timeout and
  `cbtclosequantile` for the close timeout, never below `cbtmintimeout`.
- With fewer than `cbtmincircs` times the timeout is `cbtinitialtimeout`, 60 s by default.
- A circuit of `N` hops scales the timeout by `Actions(N) / Actions(3)` with
  `Actions(N) = N (N + 1) / 2` (`actions`).

The code computes in base 2: `F(q) = Xm * 2^(L * ln(1 / (1 - q)))` with
`L = (1 / alpha) / ln 2 = (Σ log2 max(Xm, x_i) - n log2 Xm) / n`. `quantile_log2_form` and
`invAlpha_log2_form` show these equal the definitions above.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace AnonRpcTor.Spec

open Real

/-- The width of a histogram bin, in milliseconds. -/
def binWidth : Nat := 10

/-- The midpoint of the bin holding a time. -/
def binCenter (t : Nat) : Nat := t / binWidth * binWidth + binWidth / 2

/-- `Xm`: the average of the mode midpoints `c`, weighted by their counts `n`. -/
noncomputable def xmOfModes (modes : List (Nat × Nat)) : ℝ :=
  ((modes.map fun m => (m.1 * m.2 : ℝ)).sum) / ((modes.map fun m => (m.1 : ℝ)).sum)

/-- The maximum-likelihood shape of the Pareto fit. -/
noncomputable def alphaMle (xm : ℝ) (xs : List ℝ) : ℝ :=
  xs.length / ((xs.map fun x => log (max xm x)).sum - xs.length * log xm)

/-- The inverse of the Pareto distribution at `q`. -/
noncomputable def paretoQuantile (xm alpha q : ℝ) : ℝ := xm / (1 - q) ^ (1 / alpha)

/-- `Actions(N)`. -/
def actions (n : Nat) : Nat := n * (n + 1) / 2

/-- A timeout scaled from three hops to `n`. -/
noncomputable def scaledTimeout (t : ℝ) (n : Nat) : ℝ := t * actions n / actions 3

/-- The quantile in base 2: `Xm * 2^(L * ln(1 / (1 - q)))` with `L = (1 / alpha) / ln 2`. -/
theorem quantile_log2_form (xm alpha q : ℝ) (hq : q < 1) :
    paretoQuantile xm alpha q = xm * (2 : ℝ) ^ ((1 / alpha) / log 2 * log (1 / (1 - q))) := by
  unfold paretoQuantile
  have h1q : 0 < 1 - q := by linarith
  have hl2 : log 2 ≠ 0 := by positivity
  rw [div_eq_mul_inv, ← rpow_neg h1q.le, rpow_def_of_pos h1q, rpow_def_of_pos (by norm_num),
    one_div, one_div, log_inv]
  congr 2
  field_simp

theorem sum_map_div (f : ℝ → ℝ) (c : ℝ) (xs : List ℝ) :
    (xs.map fun x => f x / c).sum = (xs.map f).sum / c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

/-- `1 / alpha` over `ln 2` is the mean base-2 logarithm of `max(Xm, x_i) / Xm`. -/
theorem invAlpha_log2_form (xm : ℝ) (xs : List ℝ) (hn : xs ≠ [])
    (hpos : (xs.map fun x => log (max xm x)).sum - xs.length * log xm ≠ 0) :
    (1 / alphaMle xm xs) / log 2 =
      ((xs.map fun x => logb 2 (max xm x)).sum - xs.length * logb 2 xm) / xs.length := by
  unfold alphaMle
  have hlen : (xs.length : ℝ) ≠ 0 := by simpa using hn
  have hl2 : log 2 ≠ 0 := by positivity
  have hmap : (xs.map fun x => logb 2 (max xm x)).sum =
      (xs.map fun x => log (max xm x)).sum / log 2 := by
    simp only [logb]; exact sum_map_div (fun x => log (max xm x)) (log 2) xs
  rw [hmap, logb]
  field_simp

end AnonRpcTor.Spec
