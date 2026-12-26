/-
The consensus parameters congestion control and the circuit windows read, with the defaults and
bounds of Arti 0.49 tor-netdir's `params.rs`, which `tests/vectors/congestion_params.txt` records.

Each parameter has a default and an inclusive range. The client starts from the defaults; for
each `name=value` pair in order, a parameter it reads takes the value clamped into its range, so
a later pair for the same name wins. It ignores names it doesn't read and refuses a list of more
than `PARAMS_LINE_MAX` pairs.

`fromPairs_inRange` proves every value lies in its range whatever the pairs, `nonneg` that each
range starts at zero or above and `narrow` that `circwindow` stays below 65536 and
`cc_sendme_inc` below 256, so `CircuitParams::new` reads every value as a count of cells without
loss.
-/
import Mathlib.Data.List.Basic

namespace AnonRpcTor.Spec.Params

/-- `PARAMS_LINE_MAX`. -/
def pairsMax : Nat := 1024

/-- `i32::MAX`. -/
def i32Max : Int := 2 ^ 31 - 1

/-- `i16::MAX`. -/
def i16Max : Int := 2 ^ 15 - 1

/-- A parameter's name, default, minimum and maximum. -/
structure Param where
  name : String
  default : Int
  min : Int
  max : Int

/-- The parameters the client reads, in `NetParams` order. -/
def table : List Param := [
  ⟨"cc_alg", 2, 0, 2⟩,
  ⟨"cc_cwnd_full_gap", 4444, 0, i16Max⟩,
  ⟨"cc_cwnd_full_minpct", 25, 0, 100⟩,
  ⟨"cc_cwnd_full_per_cwnd", 1, 0, 1⟩,
  ⟨"cc_cwnd_init", 4 * 31, 31, 10000⟩,
  ⟨"cc_cwnd_inc_pct_ss", 50, 1, 500⟩,
  ⟨"cc_cwnd_inc", 31, 1, 1000⟩,
  ⟨"cc_cwnd_inc_rate", 1, 1, 250⟩,
  ⟨"cc_cwnd_min", 31, 31, 1000⟩,
  ⟨"cc_cwnd_max", i32Max, 500, i32Max⟩,
  ⟨"cc_ewma_cwnd_pct", 50, 1, 255⟩,
  ⟨"cc_ewma_max", 10, 2, i32Max⟩,
  ⟨"cc_ewma_ss", 2, 2, i32Max⟩,
  ⟨"cc_rtt_reset_pct", 100, 0, 100⟩,
  ⟨"cc_sendme_inc", 31, 1, 254⟩,
  ⟨"cc_ss_max", 5000, 500, i32Max⟩,
  ⟨"cc_vegas_alpha_exit", 3 * 62, 0, 1000⟩,
  ⟨"cc_vegas_beta_exit", 4 * 62, 0, 1000⟩,
  ⟨"cc_vegas_delta_exit", 5 * 62, 0, 1000⟩,
  ⟨"cc_vegas_gamma_exit", 3 * 62, 0, 1000⟩,
  ⟨"cc_vegas_alpha_onion", 3 * 62, 0, 1000⟩,
  ⟨"cc_vegas_beta_onion", 6 * 62, 0, 1000⟩,
  ⟨"cc_vegas_delta_onion", 7 * 62, 0, 1000⟩,
  ⟨"cc_vegas_gamma_onion", 4 * 62, 0, 1000⟩,
  ⟨"cc_sscap_exit", 600, 100, i32Max⟩,
  ⟨"cc_sscap_onion", 475, 100, i32Max⟩,
  ⟨"cc_xoff_client", 500, 1, 10000⟩,
  ⟨"cc_xoff_exit", 500, 1, 10000⟩,
  ⟨"cc_xon_rate", 500, 1, 5000⟩,
  ⟨"cc_xon_change_pct", 25, 1, 99⟩,
  ⟨"cc_xon_ewma_cnt", 2, 2, 100⟩,
  ⟨"circwindow", 1000, 100, 1000⟩,
  ⟨"sendme_accept_min_version", 0, 0, 255⟩,
  ⟨"sendme_emit_min_version", 0, 0, 255⟩]

/-- `value` clamped into `[lo, hi]`. -/
def clamp (lo hi value : Int) : Int := max lo (min hi value)

/-- The parameters' values, in `table` order, after one pair. -/
def apply (values : List Int) (pair : String × Int) : List Int :=
  List.zipWith (fun p v => if p.name = pair.1 then clamp p.min p.max pair.2 else v) table values

/-- The values after the pairs, in `table` order, or `none` for too many pairs. -/
def fromPairs (pairs : List (String × Int)) : Option (List Int) :=
  if pairs.length > pairsMax then none
  else some (pairs.foldl apply (table.map (·.default)))

/-- A parameter's value by name, or `none` for one the client doesn't read. -/
def get (values : List Int) (name : String) : Option Int :=
  ((table.zip values).find? (·.1.name = name)).map (·.2)

/-- A value lies in its parameter's range. -/
def InRange (p : Param) (v : Int) : Prop := p.min ≤ v ∧ v ≤ p.max

/-- Every range starts at zero or above. -/
theorem nonneg : ∀ p ∈ table, 0 ≤ p.min := by
  decide

/-- The client reads `circwindow` as a `u16` and `cc_sendme_inc` as a `u8`. -/
theorem narrow : ∀ p ∈ table, (p.name = "circwindow" → p.max < 65536) ∧
    (p.name = "cc_sendme_inc" → p.max < 256) := by
  decide

theorem map_inRange (ps : List Param) (h : ∀ p ∈ ps, InRange p p.default) :
    List.Forall₂ InRange ps (ps.map (·.default)) := by
  induction ps with
  | nil => exact List.Forall₂.nil
  | cons p rest ih =>
    exact List.Forall₂.cons (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem defaults_inRange : List.Forall₂ InRange table (table.map (·.default)) :=
  map_inRange table (by unfold InRange; decide)

theorem zipWith_inRange (f : Param → Int → Int) (hf : ∀ p v, InRange p v → InRange p (f p v))
    {ps : List Param} {vs : List Int} (h : List.Forall₂ InRange ps vs) :
    List.Forall₂ InRange ps (List.zipWith f ps vs) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hpv _ ih => exact List.Forall₂.cons (hf _ _ hpv) ih

theorem clamp_inRange (p : Param) (v : Int) (h : p.min ≤ p.max) :
    InRange p (clamp p.min p.max v) := by
  unfold InRange clamp
  omega

theorem apply_inRange (values : List Int) (pair : String × Int)
    (h : List.Forall₂ InRange table values) : List.Forall₂ InRange table (apply values pair) := by
  apply zipWith_inRange _ _ h
  intro p v hv
  split
  · exact clamp_inRange p pair.2 (Int.le_trans hv.1 hv.2)
  · exact hv

theorem foldl_inRange (pairs : List (String × Int)) (start : List Int)
    (h : List.Forall₂ InRange table start) :
    List.Forall₂ InRange table (pairs.foldl apply start) := by
  induction pairs generalizing start with
  | nil => exact h
  | cons pair rest ih => exact ih (apply start pair) (apply_inRange start pair h)

/-- Whatever the pairs, each value the client keeps lies in its parameter's range. -/
theorem fromPairs_inRange (pairs : List (String × Int)) (values : List Int)
    (h : fromPairs pairs = some values) : List.Forall₂ InRange table values := by
  unfold fromPairs at h
  split at h
  · exact absurd h (by simp)
  · simp only [Option.some.injEq] at h
    exact h ▸ foldl_inRange pairs _ defaults_inRange

end AnonRpcTor.Spec.Params
