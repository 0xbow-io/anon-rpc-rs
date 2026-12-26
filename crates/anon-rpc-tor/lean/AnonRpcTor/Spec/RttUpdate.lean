/-
The RTT estimator a SENDME updates, from tor-spec's `congestion-control.md` (proposal 324
section 2.1): "RTT measurement using SENDMEs", "N_EWMA Smoothing" and "Monotonic Clock
Heuristics", with BDP estimation's reset of `RTT_min` ("BDP and Queue Estimation").

- The sample is the time from the cell that asked for the SENDME to the SENDME; a clock that
  went back gives 0 (Arti: `saturating_duration_since`).
- Clock heuristics: a 0 sample is a stall and sets the cached stall flag. With no EWMA yet, or in
  slow start, the sample is used. Otherwise a sample over 5000 times the EWMA is a jump and is
  dropped without touching the flag; one under 1/5000 of it is a stall only if the flag is set;
  any other sample clears the flag. A dropped sample changes no estimate.
- `N_EWMA = (RTT*2 + N_EWMA_prev*(N-1))/(N+1)`, the rearranged form the spec requires; the first
  sample is the EWMA.
- `N` is `cc_ewma_ss` in slow start, else `MIN(CWND_UPDATE_RATE*cc_ewma_cwnd_pct/100,
  cc_ewma_max)`, and always at least 2.
- The circuit keeps the largest sample and the last one, and `RTT_min`, the smallest EWMA seen.

Arti's choices, which the code follows: the stall flag is the estimator's own, where the spec
caches it globally; `N` is at least 2 in slow start too; when the window sits at `cc_cwnd_min`
after slow start, `RTT_min` is reset to the `cc_rtt_reset_pct` weighted average of the EWMA
and `RTT_min` (the spec's MAY), `pct*max/100 + (100-pct)*min/100`; and `RTT_min` is first set
from the first EWMA. The code saturates `100-pct` at 0 and clamps the reset at `u64::MAX`
where Arti's percentage cannot leave 0..=100.
-/

namespace AnonRpcTor.Spec.RttUpdate

/-- The consensus parameters the estimator reads. -/
structure Params where
  ewmaCwndPct : Nat
  ewmaMax : Nat
  ewmaSsMax : Nat
  resetPct : Nat

/-- The estimator, in microseconds. -/
structure State where
  last : Option Nat
  ewma : Option Nat
  min : Option Nat
  max : Option Nat
  stalled : Bool
deriving DecidableEq

def DELTA_DISCREPANCY_RATIO_MAX : Nat := 5000
def U64_MAX : Nat := 2 ^ 64 - 1

/-- "Monotonic Clock Heuristics": whether the sample is dropped, and the stall flag after. -/
def clockCheck (s : State) (raw : Nat) (slowStart : Bool) : Bool × Bool :=
  if raw = 0 then (true, true)
  else match s.ewma, slowStart with
    | some e, false =>
      if raw > e * DELTA_DISCREPANCY_RATIO_MAX then (true, s.stalled)
      else if e > raw * DELTA_DISCREPANCY_RATIO_MAX then (s.stalled, s.stalled)
      else (false, false)
    | _, _ => (false, s.stalled)

/-- `N` of "N_EWMA Smoothing"; `rate` is `CWND_UPDATE_RATE`. -/
def ewmaN (p : Params) (slowStart : Bool) (rate : Nat) : Nat :=
  Nat.max (if slowStart then p.ewmaSsMax else Nat.min (rate * p.ewmaCwndPct / 100) p.ewmaMax) 2

/-- The new EWMA. -/
def ewmaStep (n raw : Nat) : Option Nat → Nat
  | none => raw
  | some prev => (raw * 2 + prev * (n - 1)) / (n + 1)

/-- The new `RTT_min`; `atMin` is whether the window is at `cc_cwnd_min`. -/
def minStep (p : Params) (atMin slowStart : Bool) (e : Nat) : Option Nat → Nat
  | none => e
  | some m =>
    if atMin && !slowStart then
      Nat.min (p.resetPct * Nat.max e m / 100 + (100 - p.resetPct) * Nat.min e m / 100) U64_MAX
    else Nat.min e m

/-- The new largest sample. -/
def maxStep (raw : Nat) : Option Nat → Nat
  | none => raw
  | some m => Nat.max m raw

/-- One SENDME's sample: whether it is dropped as a clock stall or jump, and the estimator after. -/
def update (p : Params) (s : State) (sent now : Nat) (slowStart atMin : Bool) (rate : Nat) :
    Bool × State :=
  let raw := now - sent
  let (drop, flag) := clockCheck s raw slowStart
  if drop then (true, { s with stalled := flag })
  else
    let e := ewmaStep (ewmaN p slowStart rate) raw s.ewma
    (false, { last := some raw, ewma := some e,
              min := some (minStep p atMin slowStart e s.min),
              max := some (maxStep raw s.max),
              stalled := flag })

/-- The rearranged EWMA lies between the sample and the previous EWMA, so it fits where they
fit. -/
theorem ewmaStep_le (n raw prev : Nat) (hn : 1 ≤ n) :
    ewmaStep n raw (some prev) ≤ Nat.max raw prev := by
  simp only [ewmaStep]
  apply Nat.div_le_of_le_mul
  have h1 : raw ≤ Nat.max raw prev := Nat.le_max_left _ _
  have h2 : prev ≤ Nat.max raw prev := Nat.le_max_right _ _
  have := Nat.mul_le_mul_right 2 h1
  have := Nat.mul_le_mul_right (n - 1) h2
  have : (n + 1) * Nat.max raw prev = Nat.max raw prev * 2 + Nat.max raw prev * (n - 1) := by
    rw [Nat.mul_comm, show n + 1 = 2 + (n - 1) by omega, Nat.mul_add]
  rw [this, Nat.mul_comm (Nat.max raw prev) 2]
  omega

def p0 : Params := ⟨100, 10, 2, 100⟩
def s0 : State := ⟨none, none, none, none, false⟩

#guard update p0 s0 5 105 true false 1 = (false, ⟨some 100, some 100, some 100, some 100, false⟩)
#guard update p0 ⟨some 100, some 100, some 100, some 100, false⟩ 0 200 true false 1 =
  (false, ⟨some 200, some 166, some 100, some 200, false⟩)
#guard (update p0 s0 7 7 true false 1).1 = true
#guard (update p0 s0 7 7 true false 1).2.stalled = true
#guard update p0 ⟨some 1, some 1, some 1, some 1, false⟩ 0 6000 false false 3 =
  (true, ⟨some 1, some 1, some 1, some 1, false⟩)
#guard (update p0 ⟨some 6000, some 6000, some 6000, some 6000, true⟩ 0 1 false false 3).1 = true
#guard (update p0 ⟨some 6000, some 6000, some 6000, some 6000, false⟩ 0 1 false false 3).1 = false
#guard (update p0 ⟨some 90, some 90, some 80, some 90, true⟩ 0 100 false true 3).2 =
  ⟨some 100, some 95, some 95, some 100, false⟩

end AnonRpcTor.Spec.RttUpdate
