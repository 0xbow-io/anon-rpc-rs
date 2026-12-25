/-
The congestion window and Tor Vegas, written from proposal 324 ("RTT-based Congestion Control
for Tor"):
- §3 ("Congestion Window Update Algorithms"): a sender sends while `inflight < cwnd`, and the
  cell that leaves `inflight` a multiple of `cc_sendme_inc` asks for a SENDME;
- §3.3 ("Tor Vegas"): slow start with the RFC 3742 cap (`rfc3742_ss_inc`), `cc_vegas_gamma` on
  exit, the steady state with `alpha`, `beta` and `delta`, and `cwnd_full` with
  `cc_cwnd_full_gap`, `cc_cwnd_full_minpct` and `cc_cwnd_full_per_cwnd`;
- §6.5.1 and §6.5.3: the parameters `cc_cwnd_inc`, `cc_cwnd_inc_rate`, `cc_cwnd_min`,
  `cc_cwnd_max` and `cc_cwnd_inc_pct_ss`.

prop 324's counters are unbounded integers; the client keeps each in a `u32`, and a count that
would pass `u32::MAX` stays there (`narrow`, `satAdd`), which no real circuit reaches.
-/

namespace AnonRpcTor.Spec.FlowVegas

/-- The largest `u32`. -/
def u32Max : Nat := 4294967295

/-- A count held in a `u32`, kept at `u32::MAX` when larger. -/
def narrow (n : Nat) : Nat := min n u32Max

/-- Saturating `u32` addition. Natural subtraction already stops at 0. -/
def satAdd (a b : Nat) : Nat := narrow (a + b)

/-- The window's parameters (prop 324 §6.5.1, §6.5.3). -/
structure Params where
  init : Nat
  incPctSs : Nat
  inc : Nat
  incRate : Nat
  min : Nat
  max : Nat
  sendmeInc : Nat
  deriving DecidableEq, Repr

/-- The congestion window: its parameters, its value in cells, and `cwnd_full` (§3.3). -/
structure Cwnd where
  params : Params
  value : Nat
  full : Bool
  deriving DecidableEq, Repr

/-- §3.3 steady state: `cwnd = MIN(cwnd + cc_cwnd_inc, cc_cwnd_max)`. -/
def Cwnd.increase (c : Cwnd) : Cwnd :=
  { c with value := min (satAdd c.value c.params.inc) c.params.max }

/-- §3.3 steady state: `cwnd = MAX(cwnd - cc_cwnd_inc, cc_cwnd_min)`. -/
def Cwnd.decrease (c : Cwnd) : Cwnd :=
  { c with value := max (c.value - c.params.inc) c.params.min }

/-- §3.3: the SENDMEs between window updates, which is one update per `cc_cwnd_inc_rate` SENDMEs'
worth of cells, rounded to the nearest. In slow start it is every SENDME. -/
def Cwnd.updateRate (c : Cwnd) (slowStart : Bool) : Nat :=
  if slowStart then 1
  else narrow ((c.value + c.params.incRate * c.params.sendmeInc / 2) /
    (c.params.incRate * c.params.sendmeInc))

/-- §3.3: the SENDMEs one window's worth of cells asks for, rounded to the nearest. -/
def Cwnd.sendmePerCwnd (c : Cwnd) : Nat :=
  narrow ((c.value + c.params.sendmeInc / 2) / c.params.sendmeInc)

/-- §3.3 `rfc3742_ss_inc`. Below `cc_ss_cap` the window grows by `cc_cwnd_inc_pct_ss` percent of
a SENDME's cells, rounded. Above it, the growth is RFC 3742's limited slow start,
`MAX((sendme_inc * cap + cwnd) / (2 * cwnd), 1)`. Returns the increment and the grown window. -/
def Cwnd.ssIncBy (c : Cwnd) (cap : Nat) : Nat :=
  narrow (if c.value ≤ cap then (c.params.incPctSs * c.params.sendmeInc + 50) / 100
    else max ((c.params.sendmeInc * cap + c.value) / (c.value * 2)) 1)

def Cwnd.ssInc (c : Cwnd) (cap : Nat) : Nat × Cwnd :=
  (c.ssIncBy cap, { c with value := satAdd c.value (c.ssIncBy cap) })

/-- §3.3 `cwnd_full`. The window is full once `inflight + cc_cwnd_full_gap * cc_sendme_inc >= cwnd`,
and stops being full once `100 * inflight < cc_cwnd_full_minpct * cwnd`. Otherwise it is
unchanged. -/
def Cwnd.evalFullness (c : Cwnd) (inflight gap pctMin : Nat) : Cwnd :=
  if c.value ≤ inflight + c.params.sendmeInc * gap then { c with full := true }
  else if 100 * inflight < pctMin * c.value then { c with full := false }
  else c

/-- Tor Vegas's parameters (§3.3, §6.5.3). -/
structure VParams where
  alpha : Nat
  beta : Nat
  delta : Nat
  gamma : Nat
  ssCap : Nat
  ssMax : Nat
  fullGap : Nat
  fullPctMin : Nat
  fullPerCwnd : Nat
  deriving DecidableEq, Repr

/-- A Tor Vegas sender. -/
structure Vegas where
  params : VParams
  cwnd : Cwnd
  slowStart : Bool
  bdp : Nat
  untilSendme : Nat
  untilUpdate : Nat
  perCwnd : Nat
  inflight : Nat
  blocked : Bool
  deriving DecidableEq, Repr

/-- §3: a cell may be sent while `inflight < cwnd`. -/
def Vegas.canSend (v : Vegas) : Bool := decide (v.inflight < v.cwnd.value)

/-- §3: the next cell asks for a SENDME when `inflight` is a multiple of `cc_sendme_inc`. -/
def Vegas.nextIsSendme (v : Vegas) : Bool := v.inflight % v.cwnd.params.sendmeInc == 0

/-- §3: a sent cell is in flight. -/
def Vegas.dataSent (v : Vegas) : Vegas := { v with inflight := satAdd v.inflight 1 }

/-- §3, at the receiver: a SENDME is due every `cc_sendme_inc` cells, and `true` says one is due
now. -/
def Vegas.dataReceived (v : Vegas) : Bool × Vegas :=
  if 1 < v.untilSendme then (false, { v with untilSendme := v.untilSendme - 1 })
  else (true, { v with untilSendme := v.cwnd.params.sendmeInc })

/-- §3: a SENDME acknowledges `cc_sendme_inc` cells. -/
def Vegas.releaseAcked (v : Vegas) : Vegas :=
  { v with inflight := v.inflight - v.cwnd.params.sendmeInc }

/-- §3.3 steady state, for one window update.
- Over `delta`, the window drops to `BDP + delta - cc_cwnd_inc`, or to `cc_cwnd_min` when that is
  negative.
- Over `beta`, or with the OR connection blocked, it decreases.
- Under `alpha` with the window full, it increases. -/
def Vegas.deltaTarget (v : Vegas) : Nat :=
  if v.cwnd.params.inc ≤ v.bdp + v.params.delta then narrow (v.bdp + v.params.delta - v.cwnd.params.inc)
  else v.cwnd.params.min

def Vegas.steadyStep (v : Vegas) (queueUse : Nat) : Vegas :=
  if v.params.delta < queueUse then { v with cwnd := { v.cwnd with value := v.deltaTarget } }
  else if v.params.beta < queueUse ∨ v.blocked = true then { v with cwnd := v.cwnd.decrease }
  else if v.cwnd.full = true ∧ queueUse < v.params.alpha then { v with cwnd := v.cwnd.increase }
  else v

/-- §3.3 slow start.
- Under `gamma` with the OR connection open, a full window grows by `rfc3742_ss_inc`. Slow start
  ends once that growth is no more than the steady state's, `cc_cwnd_inc * cc_cwnd_inc_rate`.
- Otherwise the window becomes `BDP + gamma` and slow start ends.
- In slow start the window never passes `cc_sscap_exit`. -/
def Vegas.slowStartPair (v : Vegas) (queueUse : Nat) : Cwnd × Bool :=
  if queueUse < v.params.gamma ∧ v.blocked = false then
    if v.cwnd.full = true then
      let c := (v.cwnd.ssInc v.params.ssCap).2
      let exit := decide ((v.cwnd.ssInc v.params.ssCap).1 * c.sendmePerCwnd ≤ c.params.inc * c.params.incRate)
      (c, if exit then false else v.slowStart)
    else (v.cwnd, v.slowStart)
  else ({ v.cwnd with value := satAdd v.bdp v.params.gamma }, false)

def Vegas.slowStartStep (v : Vegas) (queueUse : Nat) : Vegas :=
  let r := v.slowStartPair queueUse
  if v.params.ssMax ≤ r.1.value then
    { v with cwnd := { r.1 with value := v.params.ssMax }, slowStart := false }
  else { v with cwnd := r.1, slowStart := r.2 }

/-- §3.3: an update counter restarts when it runs out. `cwnd_full` is cleared at the start of
each period: once per window when `cc_cwnd_full_per_cwnd` is set, once per update otherwise. -/
def Vegas.resetCounters (v : Vegas) : Vegas :=
  let upd := if v.untilUpdate = 0 then v.cwnd.updateRate v.slowStart else v.untilUpdate
  let per := if v.perCwnd = 0 then v.cwnd.sendmePerCwnd else v.perCwnd
  let reset := if v.params.fullPerCwnd ≠ 0 then decide (per = v.cwnd.sendmePerCwnd)
    else decide (upd = v.cwnd.updateRate v.slowStart)
  { v with cwnd := if reset then { v.cwnd with full := false } else v.cwnd,
           untilUpdate := upd, perCwnd := per }

/-- What the window update reads from the RTT estimator (§2.1): whether the clock stalled
(§2.1.1), whether an RTT has been measured on a running clock, and `RTT_min` and
`RTT_current_ewma` in microseconds. -/
structure RttView where
  stalled : Bool
  ready : Bool
  usMin : Option Nat
  usEwma : Option Nat
  deriving DecidableEq, Repr

/-- The local OR connection's state (§3.1.4, §3.3): whether it is blocked and the cells it
queues. -/
structure Signals where
  blocked : Bool
  outbound : Nat
  deriving DecidableEq, Repr

/-- An RTT in microseconds as a `u32`. One missing, or past `u32::MAX` (about 71 minutes), reads
as `u32::MAX`. -/
def u32Of : Option Nat → Nat
  | some x => if x ≤ u32Max then x else u32Max
  | none => u32Max

/-- §3.1.2 and §3.1.4, the BDP estimate.
- On a running clock: `BDP = cwnd * RTT_min / RTT_current_ewma`, with the product
  `cwnd * RTT_min` held in a `u32` and kept at `u32::MAX` when larger, and a zero `RTT_ewma` read
  as 1. This is Arti 0.49's estimate (tor-proto `congestion/vegas.rs`), which differs from §3.1.2
  only once `cwnd * RTT_min` passes `u32::MAX`: then the estimate is `u32::MAX / RTT_ewma`, below
  §3.1.2's. `updateBdp_running` gives §3.1.2's formula under that bound.
- With the clock stalled (§2.1.1) there is no RTT to read. The estimate is the window itself, or,
  when the OR connection is blocked, the window less the cells the connection queues, but no less
  than `cc_cwnd_min`. -/
def Vegas.updateBdp (v : Vegas) (rtt : RttView) (sig : Signals) : Vegas :=
  { v with bdp :=
      if rtt.stalled then
        if sig.blocked then max (v.cwnd.value - sig.outbound) v.cwnd.params.min else v.cwnd.value
      else narrow (v.cwnd.value * u32Of rtt.usMin) / max (u32Of rtt.usEwma) 1 }

/-- §3.1.2's `BDP = cwnd * RTT_min / RTT_current_ewma` on a running clock, while
`cwnd * RTT_min` fits a `u32`. -/
theorem updateBdp_running (v : Vegas) (rtt : RttView) (sig : Signals) (hs : rtt.stalled = false)
    (hfit : v.cwnd.value * u32Of rtt.usMin ≤ u32Max) :
    (v.updateBdp rtt sig).bdp = v.cwnd.value * u32Of rtt.usMin / max (u32Of rtt.usEwma) 1 := by
  simp [Vegas.updateBdp, hs, narrow, Nat.min_eq_left hfit]

/-- §3.3: a change in the OR connection's blocked state is a congestion signal, so once RTTs are
measured it brings the next window update forward to this SENDME. -/
def Vegas.noteChannel (v : Vegas) (rtt : RttView) (sig : Signals) : Vegas :=
  { v with untilUpdate := if rtt.ready = true ∧ sig.blocked ≠ v.blocked then 0 else v.untilUpdate,
           blocked := sig.blocked }

/-- §3.3: `cwnd_full` is evaluated against the cells in flight on each SENDME. -/
def Vegas.markFull (v : Vegas) : Vegas :=
  { v with cwnd := v.cwnd.evalFullness v.inflight v.params.fullGap v.params.fullPctMin }

/-- One window update on a SENDME (§3.3): the queue use and `cwnd_full`, then slow start or (when
the update counter has run out) the steady state, then the counters. -/
def Vegas.update (v : Vegas) : Vegas :=
  let q := v.cwnd.value - v.bdp
  let v3 := if v.slowStart then v.markFull.slowStartStep q
    else if v.untilUpdate = 0 then v.markFull.steadyStep q
    else v.markFull
  v3.resetCounters

/-- A SENDME arrives (§3.3, §2.1.1).
- Both counters count it.
- With the clock stalled, the SENDME only acknowledges its cells.
- Otherwise the BDP and the OR connection's state are read. The window updates once RTTs are
  measured, or while the OR connection is blocked, and then the SENDME acknowledges its cells. -/
def Vegas.sendmeReceived (v : Vegas) (rtt : RttView) (sig : Signals) (stall : Bool) : Vegas :=
  let v0 := { v with untilUpdate := v.untilUpdate - 1, perCwnd := v.perCwnd - 1 }
  if stall then v0.releaseAcked
  else
    let v2 := (v0.updateBdp rtt sig).noteChannel rtt sig
    if rtt.ready = true ∨ v2.blocked = true then v2.update.releaseAcked else v2.releaseAcked

end AnonRpcTor.Spec.FlowVegas
