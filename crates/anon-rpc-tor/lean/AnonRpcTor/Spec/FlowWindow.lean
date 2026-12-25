/-
Fixed-window flow control and authenticated SENDMEs, written from tor-spec §7.3 ("Circuit-level
flow control") and §7.4 ("Stream-level flow control"), and proposal 289 ("Authenticating
SENDME cells") §3.1 and §4, as tor-spec §7.3 ("SENDME version 1") adopts them.

It states:
- the windows: a circuit's package window starts at 1000 cells and a SENDME adds 100; a
  stream's starts at 500 and a SENDME adds 50 (§7.3, §7.4);
- `Send.take`: sending a data cell uses one cell of the package window, and an edge with an
  empty window does not send (§7.3);
- `Send.put`: a SENDME adds one increment; a SENDME that would raise the window over its start is
  a protocol violation (§7.3: "If a SENDME cell would cause the package window to exceed its
  maximum, the edge ... MUST close the circuit");
- `Send.recordTag`: the sender keeps the tag of the cell that leaves the window a multiple of the
  increment, the cell the next SENDME acknowledges (prop 289 §3.1);
- `Recv.received`: the deliver window counts cells to the next SENDME and asks for one every
  increment (§7.3, §7.4);
- `Tags`: the tags the sender expects, oldest first; a SENDME with no tag expected is refused,
  and one whose tag differs from the oldest is refused without consuming it (prop 289 §4).
-/

namespace AnonRpcTor.Spec.FlowWindow

/-- tor-spec §7.3: the circuit package window starts at 1000 cells. -/
def circuitMax : Nat := 1000
/-- tor-spec §7.3: a circuit SENDME adds 100 cells. -/
def circuitInc : Nat := 100
/-- tor-spec §7.4: the stream package window starts at 500 cells. -/
def streamMax : Nat := 500
/-- tor-spec §7.4: a stream SENDME adds 50 cells. -/
def streamInc : Nat := 50

/-- A package window: the cells it still allows, one SENDME's increment, and its maximum. -/
structure Send where
  cells : Nat
  inc : Nat
  max : Nat
  deriving DecidableEq, Repr

/-- Sending a data cell; `none` when the window is empty (§7.3). -/
def Send.take (w : Send) : Option Send :=
  if w.cells = 0 then none else some { w with cells := w.cells - 1 }

/-- Whether the tag of the cell just sent is the one the next SENDME acknowledges (prop 289
§3.1): the window is left at a multiple of the increment. -/
def Send.recordTag (w : Send) : Bool := w.cells % w.inc == 0

/-- A SENDME; `none` when it would raise the window over its maximum (§7.3). -/
def Send.put (w : Send) : Option Send :=
  if w.max < w.cells + w.inc then none else some { w with cells := w.cells + w.inc }

/-- A deliver window: the cells until the next SENDME, the increment and the maximum. -/
structure Recv where
  untilSendme : Nat
  inc : Nat
  max : Nat
  deriving DecidableEq, Repr

/-- The deliver window's cells. -/
def Recv.cells (w : Recv) : Nat := w.max - w.inc + w.untilSendme

/-- A data cell arrives; `true` when the receiver sends a SENDME, every `inc` cells (§7.3). -/
def Recv.received (w : Recv) : Bool × Recv :=
  if 1 < w.untilSendme then (false, { w with untilSendme := w.untilSendme - 1 })
  else (true, { w with untilSendme := w.inc })

/-- The windows a circuit starts with (§7.3); `start` is the package window it negotiated. -/
def circuitSend (start : Nat) : Send := ⟨start, circuitInc, circuitMax⟩
def circuitRecv : Recv := ⟨circuitInc, circuitInc, circuitMax⟩
/-- The windows a stream starts with (§7.4). -/
def streamSend : Send := ⟨streamMax, streamInc, streamMax⟩
def streamRecv : Recv := ⟨streamInc, streamInc, streamMax⟩

/-- The sender's limit on the tags it keeps. -/
def tagsMax : Nat := 16384

/-- Why a SENDME is refused (prop 289 §4). -/
inductive SendmeError where
  | unexpected | tagMismatch
  deriving DecidableEq, Repr

/-- Checking a SENDME's tag against the expected tags, oldest first: the time the acknowledged
cell was sent and the tags left, or the refusal with the tags unchanged (prop 289 §4). -/
def validate (q : List (List Nat × Nat)) (tag : List Nat) : Except SendmeError (Nat × List (List Nat × Nat)) :=
  match q with
  | [] => .error .unexpected
  | (t, us) :: rest => if t = tag then .ok (us, rest) else .error .tagMismatch

/-- A SENDME the window accepts leaves it within its maximum (§7.3). -/
theorem circuit_put_bound (w : Send) (w' : Send) (h : w.put = some w') : w'.cells ≤ w'.max := by
  unfold Send.put at h
  split at h
  · simp at h
  · cases h; simp; omega

end AnonRpcTor.Spec.FlowWindow
