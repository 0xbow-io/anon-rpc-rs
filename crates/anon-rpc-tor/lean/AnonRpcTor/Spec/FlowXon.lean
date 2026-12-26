/-
Stream flow control with XON and XOFF, written from tor-spec congestion-control.md (proposal 324
§4.1): "XON/XOFF Transmission Criteria", "Sidechannel mitigation", the receiver-side state
machine, the cell formats and the token-bucket rules after them, with the receiver-side
relaxations its Arti NOTE names (the policy here).

It states:
- `readXon`, `readXoff`: `xon_cell` is `u8 version IN [0x00]; u32 kbps_ewma` (big-endian) and
  `xoff_cell` is `u8 version IN [0x00]`; a cell too short is malformed and another version is a
  protocol violation;
- `rateOf`: a nonzero `kbps_ewma` of `k` is `1000 * k` bytes per second; zero means unlimited, the
  implementation maximum;
- `Mit`, `mitNew`: the receiver's limits are Arti's: an XOFF limit of
  `min(cc_xoff_client, cc_xoff_exit) * 488 / 2` bytes and an advisory-XON limit of
  `cc_xon_rate * 498 / 2` bytes, with lifetime counters that saturate at `2^64 - 1`;
- `onXon`, `onXoff`: the receiver-side machine (Sending, Paused) and its checks: no XON or XOFF
  before data, no XOFF while paused, no XOFF before the XOFF limit of bytes nor more XOFFs than
  sent bytes over that limit, and no advisory XON (one received while sending) before the minimum
  of the two limits nor more of them than sent bytes over the advisory-XON limit;
- `xoffSendLimit`: the sender sends XOFF once its buffer passes
  `max(cc_xoff_client, cc_xoff_exit) * 488` bytes, and not again before an XON.
-/
import AnonRpcTor.Spec.Octets

namespace AnonRpcTor.Spec.FlowXon

open AnonRpcTor.Spec

/-- The flow-control version both cells carry (`version IN [0x00]`). -/
def version : Nat := 0

/-- Why a cell is refused: too short, or an unknown version. -/
inductive CellErr where
  | malformed
  | unknownVersion (v : Nat)
  deriving DecidableEq, Repr

/-- `xon_cell`: the version octet, then `kbps_ewma` as a big-endian u32. Octets after it are
padding. -/
def readXon : List Nat → Except CellErr Nat
  | [] => .error .malformed
  | v :: rest =>
    if v ≠ version then .error (.unknownVersion v)
    else if rest.length < 4 then .error .malformed
    else .ok (be (rest.take 4))

/-- `xoff_cell`: the version octet alone. -/
def readXoff : List Nat → Except CellErr Unit
  | [] => .error .malformed
  | v :: _ => if v ≠ version then .error (.unknownVersion v) else .ok ()

/-- The octets of an XON cell for `k` kilobytes per second. -/
def xonCell (k : Nat) : List Nat := version :: beBytes 4 k

/-- The octets of an XOFF cell. -/
def xoffCell : List Nat := [version]

/-- The implementation maximum of the rate: a u64's. -/
def rateMax : Nat := 2 ^ 64 - 1

/-- The rate an XON of `k` asks for, in bytes per second: unlimited for 0, else `1000 * k`. -/
def rateOf (k : Nat) : Nat := if k = 0 then rateMax else 1000 * k

/-- The relay payload sizes the limits count in: `RELAY_PAYLOAD_SIZE_MIN` for XOFF and
`RELAY_PAYLOAD_SIZE_MAX` for XON. -/
def xoffCellBytes : Nat := 488
def xonCellBytes : Nat := 498

/-- What the receiver keeps: its two limits, whether an accepted XOFF paused the stream, and the
lifetime counts of sent bytes, advisory XONs and XOFFs. -/
structure Mit where
  xoffLimit : Nat
  xonLimit : Nat
  paused : Bool
  sent : Nat
  advisory : Nat
  xoffs : Nat
  deriving DecidableEq, Repr

/-- A counter that saturates at `2^64 - 1`. -/
def satInc (n : Nat) : Nat := min (n + 1) rateMax

/-- The receiver's state for a stream from `cc_xoff_client`, `cc_xoff_exit` and `cc_xon_rate`. -/
def mitNew (client exit xonRate : Nat) : Mit :=
  ⟨min client exit * xoffCellBytes / 2, xonRate * xonCellBytes / 2, false, 0, 0, 0⟩

/-- The verdict on a received XON or XOFF. -/
inductive Verdict where
  | accept
  | xonBeforeData
  | advisoryTooEarly
  | advisoryTooFrequent
  | xoffBeforeData
  | consecutiveXoff
  | xoffTooEarly
  | xoffTooFrequent
  deriving DecidableEq, Repr

/-- A received XON. While paused it is a resuming XON: accepted, and the stream sends again.
Otherwise it is advisory: counted, then checked against the limits. A refused XON closes the
circuit, so the state after it matters only as Arti leaves it. -/
def onXon (m : Mit) : Verdict × Mit :=
  if m.sent = 0 then (.xonBeforeData, m)
  else if m.paused then (.accept, { m with paused := false })
  else
    let a := satInc m.advisory
    let m' := { m with paused := false, advisory := a }
    if m.sent < min m.xoffLimit m.xonLimit then (.advisoryTooEarly, m')
    else if m.xonLimit ≠ 0 ∧ a > m.sent / m.xonLimit then (.advisoryTooFrequent, m')
    else (.accept, m')

/-- A received XOFF: counted, then checked; accepted, it pauses the stream. -/
def onXoff (m : Mit) : Verdict × Mit :=
  let x := satInc m.xoffs
  let m1 := { m with xoffs := x }
  if m.sent = 0 then (.xoffBeforeData, m1)
  else if m.paused then (.consecutiveXoff, m1)
  else if m.sent < m.xoffLimit then (.xoffTooEarly, m1)
  else if m.xoffLimit ≠ 0 ∧ x > m.sent / m.xoffLimit then (.xoffTooFrequent, m1)
  else (.accept, { m1 with paused := true })

/-- The sender's XOFF threshold: `max(cc_xoff_client, cc_xoff_exit)` cells of 488 bytes. -/
def xoffSendLimit (client exit : Nat) : Nat := max client exit * xoffCellBytes

/-! ## What the rules give -/

/-- No XON or XOFF is accepted before data (the MUST of "Sidechannel mitigation"). -/
theorem onXon_sent (m : Mit) (h : (onXon m).1 = .accept) : 0 < m.sent := by
  unfold onXon at h
  by_cases h0 : m.sent = 0
  · simp [h0] at h
  · omega

theorem onXoff_sent (m : Mit) (h : (onXoff m).1 = .accept) : 0 < m.sent := by
  unfold onXoff at h
  by_cases h0 : m.sent = 0
  · simp [h0] at h
  · omega

/-- Consecutive XOFFs are refused: an accepted XOFF found the stream sending, and leaves it
paused. -/
theorem onXoff_accept (m : Mit) (h : (onXoff m).1 = .accept) :
    m.paused = false ∧ (onXoff m).2.paused = true ∧ m.xoffLimit ≤ m.sent ∧
      (m.xoffLimit ≠ 0 → (onXoff m).2.xoffs * m.xoffLimit ≤ m.sent) := by
  unfold onXoff at h ⊢
  by_cases h0 : m.sent = 0
  · simp [h0] at h
  by_cases hp : m.paused = true
  · simp [h0, hp] at h
  by_cases he : m.sent < m.xoffLimit
  · simp [h0, hp, he] at h
  by_cases hf : m.xoffLimit ≠ 0 ∧ satInc m.xoffs > m.sent / m.xoffLimit
  · simp [h0, hp, he, hf] at h
  simp only [h0, hp, he, hf, if_false, Bool.not_eq_true] at h ⊢
  refine ⟨by simpa using hp, rfl, by omega, fun hl => ?_⟩
  have : satInc m.xoffs ≤ m.sent / m.xoffLimit := by
    by_cases hz : m.xoffLimit = 0
    · exact absurd hz hl
    · simp only [ne_eq, hz, not_false_eq_true, gt_iff_lt, true_and, Nat.not_lt] at hf; exact hf
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hl)).mp this

/-- An accepted advisory XON came after the minimum of the two limits of bytes, and the advisory
XONs so far are at most the sent bytes over the advisory-XON limit. -/
theorem onXon_advisory (m : Mit) (hp : m.paused = false) (h : (onXon m).1 = .accept) :
    min m.xoffLimit m.xonLimit ≤ m.sent ∧
      (m.xonLimit ≠ 0 → (onXon m).2.advisory * m.xonLimit ≤ m.sent) := by
  unfold onXon at h ⊢
  by_cases h0 : m.sent = 0
  · simp [h0] at h
  by_cases he : m.sent < min m.xoffLimit m.xonLimit
  · simp [h0, hp, he] at h
  by_cases hf : m.xonLimit ≠ 0 ∧ satInc m.advisory > m.sent / m.xonLimit
  · simp [h0, hp, he, hf] at h
  simp only [h0, hp, he, hf, if_false, Bool.false_eq_true] at h ⊢
  refine ⟨by omega, fun hl => ?_⟩
  have : satInc m.advisory ≤ m.sent / m.xonLimit := by
    simp only [ne_eq, hl, not_false_eq_true, gt_iff_lt, true_and, Nat.not_lt] at hf; exact hf
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hl)).mp this

/-- A resuming XON is accepted once data was sent, and the stream sends again. -/
theorem onXon_resume (m : Mit) (hp : m.paused = true) (hs : 0 < m.sent) :
    onXon m = (.accept, { m with paused := false }) := by
  unfold onXon
  simp [hp, Nat.pos_iff_ne_zero.mp hs]

/-! ## Examples -/

example : readXon [0, 0, 0, 1, 0] = .ok 256 := by decide
example : readXon [0, 0, 0, 0, 0, 7, 7] = .ok 0 := by decide
example : readXon [1, 0, 0, 0, 0] = .error (.unknownVersion 1) := by decide
example : readXon [0, 0, 0] = .error .malformed := by decide
example : readXoff [0] = .ok () := by decide
example : readXoff [] = .error .malformed := by decide
example : rateOf 0 = rateMax ∧ rateOf 3 = 3000 := by decide
example : xonCell 256 = [0, 0, 0, 1, 0] := by decide
-- The consensus defaults (cc_xoff_client = cc_xoff_exit = 500, cc_xon_rate = 500).
example : mitNew 500 500 500 = ⟨122000, 124500, false, 0, 0, 0⟩ := by decide
example : (onXon (mitNew 500 500 500)).1 = .xonBeforeData := by decide
example : (onXoff { mitNew 500 500 500 with sent := 122000 }).1 = .accept := by decide
example : (onXoff { mitNew 500 500 500 with sent := 121999 }).1 = .xoffTooEarly := by decide
example : (onXoff { mitNew 500 500 500 with sent := 122000, paused := true }).1 =
    .consecutiveXoff := by decide
example : (onXon { mitNew 500 500 500 with sent := 124500, advisory := 0 }).1 = .accept := by
  decide
example : (onXon { mitNew 500 500 500 with sent := 124500, advisory := 1 }).1 =
    .advisoryTooFrequent := by decide
example : xoffSendLimit 500 500 = 244000 := by decide

end AnonRpcTor.Spec.FlowXon
