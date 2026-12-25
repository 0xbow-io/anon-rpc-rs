/-
The ntor-v3 congestion-control negotiation, written from tor-spec's extension fields
(`create-created-cells.md`, "Extension fields") and its congestion-control negotiation
(`congestion-control.md`, "Circuit-level negotiation" and "Client checks", from proposal 324).

- A message is `N_EXTENSIONS` (one octet), then that many fields: `EXT_FIELD_TYPE` (one),
  `EXT_FIELD_LEN` (one) and `EXT_FIELD_LEN` octets of `EXT_FIELD`. "All parties MUST reject
  messages that are not well-formed".
- The client asks for congestion control with one `CC_FIELD_REQUEST` (type 1, an empty body).
- The exit answers with `CC_FIELD_RESPONSE` (type 2), one octet `sendme_inc`. The client "MUST
  reject an ntorv3 reply with field EXT_FIELD_TYPE=02, if the client did not include
  EXT_FIELD_TYPE=01", and must reject a malformed response field, a zero `sendme_inc`, or one
  more than one away from the client's current `cc_sendme_inc` consensus parameter.

Arti sets three policies the spec leaves to the client or words otherwise
(tor-proto `NtorV3Client::handle_server_aux_data`): any extension but `CC_FIELD_RESPONSE` is
refused, not ignored; a reply without a response when congestion control was asked for is
refused ("we need to do something since the client and relay are not in agreement"); and a
second response is refused here, where tor-spec has the client take the first and Arti takes
each in turn.
-/

namespace AnonRpcTor.Spec.CcNegotiate

def CC_FIELD_REQUEST : Nat := 1
def CC_FIELD_RESPONSE : Nat := 2

/-- One extension field: its type, its body and the octets after it. -/
def readField : List Nat → Option (Nat × List Nat × List Nat)
  | t :: len :: rest => if len ≤ rest.length then some (t, rest.take len, rest.drop len) else none
  | _ => none

/-- The one field a client takes: `CC_FIELD_RESPONSE` with its one octet, `sendme_inc`. -/
def ccField (t : Nat) (body : List Nat) : Option Nat :=
  match body with
  | [x] => if t = CC_FIELD_RESPONSE then some x else none
  | _ => none

/-- Reads `n` fields, each a response, and at most one of them; `none` refuses the message. -/
def readResponses : Nat → List Nat → Option Nat → Option (Option Nat × List Nat)
  | 0, b, resp => some (resp, b)
  | n + 1, b, resp =>
    match readField b with
    | none => none
    | some (t, body, rest) =>
      match ccField t body, resp with
      | some x, none => readResponses n rest (some x)
      | _, _ => none

/-- The client's request: one `CC_FIELD_REQUEST` when congestion control is on, else none. -/
def request (enabled : Bool) : List Nat := if enabled then [1, CC_FIELD_REQUEST, 0] else [0]

/-- "Client checks": a `sendme_inc` that is not zero and within one of the consensus's. -/
def sendmeIncOk (inc consensus : Nat) : Bool :=
  inc != 0 && inc ≤ consensus + 1 && consensus - 1 ≤ inc

/-- The client's reading of the reply: `none` refuses it, and the circuit closes; `some none`
keeps the circuit's parameters; `some (some inc)` makes `inc` its `sendme_inc`. -/
def accept (enabled : Bool) (consensus : Nat) (msg : List Nat) : Option (Option Nat) :=
  match msg with
  | [] => none
  | n :: rest =>
    match readResponses n rest none with
    | some (resp, []) =>
      match enabled, resp with
      | false, none => some none
      | true, some inc => if sendmeIncOk inc consensus then some (some inc) else none
      | _, _ => none
    | _ => none

/-- "Client checks": a `sendme_inc` the client takes is not zero and within one of the
consensus's. -/
theorem accept_inc_ok (enabled : Bool) (c : Nat) (msg : List Nat) (inc : Nat)
    (h : accept enabled c msg = some (some inc)) : enabled = true ∧ sendmeIncOk inc c = true := by
  unfold accept at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h; subst h; exact ⟨rfl, by assumption⟩
        · simp at h
      · simp at h
    · simp at h

/-- A client that did not ask for congestion control takes no response. -/
theorem accept_unrequested (c : Nat) (msg : List Nat) (inc : Nat) :
    accept false c msg ≠ some (some inc) := fun h => by
  simpa using (accept_inc_ok false c msg inc h).1

#guard readField (request true).tail = some (CC_FIELD_REQUEST, [], [])
#guard accept true 31 [1, 2, 1, 31] = some (some 31)
#guard accept true 31 [1, 2, 1, 32] = some (some 32)
#guard accept true 31 [1, 2, 1, 33] = none
#guard accept true 1 [1, 2, 1, 0] = none
#guard accept true 31 [0] = none
#guard accept false 31 [0] = some none
#guard accept false 31 [1, 2, 1, 31] = none
#guard accept true 31 [1, 2, 1, 31, 0] = none
#guard accept true 31 [2, 2, 1, 31, 2, 1, 31] = none
#guard accept true 31 [1, 3, 0] = none
#guard accept true 31 [1, 2, 2, 31, 0] = none
#guard accept true 255 [1, 2, 1, 255] = some (some 255)

end AnonRpcTor.Spec.CcNegotiate
