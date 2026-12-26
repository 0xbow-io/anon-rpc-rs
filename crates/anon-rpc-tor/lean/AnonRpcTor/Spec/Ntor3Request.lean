/-
The extensions an ntor-v3 client puts in its CREATE2 message, written from tor-spec's extension
fields (`create-created-cells.md`, from proposal 332), proposal 324's congestion-control request
and proposal 359's subprotocol request for Counter Galois Onion (CGO) relay crypto.

- A message is `N_EXTENSIONS` (one octet), then that many fields as `CcNegotiate.readField` reads
  them: `EXT_FIELD_TYPE`, `EXT_FIELD_LEN` and the body.
- `CC_FIELD_REQUEST` (type 1) has an empty body.
- `SUBPROTOCOL_REQUEST` (type 3) has a body of `(protocol id, version)` octet pairs; CGO is the
  pair `(Relay, 6)`, `Relay` being protocol id 2.

The client sends one of three messages: no extension; a congestion-control request; or a
congestion-control request and a subprotocol request for CGO (`encode`). `classify` reads a
message back to which of the three it asks for: a malformed message, a subprotocol body of odd
length, octets after the fields, or a CGO request without congestion control is none of them.
-/
import AnonRpcTor.Spec.CcNegotiate

namespace AnonRpcTor.Spec.Ntor3Request

open AnonRpcTor.Spec.CcNegotiate

def SUBPROTOCOL_REQUEST : Nat := 3
def PROTOCOL_RELAY : Nat := 2
def RELAY_CRYPT_CGO : Nat := 6

/-- The client's three requests. -/
inductive Request where
  | plain
  | congestionControl
  | cgo
deriving DecidableEq, Repr

/-- The message for each request. -/
def encode : Request → List Nat
  | .plain => [0]
  | .congestionControl => [1, CC_FIELD_REQUEST, 0]
  | .cgo => [2, CC_FIELD_REQUEST, 0, SUBPROTOCOL_REQUEST, 2, PROTOCOL_RELAY, RELAY_CRYPT_CGO]

/-- A subprotocol request's body: whether one of its pairs is `(Relay, 6)`, or `none` for a body
that is not whole pairs. -/
def asksCgo (body : List Nat) : Option Bool :=
  if body.length % 2 = 0 then
    some (decide (∃ m < body.length / 2,
      body[2 * m]! = PROTOCOL_RELAY ∧ body[2 * m + 1]! = RELAY_CRYPT_CGO))
  else none

/-- Reads `n` fields: whether one asks for congestion control, whether one asks for CGO, and the
octets after them; `none` for a malformed field or subprotocol body. -/
def readRequests : Nat → List Nat → Bool → Bool → Option (Bool × Bool × List Nat)
  | 0, b, cc, cgo => some (cc, cgo, b)
  | n + 1, b, cc, cgo =>
    match readField b with
    | none => none
    | some (t, body, rest) =>
      match (if t = SUBPROTOCOL_REQUEST then asksCgo body else some false) with
      | none => none
      | some w => readRequests n rest (cc || decide (t = CC_FIELD_REQUEST)) (cgo || w)

/-- Which of the three requests a message is. -/
def classify (msg : List Nat) : Option Request :=
  match msg with
  | [] => none
  | n :: rest =>
    match readRequests n rest false false with
    | some (cc, cgo, []) =>
      match cc, cgo with
      | false, false => some .plain
      | true, false => some .congestionControl
      | true, true => some .cgo
      | false, true => none
    | _ => none

/-- Each message reads back as its own request. -/
theorem classify_encode (r : Request) : classify (encode r) = some r := by
  cases r <;> decide

end AnonRpcTor.Spec.Ntor3Request
