/-
Stream-level SENDMEs, from tor-spec `flow-control.md` ("Legacy Stream-level flow control"): a
stream SENDME adds one increment to the stream's package window, and its body "SHOULD be
ignored". Under congestion control edges no longer use stream SENDME windows
(`congestion-control.md`), so a stream SENDME there is a protocol violation.

The body check is Arti's policy, which sets ours: a body is read as tor-spec's SENDME body
(`Relay.parseSendme`); it is accepted when it is ignored (version 0 or empty) or a version 1 body
whose tag is a whole relay digest, 20 octets, or a CGO tag, 16; anything else is malformed.
-/
import AnonRpcTor.Spec.Relay

namespace AnonRpcTor.Spec.FlowStream

open AnonRpcTor.Spec

/-- The tag lengths a version 1 stream SENDME may carry. -/
def tagLens : List Nat := [16, 20]

/-- A stream SENDME body is accepted. -/
def bodyOk : SendmeParse → Bool
  | .ignore => true
  | .v1 tag => tagLens.contains tag.length
  | .short => false
  | .unknown _ => false

example : bodyOk (parseSendme []) = true := by decide
example : bodyOk (parseSendme (1 :: 0 :: 20 :: List.replicate 20 0)) = true := by decide
example : bodyOk (parseSendme (1 :: 0 :: 3 :: [0, 0, 0])) = false := by decide

end AnonRpcTor.Spec.FlowStream
