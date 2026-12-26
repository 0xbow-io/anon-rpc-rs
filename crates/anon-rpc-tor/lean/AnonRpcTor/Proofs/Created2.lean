/-
`parse_created2` (`src/circuit.rs`) against tor-spec's CREATED2 body (`Spec.parseExtended2`,
section 5.1 of tor-spec: `HLEN (2) | HDATA`). `on_created` reads a CREATED2 body through the
same `length_prefixed`.
-/
import AnonRpcTor.Proofs.Relay

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Created2

open AnonRpcTor.Spec AnonRpcTor.Proofs

/-- A CREATED2 parse's result as the specification's: `HDATA`, or `none` for a short body. -/
def created2View : core.result.Result (Slice Std.U8) circuit.CircuitError → Option (Option (List Nat))
  | .Ok d => some (some (nats d.val))
  | .Err (.Relay .Truncated) => some none
  | .Err _ => none

/-- `length_prefixed`, and so `parse_created2`, reads every CREATED2 body as
`Spec.parseExtended2` does: `HDATA` when the body holds the `HLEN` octets it announces, and
`Truncated` otherwise. -/
theorem length_prefixed_spec (body : Slice Std.U8) :
    circuit.length_prefixed body ⦃ r => created2View r = some (parseExtended2 (nats body.val)) ⦄ := by
  unfold circuit.length_prefixed
  simp only [wire.Reader.new, u16_eq, bind_ok]
  by_cases h2 : 2 ≤ body.val.length
  · simp [h2, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, take_eq, u16_make_be, lift, core.result.Result.map_err,
      circuit.length_prefixed.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedCircuitError,
      circuit.length_prefixed.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedCircuitError,
      circuit.length_prefixed.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedCircuitError.call_once,
      circuit.length_prefixed.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedCircuitError.call_once]
    by_cases hn : be ((nats body.val).take 2) ≤ body.val.length - 2
    · simp only [nats] at hn
      simp [hn, created2View, parseExtended2, nats, List.map_take, List.map_drop]
      omega
    · simp only [nats] at hn
      simp [hn, created2View, parseExtended2, nats, List.map_take, List.map_drop]
      omega
  · simp [h2, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, created2View, parseExtended2, nats, core.result.Result.map_err,
      circuit.length_prefixed.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedCircuitError,
      circuit.length_prefixed.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedCircuitError.call_once]
    omega

/-- `parse_created2` reads every CREATED2 body as `Spec.parseExtended2` does. -/
theorem parse_created2_spec (body : Slice Std.U8) :
    circuit.parse_created2 body ⦃ r => created2View r = some (parseExtended2 (nats body.val)) ⦄ := by
  unfold circuit.parse_created2
  exact length_prefixed_spec body

end AnonRpcTor.Proofs.Created2
