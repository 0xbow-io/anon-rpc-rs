import TlsClient.Proofs.Driver

/-!
# The public `Client` from `Client::new`

The exported `Client` is `versions::Client`. `Client::new` builds `client::Client`, the TLS 1.3
client the other theorems are about, and holds it as `Mode::Tls13`. Each method on a `Tls13` client
is the inner client's method, and each method that returns a client returns a `Tls13` client again.
So the public client that `new` and any calls return is a `client::Client` that the same calls
return, and every theorem about `client::Client` holds of it. The methods that handle a secret
first set DIT through `ecc_field::dit::Guard`, which is opaque here; their theorems take only that
`Guard::set` returns (`DitReturns`).
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.VersionsP

variable {P V H K E D H' K' E' D' : Type} (inst : provider.Provider P H K E D)
  (vinst : verify.Authenticator V P H' K' E' D')

/-- The public client that holds `x` as its TLS 1.3 client. -/
abbrev tls13 (x : client.Client P V H K E D) : versions.Client P V H K E D := ⟨.Tls13 x⟩

/-- The one thing the theorems take of `ecc_field::dit::Guard::set`, which is opaque here: it
returns. -/
def DitReturns : Prop := ∃ g, ecc_field.dit.dit_state.Guard.set = ok g

/-- Steps past the DIT guard of a public method. -/
macro "past_guard" hdit:ident f:ident : tactic =>
  `(tactic| (obtain ⟨g, hg⟩ := $hdit; unfold $f; rw [hg, bind_ok]))

/-- `Client::new` is `client::Client::new`, with the client held as `Mode::Tls13`. -/
theorem new_eq (hdit : DitReturns) (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup) :
    versions.Client.new inst vinst p config server cached =
      (do
        let r ← client.Client.new inst vinst p config server cached
        ok (match r with
          | .Ok x => .Ok (tls13 x)
          | .Err e => .Err e)) := by
  past_guard hdit versions.Client.new
  congr 1
  funext r
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, core.convert.FromSame.from]

theorem output_eq (x : client.Client P V H K E D) :
    versions.Client.output inst vinst (tls13 x) = client.Client.output inst vinst x := rfl

theorem status_eq (x : client.Client P V H K E D) :
    versions.Client.status inst vinst (tls13 x) = client.Client.status inst vinst x := rfl

theorem is_connected_eq (x : client.Client P V H K E D) :
    versions.Client.is_connected inst vinst (tls13 x) = client.Client.is_connected inst vinst x :=
  rfl

theorem peer_closed_eq (x : client.Client P V H K E D) :
    versions.Client.peer_closed inst vinst (tls13 x) = client.Client.peer_closed inst vinst x :=
  rfl

theorem has_plaintext_eq (x : client.Client P V H K E D) :
    versions.Client.has_plaintext inst vinst (tls13 x) =
      client.Client.has_plaintext inst vinst x := rfl

theorem error_eq (x : client.Client P V H K E D) :
    versions.Client.error inst vinst (tls13 x) = client.Client.error inst vinst x := rfl

theorem negotiated_group_eq (x : client.Client P V H K E D) :
    versions.Client.negotiated_group inst vinst (tls13 x) =
      client.Client.negotiated_group inst vinst x := rfl

theorem cipher_suite_eq (x : client.Client P V H K E D) :
    versions.Client.cipher_suite inst vinst (tls13 x) =
      client.Client.cipher_suite inst vinst x := rfl

theorem alpn_protocol_eq (x : client.Client P V H K E D) :
    versions.Client.alpn_protocol inst vinst (tls13 x) =
      client.Client.alpn_protocol inst vinst x := rfl

theorem export_eq (hdit : DitReturns) (x : client.Client P V H K E D)
    (label context out : Slice Std.U8) :
    versions.Client.export inst vinst (tls13 x) label context out =
      client.Client.export inst vinst x label context out := by
  past_guard hdit versions.Client.export
  rfl

/-- `version` is TLS 1.3's code once the inner client is connected, and `None` before. -/
theorem version_eq (x : client.Client P V H K E D) :
    versions.Client.version inst vinst (tls13 x) =
      (do
        let b ← client.Client.is_connected inst vinst x
        ok (if b then some messages.TLS13 else none)) := rfl

/-- `suite_code` is the code of the inner client's suite. -/
theorem suite_code_eq (x : client.Client P V H K E D) :
    versions.Client.suite_code inst vinst (tls13 x) =
      (do
        let o ← client.Client.cipher_suite inst vinst x
        match o with
        | some s => do
          let i ← suite.CipherSuite.code s
          ok (some i)
        | none => ok none) := by
  show (do
      let o ← client.Client.cipher_suite inst vinst x
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← suite.CipherSuite.code val
        ok (some i)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
          Std.U16 residual) = _
  congr 1
  funext o
  cases o
  · simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  · rename_i s
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    cases s <;> simp [suite.CipherSuite.code]

theorem consume_output_eq (x : client.Client P V H K E D) (n : Std.Usize) :
    versions.Client.consume_output inst vinst (tls13 x) n =
      (do
        let y ← client.Client.consume_output inst vinst x n
        ok (tls13 y)) := rfl

theorem input_eq {pinst : prf.PrfProvider P H K E D} (hdit : DitReturns)
    (x : client.Client P V H K E D) (data : Slice Std.U8) :
    versions.Client.input pinst vinst (tls13 x) data =
      (do
        let (r, y) ← client.Client.input pinst.providerProviderInst vinst x data
        ok (r, tls13 y)) := by
  past_guard hdit versions.Client.input

theorem read_eq (hdit : DitReturns) (x : client.Client P V H K E D) (out : Slice Std.U8) :
    versions.Client.read inst vinst (tls13 x) out =
      (do
        let (r, y, out1) ← client.Client.read inst vinst x out
        ok (r, tls13 y, out1)) := by
  past_guard hdit versions.Client.read

theorem write_eq (hdit : DitReturns) (x : client.Client P V H K E D) (data : Slice Std.U8) :
    versions.Client.write inst vinst (tls13 x) data =
      (do
        let (r, y) ← client.Client.write inst vinst x data
        ok (r, tls13 y)) := by
  past_guard hdit versions.Client.write

theorem release_buffers_eq (hdit : DitReturns) (x : client.Client P V H K E D) :
    versions.Client.release_buffers inst vinst (tls13 x) =
      (do
        let y ← client.Client.release_buffers inst vinst x
        ok (tls13 y)) := by
  past_guard hdit versions.Client.release_buffers

theorem close_eq (hdit : DitReturns) (x : client.Client P V H K E D) :
    versions.Client.close inst vinst (tls13 x) =
      (do
        let y ← client.Client.close inst vinst x
        ok (tls13 y)) := by
  past_guard hdit versions.Client.close

end TlsClient.VersionsP
