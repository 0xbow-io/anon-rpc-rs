/-
`FastClient::start` against tor-spec's CREATE_FAST client (section 5.1.3, `Spec.Fast`): the
client sends `X` and keeps it, so the `X` its `finish` uses is the one the CREATE_FAST cell
carried.
-/
import AnonRpcTor.Proofs.FastFinish

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Fast

/-- `start` sends the entropy it is given as `X` and keeps the same `X`. -/
theorem start_spec (x : Array Std.U8 20#usize) :
    handshake.FastClient.start x ⦃ p => p.2 = x ∧ p.1.entropy = x ⦄ := by
  simp [handshake.FastClient.start, WP.spec_ok]

/-- A client `start` made finishes as tor-spec's client for the `X` it sent. -/
theorem start_finish (x : Array Std.U8 20#usize) (c : handshake.FastClient)
    (sent : Array Std.U8 20#usize) (h : handshake.FastClient.start x = ok (c, sent))
    (reply out : Slice Std.U8) (hout : out.length + 20 ≤ Usize.max) :
    handshake.FastClient.finish c reply out ⦃ r =>
      Matches out (Spec.Fast.clientFinish (oct sent.val) (oct reply.val) out.length) r ⦄ := by
  simp only [handshake.FastClient.start, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact finish_spec _ reply out hout

end AnonRpcTor.Proofs.Fast
