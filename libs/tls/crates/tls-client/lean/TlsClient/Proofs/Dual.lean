import TlsClient.Proofs.Versions
import TlsClient.Proofs.Back

/-!
# The client that offers TLS 1.2

`Client::with_tls12` holds a `versions::dual::Dual`, which holds the `Core` that does all the work.
`Dual::new` is `Core::new`, and `Dual::input` is `Core::step`.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

variable {P V H K E D H' K' E' D' : Type} (pinst : prf.PrfProvider P H K E D)
  (vinst : verify.Authenticator V P H' K' E' D')

/-- A `Dual` that `Dual::new` returns holds the `Core` that `Core::new` returns. -/
theorem new_core {p : P} {config : client.Config V} {server : client.ServerName}
    {cached : Option group.NamedGroup} {d : versions.dual.Dual P V H K E D}
    (h : versions.dual.Dual.new pinst vinst p config server cached = ok (.Ok d)) :
    versions.dual.Core.new pinst vinst p config server cached = ok (.Ok d.core) := by
  unfold versions.dual.Dual.new at h
  obtain ⟨r, hr, h⟩ := EncodeP.bind_ok_run h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ok.injEq,
      core.result.Result.Ok.injEq] at h
    subst h
    exact hr

/-- A `Dual` takes its input with `Core::step`. -/
theorem input_eq (d : versions.dual.Dual P V H K E D) (data : Slice Std.U8) :
    versions.dual.Dual.input pinst vinst d data =
      (do
        let (r, c) ← versions.dual.Core.step pinst vinst d.core data
        ok (r, { core := c })) := rfl

end TlsClient.DualP
