import TlsClient.Proofs.Versions
import TlsClient.Proofs.Back

/-!
# The step of the client that offers TLS 1.2

`Client::with_tls12` holds a `versions::dual::Dual`: a `Core`, which does all the work, and a
`Step`, which `Dual::new` fills with the function pointer `Core::step`. Aeneas translates no
function pointer, so `Step`, `Step::of` and `Step::call` are opaque here. The theorems about the
client take one premise of them, `StepCalls`: calling the `Step` that `Step::of` returns is a call
of `Core::step`. It stands for one call through a function pointer.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

variable {P V H K E D H' K' E' D' : Type} (pinst : prf.PrfProvider P H K E D)
  (vinst : verify.Authenticator V P H' K' E' D')

/-- The one thing the theorems take of `versions::dual::step::Step`, which is opaque here: the
`Step` that `Step::of` returns calls `Core::step`. -/
def StepCalls : Prop :=
  ∀ core data,
    (do
      let s ← versions.dual.step.Step.of pinst vinst
      versions.dual.step.Step.call pinst.providerProviderInst s core data) =
      versions.dual.Core.step pinst vinst core data

/-- The `Step` a `Dual` holds is the one `Step::of` returns. -/
def Stepped (d : versions.dual.Dual P V H K E D) : Prop :=
  versions.dual.step.Step.of pinst vinst = ok d.step

/-- A `Dual` that `Dual::new` returns holds the `Core` that `Core::new` returns, and the `Step`
that `Step::of` returns. -/
theorem new_stepped {p : P} {config : client.Config V} {server : client.ServerName}
    {cached : Option group.NamedGroup} {d : versions.dual.Dual P V H K E D}
    (h : versions.dual.Dual.new pinst vinst p config server cached = ok (.Ok d)) :
    Stepped pinst vinst d ∧
      versions.dual.Core.new pinst vinst p config server cached = ok (.Ok d.core) := by
  unfold versions.dual.Dual.new at h
  obtain ⟨r, hr, h⟩ := EncodeP.bind_ok_run h
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨s, hs, h⟩ := EncodeP.bind_ok_run h
    simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    exact ⟨hs, hr⟩

/-- Under `StepCalls`, a `Dual` whose `Step` came from `Step::of` takes its input with
`Core::step`, and keeps its `Step`. -/
theorem input_eq (hstep : StepCalls pinst vinst) (d : versions.dual.Dual P V H K E D)
    (hd : Stepped pinst vinst d) (data : Slice Std.U8) :
    versions.dual.Dual.input pinst.providerProviderInst vinst d data =
      (do
        let (r, c) ← versions.dual.Core.step pinst vinst d.core data
        ok (r, { d with core := c })) := by
  unfold versions.dual.Dual.input
  have h := hstep d.core data
  rw [hd, bind_ok] at h
  rw [h]

end TlsClient.DualP
