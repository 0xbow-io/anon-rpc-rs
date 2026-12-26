import TlsClient.Proofs.DualFirst
import TlsClient.Proofs.DualPlain
import TlsClient.Proofs.Handle

/-!
# The dual client's HelloRetryRequest

`versions::dual::retried` checks a HelloRetryRequest against the TLS 1.3 view of its offer and
sends the dual ClientHello again, with the share and the cookie changed (RFC 9846 section 4.1.4).
The specification's dual client checks it against the dual offer: `hrr_ok` and `hrr_err` relate
the two, and `retry_dual` is section 4.1.2's second ClientHello of the dual offer.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP

variable {P V H K E D : Type}

/-- Section 4.1.2: the second dual ClientHello is the first with the share and the cookie
changed. -/
theorem retry_dual (env : handshake.Env P V) (o : handshake.OfferData)
    (es : List Tls.Spec.KeyShareEntry) (s12 : List Nat) (r : Tls.Spec.RetryRequest)
    (share : Option Tls.Spec.KeyShareEntry) :
    Tls.Spec.retryHello (dualBuilt env o es none s12) r share =
      dualBuilt env o (match share with | none => es | some e => [e]) r.cookie s12 := by
  unfold Tls.Spec.retryHello dualBuilt
  cases dnsOf env.server <;> cases share <;> cases r.cookie <;>
    by_cases ha : env.config.alpn.val = [] <;> simp only [ha, ite_true, ite_false] <;> rfl

theorem hrr_ok {o o' : Tls.Spec.Offer} (hs : OfferSim o o') {b : Tls.Spec.ServerHello}
    {r : Tls.Spec.RetryRequest} (h : Tls.Spec.checkHelloRetryRequest o b = .ok r) :
    Tls.Spec.checkHelloRetryRequest o' b = .ok r := by
  unfold Tls.Spec.checkHelloRetryRequest at h ⊢
  cases hc : Tls.Spec.checkServerHelloCommon o b true with
  | error a => rw [hc] at h; cases h
  | ok v => rw [common_ok hs hc, hs.groups, hs.shares]; rw [hc] at h; exact h

theorem hrr_err {o o' : Tls.Spec.Offer} (hs : OfferSim o o') {b : Tls.Spec.ServerHello}
    {a : Tls.Spec.AlertDescription} (h : Tls.Spec.checkHelloRetryRequest o b = .error a) :
    Tls.Spec.checkHelloRetryRequest o' b = .error a ∨
      (a = .illegalParameter ∧ b.cipherSuite ∉ o.cipherSuites ∧ b.cipherSuite ∈ o'.cipherSuites) ∨
      (a = .unsupportedExtension ∧ Ext12 b.extensions) := by
  unfold Tls.Spec.checkHelloRetryRequest at h ⊢
  cases hc : Tls.Spec.checkServerHelloCommon o b true with
  | error a0 =>
    rw [hc] at h
    cases h
    rcases common_err hs hc with h1 | h1 | h1
    · left; rw [h1]; rfl
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  | ok v => left; rw [common_ok hs hc, hs.groups, hs.shares]; rw [hc] at h; exact h

end TlsClient.DualP
