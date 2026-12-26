import Tls.Spec.Authentic12
import TlsClient.Proofs.Authentic

/-!
# A connected TLS 1.2 client has an authenticated server

`Tls.Spec.Tls12.Run12` reaches a connected client only after the checks that
`Tls.Spec.Tls12.Authentic12` names: every step keeps `Checked12`, and the connected state's is
`Authentic12`.
-/

namespace TlsClient.Auth12P

open Tls.Spec Tls.Spec.Tls12
open TlsClient.SessionP (bind_inv)

variable {K : Type}

theorem pure_inv {s s' : Session12} {sent sent' : Sent12}
    (h : (pure (s, sent) : Except AlertDescription (Session12 × Sent12)) = .ok (s', sent')) :
    s' = s ∧ sent' = sent := by
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- A step of the handshake keeps what the states before it checked. -/
theorem step_checked12 {cfg : Config12 K} {fresh : NamedGroup → ClientKey} {s s' : Session12}
    {msg : ByteArray} {sent : Sent12} (hc : Checked12 cfg s)
    (hs : clientStep12 cfg fresh s msg = .ok (s', sent)) : Checked12 cfg s' := by
  cases s with
  | waitServerHello =>
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨acc, hacc, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨msg, hacc, rfl⟩
    · obtain ⟨rfl, -⟩ := pure_inv hs
      trivial
  | waitCertificate acc t =>
    obtain ⟨sh, h1, ht⟩ := hc
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨chain, hch, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨sh, msg, ByteArray.empty, h1, hch, by rw [ht, ByteArray.append_empty]⟩
    · obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨sh, h1, ht⟩
  | waitKeyExchange acc chain pending t =>
    obtain ⟨sh, cert, mid, h1, h2, ht⟩ := hc
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨u, -, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨sh, cert, mid ++ msg, h1, h2, by rw [ht]; simp only [ByteArray.append_assoc]⟩
    · obtain ⟨⟨g, point⟩, hske, hs⟩ := bind_inv hs
      obtain ⟨⟨pub, pre⟩, hag, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨sh, cert, msg, mid, ByteArray.empty, chain, g, point, fresh g, h1, h2, hske, hag,
        by rw [ht, ByteArray.append_empty]⟩
    · obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨sh, cert, mid, h1, h2, ht⟩
  | waitDoneOrRequest acc pub pre t =>
    obtain ⟨sh, cert, ske, mid, rest, chain, g, point, key, h1, h2, h3, h4, ht⟩ := hc
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨u, -, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨sh, cert, ske, mid, rest ++ msg, chain, g, point, key, h1, h2, h3, h4,
        by rw [ht]; simp only [ByteArray.append_assoc]⟩
    · obtain ⟨u, hd, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨pub, pre, t, msg, false, ⟨sh, cert, ske, mid, rest, chain, g, point, key, h1, h2, h3,
        h4, ht⟩, hd, rfl, rfl⟩
    · obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨sh, cert, ske, mid, rest, chain, g, point, key, h1, h2, h3, h4, ht⟩
  | waitDone acc pub pre t =>
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨u, hd, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨pub, pre, t, msg, true, hc, hd, rfl, rfl⟩
    · obtain ⟨rfl, -⟩ := pure_inv hs
      exact hc
  | waitChangeCipherSpec acc f t =>
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨rfl, -⟩ := pure_inv hs
      exact hc
  | waitFinished acc f t =>
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨u, hfin, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact ⟨t, msg, hc, hfin⟩
    · obtain ⟨rfl, -⟩ := pure_inv hs
      exact hc
  | connected acc f =>
    simp only [clientStep12] at hs
    split_ifs at hs
    · obtain ⟨u, -, hs⟩ := bind_inv hs
      obtain ⟨rfl, -⟩ := pure_inv hs
      exact hc

theorem reads_checked12 {cfg : Config12 K} {c c' : Conn12} (hr : Reads12 cfg c c')
    (hc : Checked12 cfg c.session) : Checked12 cfg c'.session := by
  induction hr with
  | refl => exact hc
  | message _ _ _ _ hs ih => exact step_checked12 ih hs

theorem receives_checked12 {cfg : Config12 K} {c c' : Conn12} {r : Record}
    (hr : Receives12 cfg c r c') (hc : Checked12 cfg c.session) : Checked12 cfg c'.session := by
  cases hr with
  | changeCipherSpec _ _ hs =>
    rw [hs] at hc
    exact hc
  | handshake _ _ h _ => exact reads_checked12 h hc
  | alert => exact hc
  | closeNotify => exact hc
  | applicationData => exact hc

/-- Every client that the server's octets lead to has checked what its state says. -/
theorem run_checked12 {cfg : Config12 K} {b : ByteArray} {c : Conn12} (hr : Run12 cfg b c) :
    Checked12 cfg c.session := by
  induction hr with
  | start => trivial
  | record _ _ hr ih => exact receives_checked12 hr ih
  | ignored _ _ _ ih => exact ih

/-- **A connected TLS 1.2 client has an authenticated server.** Whatever the server's octets, the
client is connected only after RFC 5246 section 7.3's handshake: the server's certified key signed
its ECDH parameters and the two randoms, the client's flight and master secret come from that
agreement, and the server's Finished verified over every message through the client's. -/
theorem run_authentic12 {cfg : Config12 K} {b : ByteArray} {c : Conn12} {acc : Accepted}
    {f : Flight} (hr : Run12 cfg b c) (hs : c.session = .connected acc f) :
    Authentic12 cfg acc f := by
  have := run_checked12 hr
  rw [hs] at this
  exact this

/-- Application data reaches the caller only after the handshake: before the client is
connected, it has received none. -/
theorem run_received12 {cfg : Config12 K} {b : ByteArray} {c : Conn12} (hr : Run12 cfg b c) :
    c.received = ByteArray.empty ∨ ∃ acc f, c.session = .connected acc f := by
  have keeps : ∀ {c c' : Conn12}, Reads12 cfg c c' → c'.received = c.received ∧
      ((∃ acc f, c.session = .connected acc f) → ∃ acc f, c'.session = .connected acc f) := by
    intro c c' hr
    induction hr with
    | refl => exact ⟨rfl, id⟩
    | message _ _ _ _ hs ih =>
      refine ⟨ih.1, fun h => ?_⟩
      obtain ⟨acc, f, he⟩ := ih.2 h
      rw [he] at hs
      simp only [clientStep12] at hs
      split_ifs at hs
      · obtain ⟨u, -, hs⟩ := bind_inv hs
        obtain ⟨rfl, -⟩ := pure_inv hs
        exact ⟨acc, f, rfl⟩
  induction hr with
  | start => exact Or.inl rfl
  | @record _ c c' _ _ _ hr ih =>
    cases hr with
    | changeCipherSpec _ _ hs =>
      rcases ih with h | ⟨acc, f, h⟩
      · exact Or.inl h
      · rw [hs] at h; cases h
    | handshake _ _ hr _ =>
      obtain ⟨h1, h2⟩ := keeps hr
      exact ih.imp (fun h => h1.trans h) h2
    | alert => exact ih
    | closeNotify => exact ih
    | applicationData _ hs =>
      refine Or.inr ?_
      cases hc : c.session <;> rw [hc] at hs <;>
        first | exact ⟨_, _, rfl⟩ | (simp [Session12.negotiating] at hs)
  | ignored _ _ _ ih => exact ih

end TlsClient.Auth12P
