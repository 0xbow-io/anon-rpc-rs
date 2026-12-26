import TlsClient.Proofs.Public

/-!
# What a connected client has checked

`Tls.Spec.Run` is the specification's client over every octet of the server. This module proves
that it reaches the connected state only for an authenticated server. The server sent a certificate
chain that validates and signed the transcript with that chain's key, and its Finished
authenticates the whole handshake. The client's own ClientHello is in that transcript.
-/

namespace TlsClient.SessionP

open Tls.Spec

variable {K : Type}

/-- The server proved its identity in `messages`, which begin with the client's own: it sent a
Certificate whose chain validates to `key`, and a CertificateVerify whose signature by `key`, under
a scheme that the client offered and `key` signs with, is over every message before it. -/
def Proven (cfg : ClientConfig K) (h : Hello) (H : Sha2.Spec.HashFunction) (messages : List ByteArray) :
    Prop :=
  ∃ (before : List ByteArray) (cert cvMsg : ByteArray) (c : Certificate) (key : K)
    (cv : CertificateVerify),
    messages = before ++ [cert] ++ [cvMsg] ∧ h.messages <+: before ∧
    decodeMessage HandshakeType.certificate decodeCertificateBody cert = .ok c ∧
    cfg.auth.authenticate (c.entries.map (·.certData)) = .ok key ∧
    decodeMessage HandshakeType.certificateVerify decodeCertificateVerifyBody cvMsg = .ok cv ∧
    cv.algorithm ∈ cfg.signatureAlgorithms ∧ cv.algorithm ∈ (cfg.auth.kind key).schemes ∧
    cfg.auth.verify key cv.algorithm
      (certificateVerifyContent true (transcriptHash H (before ++ [cert]))) cv.signature = true

/-- `e` is `e₀` after some updates of its traffic secrets (section 7.2). -/
inductive Later (e₀ : Established) : Established → Prop where
  | refl : Later e₀ e₀
  | server {e : Established} {s : ByteArray} (he : Later e₀ e)
      (hs : nextApplicationTrafficSecret e.suite.hash e.serverApp = some s) :
      Later e₀ { e with serverApp := s }
  | client {e : Established} {s : ByteArray} (he : Later e₀ e)
      (hs : nextApplicationTrafficSecret e.suite.hash e.clientApp = some s) :
      Later e₀ { e with clientApp := s, keyUpdatesSent := e.keyUpdatesSent + 1 }

/-- Updates keep the suite, the group, the exporter's secret and the application protocol. -/
theorem Later.same {e₀ e : Established} (h : Later e₀ e) : e.suite = e₀.suite ∧
    e.group = e₀.group ∧ e.exporter = e₀.exporter ∧ e.alpn = e₀.alpn := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl⟩
  | server _ _ ih => exact ih
  | client _ _ ih => exact ih

/-- The handshake that led to `e`: the server proved its identity, its Finished is the HMAC of the
transcript through the CertificateVerify, and `e`'s secrets come from that handshake's. -/
def Authentic (cfg : ClientConfig K) (h : Hello) (e : Established) : Prop :=
  ∃ (n : Negotiated) (finished verify : ByteArray) (e₀ : Established) (sent : List ByteArray),
    Proven cfg h n.suite.hash n.messages ∧
    decodeMessage HandshakeType.finished (decodeFinishedBody n.suite.hash.L) finished = .ok verify ∧
    checkFinished n.suite.hash n.serverHs (transcriptHash n.suite.hash n.messages) verify = .ok () ∧
    onFinished n finished verify = .ok (e₀, sent) ∧ e₀.suite = n.suite ∧ Later e₀ e

/-- What each state of the handshake has checked so far. -/
def Checked (cfg : ClientConfig K) (h : Hello) : Session → Prop
  | .waitSh w => h.messages <+: w.messages
  | .waitEe n | .waitCertCr n | .waitCert n => h.messages <+: n.messages
  | .waitCv n chain => ∃ before cert c, n.messages = before ++ [cert] ∧ h.messages <+: before ∧
      decodeMessage HandshakeType.certificate decodeCertificateBody cert = .ok c ∧
      chain = c.entries.map (·.certData)
  | .waitFinished n => Proven cfg h n.suite.hash n.messages
  | .connected e => Authentic cfg h e

theorem ensure_inv {b : Bool} {a : AlertDescription} {u : Unit} (h : ensure b a = .ok u) :
    b = true := by
  cases b with
  | true => rfl
  | false => cases h

theorem bind_inv {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem decoded_inv {α : Type} {x : Except DecodeError α} {a : α} (h : decoded x = .ok a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok a' => cases h; rfl

theorem grows {l m : List ByteArray} {x : List ByteArray} (h : l <+: m) : l <+: m ++ x :=
  h.trans (List.prefix_append _ _)

theorem certificate_checked {cfg : ClientConfig K} {h : Hello} {n n' : Negotiated}
    {msg : ByteArray} {chain : List ByteArray} {c : Certificate} (hp : h.messages <+: n.messages)
    (hd : decodeMessage HandshakeType.certificate decodeCertificateBody msg = .ok c)
    (hs : onCertificate n msg c = .ok (n', chain)) : Checked cfg h (.waitCv n' chain) := by
  unfold onCertificate at hs
  obtain ⟨_, -, hs⟩ := bind_inv hs
  obtain ⟨_, -, hs⟩ := bind_inv hs
  obtain ⟨_, -, hs⟩ := bind_inv hs
  cases hs
  exact ⟨n.messages, msg, c, rfl, hp, hd, rfl⟩

/-- A handshake message keeps what the states before it checked. -/
theorem step_checked {cfg : ClientConfig K} {fresh : NamedGroup → ClientKey} {h : Hello}
    {s s' : Session} {msg : ByteArray} {sent : List ByteArray} (hc : Checked cfg h s)
    (hs : clientStep cfg fresh s msg = .ok (s', sent)) : Checked cfg h s' := by
  cases s with
  | waitSh w =>
    have hc : h.messages <+: w.messages := hc
    unfold clientStep at hs
    dsimp only at hs
    split at hs
    · cases hs
    split at hs
    · cases hs
    obtain ⟨sh, -, hs⟩ := bind_inv hs
    split at hs
    · obtain ⟨w', hw, hs⟩ := bind_inv hs
      cases hs
      rw [onRetry_eq] at hw
      obtain ⟨_, -, hw⟩ := except_inv hw
      obtain ⟨_, -, hw⟩ := except_inv hw
      obtain ⟨_, -, hw⟩ := except_inv hw
      obtain ⟨_, -, hw⟩ := except_inv hw
      cases hw
      exact grows hc
    · obtain ⟨n, hn, hs⟩ := bind_inv hs
      cases hs
      unfold onServerHello at hn
      obtain ⟨sel, -, hn⟩ := bind_inv hn
      split at hn
      · cases hn
      · cases hn
      split at hn
      · cases hn
      obtain ⟨_, -, hn⟩ := bind_inv hn
      obtain ⟨_, -, hn⟩ := bind_inv hn
      obtain ⟨_, -, hn⟩ := bind_inv hn
      obtain ⟨_, -, hn⟩ := bind_inv hn
      cases hn
      exact grows hc
  | waitEe n =>
    have hc : h.messages <+: n.messages := hc
    unfold clientStep at hs
    dsimp only at hs
    split at hs
    · cases hs
    obtain ⟨ee, -, hs⟩ := bind_inv hs
    obtain ⟨n', hn, hs⟩ := bind_inv hs
    cases hs
    unfold onEncryptedExtensions at hn
    obtain ⟨_, -, hn⟩ := bind_inv hn
    dsimp only at hn
    split at hn
    · cases hn; exact grows hc
    · obtain ⟨_, -, hn⟩ := bind_inv hn
      cases hn; exact grows hc
  | waitCertCr n =>
    have hc : h.messages <+: n.messages := hc
    unfold clientStep at hs
    dsimp only at hs
    split at hs
    · obtain ⟨cr, -, hs⟩ := bind_inv hs
      obtain ⟨n', hn, hs⟩ := bind_inv hs
      cases hs
      unfold onCertificateRequest at hn
      obtain ⟨_, -, hn⟩ := bind_inv hn
      obtain ⟨_, -, hn⟩ := bind_inv hn
      cases hn; exact grows hc
    split at hs
    · obtain ⟨c, hd, hs⟩ := bind_inv hs
      obtain ⟨⟨n', chain⟩, hn, hs⟩ := bind_inv hs
      cases hs
      exact certificate_checked hc (decoded_inv hd) hn
    · cases hs
  | waitCert n =>
    unfold clientStep at hs
    dsimp only at hs
    split at hs
    · cases hs
    obtain ⟨c, hd, hs⟩ := bind_inv hs
    obtain ⟨⟨n', chain⟩, hn, hs⟩ := bind_inv hs
    cases hs
    exact certificate_checked hc (decoded_inv hd) hn
  | waitCv n chain =>
    obtain ⟨before, cert, c, hm, hp, hd, rfl⟩ := hc
    unfold clientStep at hs
    dsimp only at hs
    split at hs
    · cases hs
    obtain ⟨cv, hcv, hs⟩ := bind_inv hs
    obtain ⟨n', hn, hs⟩ := bind_inv hs
    cases hs
    unfold onCertificateVerify at hn
    obtain ⟨key, hk, hn⟩ := bind_inv hn
    obtain ⟨_, h1, hn⟩ := bind_inv hn
    obtain ⟨_, h2, hn⟩ := bind_inv hn
    obtain ⟨_, h3, hn⟩ := bind_inv hn
    cases hn
    refine ⟨before, cert, msg, c, key, cv, by simp [hm], hp, hd, hk, decoded_inv hcv,
      by simpa using ensure_inv h1, by simpa using ensure_inv h2, ?_⟩
    have h3 := ensure_inv h3
    rw [hm] at h3
    exact h3
  | waitFinished n =>
    have hc : Proven cfg h n.suite.hash n.messages := hc
    unfold clientStep at hs
    dsimp only at hs
    split at hs
    · cases hs
    obtain ⟨f, hf, hs⟩ := bind_inv hs
    obtain ⟨⟨e, sent'⟩, hn, hs⟩ := bind_inv hs
    cases hs
    have hn' := hn
    unfold onFinished at hn
    obtain ⟨_, h1, hn⟩ := bind_inv hn
    obtain ⟨_, -, hn⟩ := bind_inv hn
    obtain ⟨_, -, hn⟩ := bind_inv hn
    obtain ⟨_, -, hn⟩ := bind_inv hn
    obtain ⟨_, -, hn⟩ := bind_inv hn
    obtain ⟨_, -, hn⟩ := bind_inv hn
    have he : e.suite = n.suite := by cases hn; rfl
    exact ⟨n, msg, f, e, sent', hc, decoded_inv hf, h1, hn', he, .refl⟩
  | connected e => cases hs

theorem update_checked {cfg : ClientConfig K} {h : Hello} {e e' : Established}
    (hc : Authentic cfg h e) (hu : updateClient e = some e') : Authentic cfg h e' := by
  obtain ⟨n, m, v, e₀, sent, h1, h2, h3, h4, h5, h6⟩ := hc
  unfold updateClient at hu
  split at hu
  swap
  · cases hu
  cases hn : nextApplicationTrafficSecret e.suite.hash e.clientApp with
  | none => rw [hn] at hu; cases hu
  | some s =>
    rw [hn] at hu
    cases hu
    exact ⟨n, m, v, e₀, sent, h1, h2, h3, h4, h5, .client h6 hn⟩

theorem post_checked {cfg : ClientConfig K} {h : Hello} {e e' : Established} {msg : ByteArray}
    {b : Bool} (hc : Authentic cfg h e) (hp : postHandshake e msg = .ok (e', b)) :
    Authentic cfg h e' := by
  unfold postHandshake at hp
  dsimp only at hp
  split at hp
  · cases hp; exact hc
  split at hp
  · obtain ⟨_, -, hp⟩ := bind_inv hp
    obtain ⟨s, hs, hp⟩ := bind_inv hp
    cases hp
    obtain ⟨n, m, v, e₀, sent, h1, h2, h3, h4, h5, h6⟩ := hc
    refine ⟨n, m, v, e₀, sent, h1, h2, h3, h4, h5, .server h6 ?_⟩
    cases hn : nextApplicationTrafficSecret e.suite.hash e.serverApp with
    | none => rw [hn] at hs; cases hs
    | some s' => rw [hn] at hs; cases hs; rfl
  · cases hp

theorem takes_checked {cfg : ClientConfig K} {h : Hello} {s s' : Session} {msg : ByteArray}
    (hc : Checked cfg h s) (ht : Takes cfg s msg s') : Checked cfg h s' := by
  cases ht with
  | handshake _ hs => exact step_checked hc hs
  | post hp => exact post_checked hc hp
  | update hp hu => exact update_checked (post_checked hc hp) hu

theorem reads_checked {cfg : ClientConfig K} {h : Hello} {c c' : Connection}
    (hc : Checked cfg h c.session) (hr : Reads cfg c c') : Checked cfg h c'.session := by
  induction hr with
  | refl => exact hc
  | message _ _ _ hs _ ih => exact takes_checked ih hs

theorem receives_checked {cfg : ClientConfig K} {h : Hello} {c c' : Connection} {r : Record}
    (hc : Checked cfg h c.session) (hr : Receives cfg c r c') : Checked cfg h c'.session := by
  cases hr with
  | handshake _ _ hr _ => exact reads_checked (by exact hc) hr
  | changeCipherSpec => exact hc
  | userCanceled => exact hc
  | closeNotify => exact hc
  | applicationData => exact hc

/-- Every client that `Run` reaches has made the checks of its state. -/
theorem run_checked {cfg : ClientConfig K} {h : Hello} {b : ByteArray} {c : Connection}
    (hr : Run cfg h b c) : Checked cfg h c.session := by
  induction hr with
  | start => exact List.prefix_rfl
  | record _ _ hr ih => exact receives_checked ih hr
  | update _ hs hu ih => rw [hs] at ih; exact update_checked ih hu
  | ignored _ _ _ ih => exact ih

/-- A connected client has an authenticated server. -/
theorem run_authentic {cfg : ClientConfig K} {h : Hello} {b : ByteArray} {c : Connection}
    {e : Established} (hr : Run cfg h b c) (hs : c.session = .connected e) :
    Authentic cfg h e := by
  have := run_checked hr
  rw [hs] at this
  exact this

/-- Application data reaches the caller only from an authenticated server: before the client is
connected, it has received none. -/
theorem run_received {cfg : ClientConfig K} {h : Hello} {b : ByteArray} {c : Connection}
    (hr : Run cfg h b c) : c.received = ByteArray.empty ∨ ∃ e, c.session = .connected e := by
  have keeps : ∀ {c c' : Connection}, Reads cfg c c' → c'.received = c.received ∧
      ((∃ e, c.session = .connected e) → ∃ e, c'.session = .connected e) := by
    intro c c' hr
    induction hr with
    | refl => exact ⟨rfl, id⟩
    | message _ _ _ hs _ ih =>
      refine ⟨ih.1, fun h => ?_⟩
      obtain ⟨e, he⟩ := ih.2 h
      rw [he] at hs
      cases hs with
      | handshake _ hs => cases hs
      | post => exact ⟨_, rfl⟩
      | update => exact ⟨_, rfl⟩
  induction hr with
  | start => exact Or.inl rfl
  | @record _ c c' _ _ _ hr ih =>
    cases hr with
    | handshake _ _ hr _ =>
      obtain ⟨h1, h2⟩ := keeps hr
      exact ih.imp (fun h => h1.trans h) h2
    | changeCipherSpec => exact ih
    | userCanceled => exact ih
    | closeNotify => exact ih
    | applicationData _ _ _ hs =>
      refine Or.inr ?_
      cases hc : c.session <;> rw [hc] at hs <;>
        first | exact ⟨_, rfl⟩ | (simp [Session.handshaking] at hs)
  | update _ hs _ _ => exact Or.inr ⟨_, rfl⟩
  | ignored _ _ _ ih => exact ih

end TlsClient.SessionP
