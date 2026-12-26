import Tls.Spec.Stream12

/-!
# What a connected TLS 1.2 client has checked (RFC 5246 sections 7.3, 7.4 and 8.1, RFC 8422, RFC 7627)

RFC 5246 section 7.3: the server proves its identity for the ECDHE suites with its Certificate
(section 7.4.2) and the signature of its ServerKeyExchange (RFC 8422 section 5.4) under that
certificate's key, over "ClientHello.random + ServerHello.random + ServerKeyExchange.params". The
premaster secret is the ECDH agreement with the server's signed point (RFC 8422 section 5.10), the
master secret is RFC 7627 section 4's extended one over the session hash, and the server's
Finished (section 7.4.9) is the PRF of that master secret over every handshake message through the
client's Finished. `Authentic12` is that chain of facts for a connected client; `Checked12` is what
each state of `clientStep12` has checked so far.
-/

namespace Tls.Spec.Tls12

variable {K : Type}

/-- The server's ServerHello `sh`, Certificate `cert` with the chain `chain`, and ServerKeyExchange
`ske` are in the transcript `t` in section 7.3's order after the client's ClientHello; the chain
authenticates to a key that signed the randoms and the server's ECDH parameters
(`checkServerKeyExchange`), and `pub` and `pre` are the client's public value and the premaster
secret of the agreement with the server's point under the client's key for that group. -/
def KeyExchanged (cfg : Config12 K) (acc : Accepted) (pub pre t : ByteArray) : Prop :=
  ∃ (sh cert ske mid rest : ByteArray) (chain : List ByteArray) (g : NamedGroup)
    (point : ByteArray) (key : ClientKey),
    onServerHello cfg.offer sh = .ok acc ∧ onCertificate12 cert = .ok chain ∧
    checkServerKeyExchange cfg.auth cfg.groups cfg.schemes acc.cipherSuite chain cfg.clientRandom
      acc.serverRandom ske = .ok (g, point) ∧
    agree12 g key point = .ok (pub, pre) ∧
    t = cfg.clientHello ++ sh ++ cert ++ mid ++ ske ++ rest

/-- The client's flight `f` is the one section 7.3 has it send on the ServerHelloDone `done` after
the transcript `t0`, whose key exchange `KeyExchanged` checked; `t` is the transcript through its
Finished. -/
def FlightChecked (cfg : Config12 K) (acc : Accepted) (f : Flight) (t : ByteArray) : Prop :=
  ∃ (pub pre t0 done : ByteArray) (requested : Bool), KeyExchanged cfg acc pub pre t0 ∧
    onServerHelloDone done = .ok () ∧ f = flightAfter cfg acc requested pub pre t0 done ∧
    t = t0 ++ done ++ f.beforeCcs ++ f.finished

/-- The handshake that led to the connected client `acc`, `f`: its flight is `FlightChecked`'s
after a ServerKeyExchange that the server's certified key signed, and the server's Finished `fin`
verified under the flight's master secret over every message through the client's Finished
(section 7.4.9). -/
def Authentic12 (cfg : Config12 K) (acc : Accepted) (f : Flight) : Prop :=
  ∃ t fin, FlightChecked cfg acc f t ∧ onServerFinished (suiteHash acc.cipherSuite) f.master t fin =
    .ok ()

/-- What each state of `clientStep12` has checked so far. -/
def Checked12 (cfg : Config12 K) : Session12 → Prop
  | .waitServerHello => True
  | .waitCertificate acc t => ∃ sh, onServerHello cfg.offer sh = .ok acc ∧ t = cfg.clientHello ++ sh
  | .waitKeyExchange acc chain _ t => ∃ sh cert mid, onServerHello cfg.offer sh = .ok acc ∧
      onCertificate12 cert = .ok chain ∧ t = cfg.clientHello ++ sh ++ cert ++ mid
  | .waitDoneOrRequest acc pub pre t | .waitDone acc pub pre t => KeyExchanged cfg acc pub pre t
  | .waitChangeCipherSpec acc f t | .waitFinished acc f t => FlightChecked cfg acc f t
  | .connected acc f => Authentic12 cfg acc f

end Tls.Spec.Tls12
