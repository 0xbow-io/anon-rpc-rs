import TlsClient.Proofs.Io
import Tls.Spec.Connection
import TlsClient.Proofs.Checks

/-!
# The client's own refusals of a message

The refusals that RFC 8446 doesn't have, each with its condition: a bound of the client's on what
a message carries, a call of the provider's that returned `Err`, and an output buffer with no room
for the answer to a message.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.SessionP

open TlsClient.ChecksP TlsClient.MessageP

variable {P V H K E D : Type}

/-- A spec of a call that returns gives the call's value as well. -/
theorem self_spec {α : Type} {m : Result α} {Q : α → Prop} (h : m ⦃ Q ⦄) :
    m ⦃ x => Q x ∧ m = ok x ⦄ := by
  obtain ⟨a, rfl, ha⟩ := ok_of_spec h
  rw [WP.spec_ok]; exact ⟨ha, rfl⟩

/-- A call of the provider `p` returned `Err`: `record_key`, a key share's generation, the random
octets, or a record key's `seal`. A provider whose calls never return `Err` never gives `Provider`. -/
def ProviderFails (inst : provider.Provider P H K E D) (p : P) : Prop :=
  (∃ a key e, inst.record_key p a key = ok (.Err e)) ∨
  (∃ g out e out', inst.ecdh_generate p g out = ok (.Err e, out')) ∨
  (∃ m out e out', inst.kem_generate p m out = ok (.Err e, out')) ∨
  (∃ out e out', inst.fill_random p out = ok (.Err e, out')) ∨
  (∃ k n aad buf tag e x, inst.RecordKeyInst.«seal» k n aad buf tag = ok (.Err e, x))

/-- A message beyond the client's bounds on what it holds: more than 32 extensions in a
ServerHello, EncryptedExtensions or CertificateRequest (`TooMany`), or a Certificate whose
entries are more than 17 or have one of more than 32 extensions (`BeyondChain`). Each holds of
the message the specification decodes, if it decodes one. -/
def Beyond (e : error.Error) (msg : ByteArray) : Prop :=
  (TooMany e ∧ msg[0]!.toNat = 2 ∧ ∀ b, Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody msg =
      .ok b → 32 < b.extensions.length) ∨
  (TooMany e ∧ msg[0]!.toNat = 8 ∧ ∀ vs, Tls.Spec.decodeMessage 8
      Tls.Spec.decodeEncryptedExtensionsBody msg = .ok vs → 32 < vs.length) ∨
  (TooMany e ∧ msg[0]!.toNat = 13 ∧ ∀ b, Tls.Spec.decodeMessage 13
      Tls.Spec.decodeCertificateRequestBody msg = .ok b → 32 < b.extensions.length) ∨
  (ChainBound e ∧ msg[0]!.toNat = 11 ∧ ∀ b, Tls.Spec.decodeMessage 11 Tls.Spec.decodeCertificateBody msg =
      .ok b → BeyondChain e b.entries)

/-- Each record that the client queues in answer to `msg` from `s` is at most `n` octets: its
ChangeCipherSpec (6), empty Certificate (30) and Finished (74) after the server's Finished, its
KeyUpdate (27) after one that asks for it, its ChangeCipherSpec and second ClientHello after a
HelloRetryRequest. -/
inductive Answers : Tls.Spec.Session → ByteArray → Nat → Prop where
  | finished {s : Tls.Spec.Session} {msg : ByteArray} (hs : ∃ n, s = .waitFinished n)
      (ht : msg[0]!.toNat = 20) : Answers s msg 74
  | keyUpdate {s : Tls.Spec.Session} {msg : ByteArray} (hs : ∃ e, s = .connected e)
      (ht : msg[0]!.toNat = 24) : Answers s msg 27
  | retry {s : Tls.Spec.Session} {msg : ByteArray} (hs : ∃ h, s = .waitSh h)
      (hh : Tls.Spec.isHelloRetryRequest msg = true) : Answers s msg (2 ^ 14 + 5)

/-- The client's own refusals of a ServerHello: a bound of its own (`Beyond`), or a call of the
provider `p`'s that returned `Err` as the client derived its keys. -/
def KeyWhy (inst : provider.Provider P H K E D) (p : P) (msg : ByteArray) (e : error.Error) : Prop :=
  Beyond e msg ∨ (e = .Provider ∧ ProviderFails inst p)

/-- The client's authenticator returned `e` on a chain, for the client's configuration. -/
def AuthFails (vinst : verify.Authenticator V P H K E D) (env : handshake.Env P V)
    (e : error.Error) : Prop :=
  ∃ c, vinst.authenticate env.config.verifier env.p c env.server env.config.time = ok (.Err e)

/-- The client's own refusals of a handshake message that its handlers find: a bound of its own
(`Beyond`), or an error of its own that its authenticator returned. -/
def HsWhy (vinst : verify.Authenticator V P H K E D) (env : handshake.Env P V) (msg : ByteArray)
    (e : error.Error) : Prop :=
  Beyond e msg ∨ (AuthFails vinst env e ∧ LocalErr e)

/-- Why the client refuses the message `msg` from `s` on its own, `w` octets being in its output
buffer: what its handlers find (`HsWhy`), a call of the provider's that returned `Err`, or no room
for the answer. -/
inductive MsgWhy (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (env : handshake.Env P V) (w : Nat) (s : Tls.Spec.Session)
    (msg : ByteArray) : error.Error → Prop where
  | hs {e : error.Error} (h : HsWhy vinst env msg e) : MsgWhy inst vinst env w s msg e
  | provider (hp : ProviderFails inst env.p) : MsgWhy inst vinst env w s msg .Provider
  | full {n : Nat} (hn : outCap < w + n) (ha : Answers s msg n) :
      MsgWhy inst vinst env w s msg .BufferFull
  /-- The specification's protection of a record of the answer, under the client's keys of `s`,
  fails. -/
  | unsealed {suite : Tls.Spec.CipherSuite} {secret : ByteArray} {k : Tls.Spec.TrafficKeys}
      {seq : Nat} {t : Tls.Spec.ContentType} {c : ByteArray}
      (hs : s.clientSecret = some (suite, secret)) (hk : Tls.Spec.trafficKeys suite secret = some k)
      (hseq : seq ≤ Tls.Spec.maxSequenceNumber) (hc : c.size ≤ 2 ^ 14)
      (hn : Tls.Spec.protectRecord suite k.key k.iv seq t c 0 = none) :
      MsgWhy inst vinst env w s msg .Provider
  /-- A HelloRetryRequest to which the specification can't encode the second ClientHello either,
  for the private key that the client drew. -/
  | unencodable {h : Tls.Spec.Hello} (hs : s = .waitSh h)
      (hr : ∃ fresh a, ((Tls.Spec.decoded (Tls.Spec.decodeMessage 2 Tls.Spec.decodeServerHelloBody
        msg)).bind fun b => Tls.Spec.onHelloRetryRequest fresh h msg b) = .error a) :
      MsgWhy inst vinst env w s msg .Config

theorem whole_run {α : Type} {t : Nat} {d : Tls.Spec.Decoder α} {msg s : Slice Std.U8}
    (hw : Whole msg.val) (ht : (bs msg.val)[0]!.toNat = t) (hs : s.val = msg.val.drop 4) {b : α}
    (hb : Tls.Spec.decodeMessage t d (bs msg.val) = .ok b) :
    Tls.Spec.Decoder.run d (bs s.val) = .ok b := by
  rw [hs, ← decode_whole t d msg.val hw ht]; exact hb

variable {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {env : handshake.Env P V}

theorem MsgWhy.mono {w w' : Nat} {s : Tls.Spec.Session} {msg : ByteArray} {e : error.Error}
    (h : MsgWhy inst vinst env w s msg e) (hw : w ≤ w') : MsgWhy inst vinst env w' s msg e := by
  cases h with
  | hs h => exact .hs h
  | provider hp => exact .provider hp
  | full hn ha => exact .full (by omega) ha
  | unsealed hs hk hseq hc hn => exact .unsealed hs hk hseq hc hn
  | unencodable hs hr => exact .unencodable hs hr

theorem KeyWhy.msg {w : Nat} {s : Tls.Spec.Session} {msg : ByteArray} {e : error.Error}
    (h : KeyWhy inst env.p msg e) : MsgWhy inst vinst env w s msg e := by
  rcases h with h | ⟨rfl, h⟩
  · exact .hs (Or.inl h)
  · exact .provider h

theorem Beyond.local {e : error.Error} {msg : ByteArray} (h : Beyond e msg) : LocalErr e := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inl h)
  · exact Or.inl h

theorem MsgWhy.local {w : Nat} {s : Tls.Spec.Session} {msg : ByteArray} {e : error.Error}
    (h : MsgWhy inst vinst env w s msg e) : LocalErr e := by
  cases h with
  | hs h => rcases h with h | h; exact h.local; exact h.2
  | provider => exact Or.inr (Or.inl rfl)
  | full => exact Or.inr (Or.inr (Or.inl rfl))
  | unsealed => exact Or.inr (Or.inl rfl)
  | unencodable => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

end TlsClient.SessionP
