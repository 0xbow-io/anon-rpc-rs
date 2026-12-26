import TlsClient.Proofs.LinkPublic

/-!
# `LinkClient::new`

The link client keeps the server's name, queues the link ClientHello's record, and waits for the
server with `ClientInv` before any octet.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- The configuration that `LinkClient::new` keeps: the link client's suites and groups, the one
X25519 share, no application protocols, and the caller's verifier and time. -/
def linkConfigOf (config : link.LinkConfig V) : client.Config V :=
  { cipher_suites := Array.to_slice link.CONFIG_SUITES, groups := Array.to_slice link.CONFIG_GROUPS,
    key_shares := Array.to_slice link.CONFIG_SHARES,
    alpn := Array.to_slice (Std.Array.empty (Slice Std.U8)),
    verifier := config.verifier, time := config.time }

/-- The environment of a link client for `server_name`. -/
abbrev linkEnvOf (p : P) (config : link.LinkConfig V) (server_name : Slice Std.U8) :
    handshake.Env P V :=
  linkEnv p (linkConfigOf config) server_name

/-- The first flight and the state that waits for the server: the 1.3 view `hV` and the link
hello `hD` of the ClientHello in `out`. -/
def LinkBegun (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (auth : Tls.Spec.Authentication Pk) (rel : x509_verify.signature.PublicKey → Pk → Prop)
    (x : link.LinkClient P V H K E D) : Prop :=
  ∃ hV hD cfg12 h, x.link = .Hello h ∧
    Tls.Spec.encodeClientHello hD.hello = .ok (bs h.first.val) ∧
    bs h.out.val = Tls.Spec.encodeRecord 22 0x0301 (bs h.first.val) ∧
    Cfg12At auth x.config.alpn h cfg12 ∧
    ClientInv pinst vinst Abs cfg cfg12 auth rel hV hD x [] ByteArray.empty

theorem env_ok (p : P) (config : link.LinkConfig V) (server_name : Slice Std.U8)
    (hn1 : 1 ≤ server_name.val.length) (hn : server_name.val.length ≤ 253) :
    EnvOk (linkEnvOf p config server_name) := by
  refine ⟨fun n h => ?_, by simp [linkEnvOf, linkEnv, linkConfigOf, Std.Array.empty],
    fun s hs => by simp [linkEnvOf, linkEnv, linkConfigOf, Std.Array.empty] at hs⟩
  simp only [linkEnvOf, linkEnv, client.ServerName.Dns.injEq] at h
  subst h
  omega

/-- `LinkClient::new`: the link client, which keeps the name and has queued the link ClientHello,
or an error of the configuration or of the provider. -/
theorem link_new_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hguard : VersionsP.DitReturns) (p : P) (config : link.LinkConfig V) (server_name : Slice Std.U8)
    (law : EnvOk (linkEnvOf p config server_name) →
      Laws pinst.providerProviderInst vinst Abs (linkEnvOf p config server_name) cfg)
    (law12 : ∀ o f, Laws12 pinst vinst (linkEnvOf p config server_name) Abs
      (cfg12Of auth (linkConfigOf config).alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds) :
    link.LinkClient.new pinst vinst p config server_name ⦃ r => match r with
      | .Ok x => x.provider = p ∧ x.config = linkConfigOf config ∧
          x.name.val.take x.name_len.val = server_name.val ∧ LinkBegun pinst vinst Abs cfg auth rel x
      | .Err e => LocalErr e ⦄ := by
  have hconf : LocalErr .Config := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨g, hg⟩ := hguard
  unfold link.LinkClient.new
  rw [hg, bind_ok, is_empty_ok]
  simp only [bind_ok]
  split_ifs with hemp hbig
  · simp only [WP.spec_ok]; exact hconf
  · simp only [WP.spec_ok]; exact hconf
  have hn1 : 1 ≤ server_name.val.length := by
    have : server_name.val ≠ [] := fun h => hemp (by simp [h])
    exact List.length_pos_iff.mpr this
  have hn : server_name.val.length ≤ 253 := by
    have : ¬ (Slice.len server_name).val > cache.MAX_NAME_LEN.val := fun h => hbig h
    simp [Slice.len_val, cache.MAX_NAME_LEN] at this
    simpa [Slice.length] using this
  step with Array.to_slice_mut_spec as ⟨s, back, hs', hback⟩
  step with PrfP.copy_prefix_spec _ s server_name as ⟨k, s1, hk, hs1⟩
  step with link_start_spec glaw hdit server_name hn1 hn as ⟨r, hr⟩
  cases r with
  | Err e => question; exact hr
  | Ok h =>
  question
  simp only [lift, bind_ok, WP.spec_ok]
  obtain ⟨hV, hD, hst⟩ := hr
  have hsl : s.val.length = 253 := by rw [hs', Array.repeat_val, List.length_replicate]; rfl
  have hkv : k.val = server_name.val.length := by
    rw [hk]; simp only [Slice.length, hsl]; omega
  have hname : (back s1).val.take (Slice.len server_name).val = server_name.val := by
    rw [hback, Array.from_slice_val _ _ (by rw [hs1, hkv]; simp [hsl]; omega), hs1, hkv,
      Slice.len_val]
    simp [Slice.length]
  obtain ⟨o0, hn0, -⟩ := ChecksP.ok_of_spec (offer_new_groups h.random
    (Array.to_slice link.hello.SUITES_12) (Array.to_slice link.hello.GROUPS) .Link
    (by simp [Slice.length, link.hello.SUITES_12]) (by simp [Slice.length, link.hello.GROUPS]))
  have henv := env_ok p config server_name hn1 hn
  refine ⟨by first | trivial | rfl, by first | trivial | rfl, hname, hV, hD, cfg12Of auth (linkConfigOf config).alpn
    { o0 with server_name := true, status_request := true } h.first.val, h, rfl,
    hst.core.sent.1, hst.out, ⟨o0, hn0, rfl⟩, hst.core.sim, ?_, server_name, hname.symm, law henv,
    law12 _ _, law12, hst.core, ⟨ByteArray.empty, by rw [ByteArray.empty_append]; exact hst.out⟩,
    ⟨o0, hn0, rfl⟩, ?_, rfl, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · simp [Slice.len_val, Slice.length]; omega
  · rw [hst.inbox]; rfl
  · rw [hst.inbox]; exact undecided_empty cfg hV
  · rw [hst.inbox]; exact undecided_empty cfg hD

end TlsClient.LinkP
