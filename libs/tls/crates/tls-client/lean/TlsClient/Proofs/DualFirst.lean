import TlsClient.Proofs.DualDraw
import TlsClient.Proofs.Inbox
import TlsClient.Proofs.Retry
import TlsClient.Proofs.Driver12

/-!
# The dual client's first flight

`versions::dual::start` draws the shares, writes the dual ClientHello in one record, and builds the
TLS 1.2 offer. `Started` is what it leaves: the TLS 1.3 view of the hello (`hV`, the hello
`State::start` would build, but with the dual ClientHello as its first message), the hello the
specification's dual client sends (`hD`), and the parts the decision needs.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP

variable {P V H K E D : Type}

theorem offer_new_groups (cr : Array Std.U8 32#usize) (suites groups : Slice Std.U16)
    (schemes : tls12.handshake.Schemes) (hs : suites.length ≤ 6) (hg : groups.length ≤ 3) :
    tls12.handshake.Offer12.new cr suites groups schemes ⦃ o =>
      o.n_groups.val = groups.length ∧ o.schemes = schemes ⦄ := by
  unfold tls12.handshake.Offer12.new
  have h6 : tls12.handshake.MAX_SUITES_12.val = 6 := by
    unfold tls12.handshake.MAX_SUITES_12; simp [tls12.CipherSuite12.ALL, Array.to_slice]
  have h3 : tls12.handshake.MAX_GROUPS_12.val = 3 := by
    unfold tls12.handshake.MAX_GROUPS_12; simp
  step
  step
  step with Array.to_slice_mut_spec as ⟨s, back, hs', hback⟩
  step with PrfP.copy_prefix_spec _ s suites as ⟨k, s1, hk, hs1⟩
  step with Array.to_slice_mut_spec as ⟨s2, back2, hs2, hback2⟩
  step with PrfP.copy_prefix_spec _ s2 groups as ⟨k2, s3, hk2, hs3⟩
  simp [Slice.length]

/-- The TLS 1.2 configuration the dual client's first flight fixes. -/
def cfg12Of {Pk : Type} (auth : Tls.Spec.Authentication Pk) (alpn : Slice (Slice Std.U8))
    (o : tls12.handshake.Offer12) (first : List Std.U8) : Tls.Spec.Tls12.Config12 Pk :=
  { offer := Offer12P.specOffer o alpn, clientHello := bs first,
    clientRandom := bs o.client_random.val, groups := Ske12P.groupsOf o, schemes := Ske12P.schemesOf o.schemes,
    auth }

/-- Section 4.1.2's dual ClientHello for this configuration, offer, key shares, cookie and TLS 1.2
suites: `builtHello` with the TLS 1.2 suites, the signaling suite, TLS 1.2 and the two TLS 1.2
extensions added. -/
def dualBuilt (env : handshake.Env P V) (offer : handshake.OfferData)
    (shares : List Tls.Spec.KeyShareEntry) (cookie : Option ByteArray) (s12 : List Nat) :
    Tls.Spec.ClientHello :=
  { random := bs offer.random.val
    legacySessionId := bs offer.session_id.val
    cipherSuites := (offer.suites.val.take offer.n_suites.val).map (·.val) ++ s12 ++ [0x00ff]
    legacyCompressionMethods := Tls.Spec.u8 0
    extensions :=
      (match dnsOf env.server with
        | none => []
        | some s => [.serverNameList [⟨0, bs s.val⟩]]) ++
      [.supportedVersionsClient [0x0304, 0x0303],
        .supportedGroups ((offer.groups.val.take offer.n_groups.val).map (·.val)),
        .keyShareClient shares,
        .signatureAlgorithms (verify.OFFERED_SCHEMES.val.map (·.val))] ++
      (if env.config.alpn.val = [] then [] else [.alpn (env.config.alpn.val.map fun s => bs s.val)]) ++
      [.opaque 11 (bs [1#u8, 0#u8]), .opaque 23 ByteArray.empty] ++
      (match cookie with
        | none => []
        | some c => [.cookie c]) }

theorem dual_built {env : handshake.Env P V} {o : handshake.OfferData}
    {ks : Slice messages.KeyShareEntry} {cookie : Option (Slice Std.U8)}
    {f : messages.ClientHelloFields} (hf : FieldsOf env o ks cookie f) (s12 : Slice Std.U16) :
    dualHelloOf f s12 =
      dualBuilt env o (ks.val.map shareOf) (cookie.map fun c => bs c.val) (s12.val.map (·.val)) := by
  unfold dualHelloOf dualExtensionsOf dualBuilt
  rw [hf.random, hf.sid, hf.suites, hf.server, hf.groups, hf.shares, hf.schemes, hf.alpn, hf.cookie]
  cases cookie <;> simp <;> cases dnsOf env.server <;> rfl

/-- What the dual client's hello holds apart from its output and inbox: the TLS 1.3 view `hV`,
which the TLS 1.3 code checks the server's messages against, and the hello `hD` it sent. -/
structure HelloCore (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (hl : versions.dual.Hello P H K E D) (hV hD : Tls.Spec.Hello) : Prop where
  rep : HelloRepG true inst Abs env ⟨.First hl.first none, hl.drawn.shares, hl.drawn.offer⟩ hV
  view : hV = { hD with hello := hV.hello }
  sim : HelloSim hV hD
  sent : Tls.Spec.encodeClientHello hD.hello = .ok (bs hl.first.val) ∧
    hD.messages = [bs hl.first.val] ∧ hD.retry = none ∧ hD.cookieAt = none
  short : hl.first.val.length ≤ 2 ^ 14
  drawn : ∃ pu pubs, DrawnOk hl.drawn pu ∧ PubsAt pu pubs ∧
    pubs.length = hl.drawn.offer.n_shares.val ∧ (∀ p ∈ pubs, 1 ≤ p.size) ∧
    hV.hello = builtHello env hl.drawn.offer (entriesOf hl.drawn.offer pubs) none ∧
    hD.hello = dualBuilt env hl.drawn.offer (entriesOf hl.drawn.offer pubs) none
      (Hello12P.suitesOf hl.offer_12)
  suites : hV.hello.cipherSuites = env.config.cipher_suites.val.map fun x => (SuiteP.specSuite x).code
  groups : (Tls.Spec.Offer.ofClientHello hV.hello).supportedGroups =
    env.config.groups.val.map fun x => (AgreeP.specGroup x).code
  some : hV.keys ≠ []
  once : (hV.keys.map (·.1)).Nodup
  order : (hV.keys.map (·.1)).Sublist (env.config.groups.val.map AgreeP.specGroup)
  offer12 : Offer12P.Offer12Ok hl.offer_12 ∧ hl.offer_12.n_groups.val ≤ 3 ∧
    hl.offer_12.schemes = .Offered ∧ hl.offer_12.client_random = hl.drawn.offer.random ∧
    hl.offer_12.server_name = (dnsOf env.server).isSome

/-- The dual client's first flight: `HelloCore`, the ClientHello in one record, and an empty
inbox. -/
structure Started (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (hl : versions.dual.Hello P H K E D) (hV hD : Tls.Spec.Hello) : Prop where
  core : HelloCore inst Abs env hl hV hD
  out : bs hl.out.val = Tls.Spec.encodeRecord 22 0x0301 (bs hl.first.val)
  inbox : hl.inbox.rx.val = [] ∧ hl.inbox = ⟨alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8,
    0#usize, 0#usize⟩

/-- `versions::dual::start`: the first flight, or an error of the configuration or the provider. -/
theorem start_spec {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} (henv : EnvOk env) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (law : GenLaw inst env.p) (hdit : Ccs12P.DitHolds) (cached : Option group.NamedGroup) :
    versions.dual.start inst vinst env cached ⦃ r => match r with
      | .Ok hl => ∃ hV hD, Started inst Abs env hl hV hD
      | .Err e => LocalErr e ⦄ := by
  have hconf : LocalErr .Config := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  unfold versions.dual.start
  rw [show ecc_field.dit.dit_state.holds = ok true from hdit]
  simp only [bind_ok, massert, ↓reduceIte]
  apply WP.spec_bind (Offer12P.suites_12_spec env.config.cipher_suites)
  rintro ⟨su, ns⟩ ⟨hns, hsc⟩
  apply WP.spec_bind (groups_12_spec env.config.groups)
  rintro ⟨gr, ng⟩ hng
  simp only at hns hsc hng
  simp only [uncurry_apply_pair]
  split_ifs with h0 h1
  · simp only [WP.spec_ok]; exact hconf
  · simp only [WP.spec_ok]; exact hconf
  simp only [lift, bind_ok]
  step with PrfP.get_range_to_spec (Array.to_slice su) ns (by simp [Slice.length]; omega)
    as ⟨o, t, hot, ht1, ht2⟩
  subst hot
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  step with draw_spec (vinst := vinst) law cached as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact hr
  | Ok d =>
  obtain ⟨pu, keys, pubs, hd⟩ := hr
  simp only [MessageP.branch_ok, bind_ok]
  apply WP.spec_bind (entries_d_spec inst d hd.drawn)
  rintro ⟨es, n⟩ ⟨hn, hes⟩
  dsimp only at hn hes
  obtain ⟨out, nn, hp, hcf, hgr⟩ := hd.offer
  have hob := hcf.bounds
  have hes3 : es.val.length = 3 := by simp
  try simp only [uncurry_apply_pair]
  try simp only [lift, bind_ok]
  step with PrfP.get_range_to_spec (Array.to_slice es) n (by
      simp [Slice.length]; rw [hn]; exact hob.shares)
    as ⟨o1, ks, hok, hks1, hks2⟩
  subst hok
  simp only [bind_ok]
  simp only [Array.val_to_slice] at hks1
  let k : Nat → messages.KeyShareEntry := fun i =>
    es.val[i % 3]'(by rw [hes3]; exact Nat.mod_lt _ (by decide))
  have hesk : es.val = [k 0, k 1, k 2] := by
    apply List.ext_getElem (by simp [hes3])
    intro i h1 h2
    have : i < 3 := by simpa [hes3] using h1
    interval_cases i <;> rfl
  have hk : ∀ i, i < 3 → (k i).group = d.offer.share_groups.val[i]! ∧
      (k i).key_exchange.val = (pu.bytes.val[i]!).val.take (pu.lens.val[i]!).val := by
    intro i hi
    have e := hes i (by rw [hes3]; exact hi)
    simp only [k, Nat.mod_eq_of_lt hi]
    exact ⟨e.1, e.2⟩
  obtain ⟨E1, E2⟩ := entries_eq hd.pubsAt hd.count hk
  rw [← hesk] at E1 E2
  have hks_eq : ks.val.map shareOf = entriesOf d.offer pubs := by rw [hks1, hn]; exact E1
  have hks_pub : ks.val.map (fun k => bs k.key_exchange.val) = pubs := by rw [hks1, hn]; exact E2
  have hne : ∀ p ∈ pubs, 1 ≤ p.size := by
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    exact (List.forall₂_iff_get.mp hd.pubOf).2 i (by rw [hd.pubOf.length_eq]; exact hi) hi |>.2
  have hle : ∀ p ∈ pubs, p.size ≤ 1665 := by
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    obtain ⟨h1, h2⟩ := hd.pubsAt.2.2 i hi
    rw [h2, bs_size, List.length_take]
    omega
  have hks : ∀ kk ∈ ks.val, 1 ≤ kk.key_exchange.val.length ∧ kk.key_exchange.val.length ≤ 1665 := by
    intro kk hkk
    have hm : bs kk.key_exchange.val ∈ pubs := by
      rw [← hks_pub]; exact List.mem_map.mpr ⟨kk, hkk, rfl⟩
    have a := hne _ hm
    have b := hle _ hm
    rw [bs_size] at a b
    exact ⟨a, b⟩
  have hk3 : ks.val.length ≤ 3 := by rw [hks1, List.length_take, hes3]; omega
  have hkg : (ks.val.map shareOf).map (·.group) =
      (d.offer.share_groups.val.take d.offer.n_shares.val).map (·.val) := by
    rw [hks_eq]; exact entries_groups hd.count hob.shares
  apply WP.spec_bind (dual_enc_spec inst henv d.offer hob ks hks hk3 hkg t (by omega) none
    (by simp))
  rintro ⟨r1, next⟩ hx
  simp only [uncurry_apply_pair]
  unfold DualEnc at hx
  cases r1 with
  | Err e =>
    simp only at hx
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    rw [hx.1]; exact hconf
  | Ok ch =>
  obtain ⟨f, hf, henc, ⟨ext, nx, hnext⟩, hoffs⟩ := hx
  simp only [MessageP.branch_ok, bind_ok]
  have hcap0 : (alloc.vec.Vec.new Std.U8).val.length + 5 + 2 ^ 14 ≤ Usize.max := by
    simp; scalar_tac
  apply WP.spec_bind (push_hs_spec (alloc.vec.Vec.new Std.U8) 769#u16 (alloc.vec.Vec.deref ch) hcap0)
  rintro ⟨r2, ob⟩ hpush
  simp only [uncurry_apply_pair]
  have hd' : (alloc.vec.Vec.deref ch).val = ch.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  cases r2 with
  | Err e =>
    obtain ⟨he, -⟩ := hpush
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    rw [he]; exact hconf
  | Ok u =>
  obtain ⟨h14, hob2⟩ := hpush
  rw [hd'] at h14 hob2
  simp only [MessageP.branch_ok, bind_ok]
  step with PrfP.get_range_to_spec (Array.to_slice gr) ng (by simp [Slice.length]; omega)
    as ⟨o2, g1, ho2, hg1, hg2⟩
  subst ho2
  simp only [bind_ok]
  obtain ⟨o12, e12, ho12⟩ := ChecksP.ok_of_spec
    (Offer12P.offer_new_spec next.random t g1 .Offered (by omega) (by omega))
  obtain ⟨o12', e12', ho12'⟩ := ChecksP.ok_of_spec
    (offer_new_groups next.random t g1 .Offered (by omega) (by omega))
  rw [e12] at e12'
  simp only [ok.injEq] at e12'
  subst e12'
  rw [e12]
  have hdns : client.ServerName.dns env.server = ok (dnsOf env.server) := by
    unfold client.ServerName.dns dnsOf; cases env.server <;> rfl
  simp only [bind_ok, hdns, inbox.Inbox.new, WP.spec_ok]
  dsimp only at hoffs hob2 hnext
  simp only [Array.val_to_slice] at ht1
  have hhb : helloOf f = builtHello env d.offer (entriesOf d.offer pubs) none := by
    rw [hello_built hf, hks_eq]; rfl
  have hs12 : ∀ x ∈ t.val, x.val ∈ Hello12P.codes12 := by
    intro x hx
    apply hsc
    rw [← ht1]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hkeys : keys ≠ [] := by
    intro h
    have h1 := congrArg List.length hgr
    have h2 := hp.one
    rw [h] at h1
    simp only [List.map_nil, List.length_nil, List.length_map, List.length_take] at h1
    have : out.val.length = 3 := by simp
    omega
  refine ⟨Tls.Spec.Hello.mk (builtHello env d.offer (entriesOf d.offer pubs) none)
      [bs ch.val] keys none none,
    Tls.Spec.Hello.mk (dualHelloOf f t) [bs ch.val] keys none none,
    ⟨⟨?_, ?_, ?_, ?_, h14, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · refine ⟨?_, ?_, hd.shares, ⟨rfl, by rw [hd'], encoded_short henc⟩, ?_⟩
    · rw [hnext]; exact ⟨hob.suites, hob.groups, hob.shares⟩
    · have := hoffs
      rw [hhb] at this
      exact this
    · intro c a h
      cases h
      exact Or.inl rfl
  · rfl
  · refine ⟨rfl, rfl, rfl, ?_⟩
    rw [← hhb]
    exact offer_sim f t hs12
  · exact ⟨henc, rfl, rfl, rfl⟩
  · refine ⟨pu, pubs, ⟨hd.drawn.lens, hd.drawn.joined, hd.drawn.same⟩, hd.pubsAt, ?_, hne, ?_, ?_⟩
    · rw [hnext]; exact hd.count
    · rw [hnext]; rfl
    · rw [dual_built hf, hks_eq, hnext]
      simp only [Option.map_none]
      unfold Hello12P.suitesOf
      rw [ho12.2.1]
      rfl
  · exact hcf.suites
  · rw [built_offer]; exact hcf.groups
  · exact hkeys
  · rw [hgr]
    exact List.Nodup.map (fun _ _ h => specGroup_inj h) (hp.order.nodup hd.config.distinct)
  · rw [hgr]; exact hp.order.map _
  · refine ⟨⟨?_, ?_⟩, ?_, ho12'.2, ?_, rfl⟩
    · show o12.n_suites.val ≤ 6
      rw [ho12.1]; omega
    · intro c hc
      unfold Hello12P.suitesOf at hc
      simp only at hc
      rw [ho12.2.1] at hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact hs12 x hx
    · show o12.n_groups.val ≤ 3
      rw [ho12'.1]; omega
    · show o12.client_random = next.random
      rw [ho12.2.2.2.2]
  · rw [hob2]
    simp
  · exact ⟨rfl, rfl⟩

end TlsClient.DualP
