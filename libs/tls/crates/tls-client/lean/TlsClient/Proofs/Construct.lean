import TlsClient.Proofs.HelloSize

/-!
# The construction's errors

`Client::with_tls12` and `Client::new` fail before they read an octet only with `Config` or
`Provider` (`CErr`, `CErr13`). Each comes with its condition: `Provider` only after the provider
returned an error (`ProviderFails`); `Config` only for one of `ConfigWhy`'s reasons, each a
condition on the caller's configuration or server name. Every ClientHello drawn from a checked
configuration encodes in one record (`drawn12_fits`, `drawn13_fits`), so neither its encoding nor
the output's room refuses it. `with_tls12_ok` and `new_ok` are the converse: a configuration that
meets none of the conditions, with a provider that does not fail, gives a client.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP
open TlsClient.InboxP TlsClient.ChecksP TlsClient.CodecP TlsClient.SuiteP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- A ClientHello of both versions that `versions::dual::start` can draw from `env`: the configured
suites and groups, the server's name and ALPN list (`FieldsOf`, `Configured`), TLS 1.2 suites `t`,
and at most three key shares of 1 to 1665 octets for the offer's share groups, under any random
and session id. -/
def Drawn12 (env : handshake.Env P V) (m : Tls.Spec.ClientHello) : Prop :=
  ∃ sg o ks t f, Configured env.config sg o ∧ FieldsOf env o ks none f ∧
    (∀ k ∈ ks.val, 1 ≤ k.key_exchange.val.length ∧ k.key_exchange.val.length ≤ 1665) ∧
    ks.val.length ≤ 3 ∧
    (ks.val.map shareOf).map (·.group) = (o.share_groups.val.take o.n_shares.val).map (·.val) ∧
    t.length ≤ 6 ∧ (∀ x ∈ t.val, x.val ∈ Hello12P.codes12) ∧ m = dualHelloOf f t

/-- A TLS 1.3 ClientHello that `State::start` can draw from `env`: the configured offer
(`Configured`) with one public value of 1 to 1665 octets for each share group, under any random and
session id. -/
def Drawn13 (env : handshake.Env P V) (m : Tls.Spec.ClientHello) : Prop :=
  ∃ sg o pubs, Configured env.config sg o ∧ pubs.length = o.n_shares.val ∧
    (∀ q ∈ pubs, 1 ≤ q.size ∧ q.size ≤ 1665) ∧ m = builtHello env o (entriesOf o pubs) none

/-- Why `Client::with_tls12` refuses its configuration. A configuration with no suite is `offer`'s:
every TLS 1.3 suite's AEAD has a TLS 1.2 suite (`suites_12_pos`). -/
inductive ConfigWhy (env : handshake.Env P V) : Prop where
  /-- An ALPN list that RFC 7301 section 3.1 does not allow, or of more than 8 names. -/
  | alpn : ¬ AlpnOk env.config.alpn → ConfigWhy env
  /-- An empty or overlong DNS name, or an address of neither 4 nor 16 octets. -/
  | server : ¬ NameOk env.server → ConfigWhy env
  /-- Suites, groups or key shares that `offer_is_valid` refuses (RFC 8446 section 4.2.8). -/
  | offer : ¬ OfferValid env.config → ConfigWhy env
  /-- No group for TLS 1.2's ECDHE (RFC 8422 section 5.1.1). -/
  | noEcdhe : (∀ g ∈ env.config.groups.val, ¬ Ecdhe g) → ConfigWhy env

/-- Why `Client::new` refuses its configuration. -/
inductive ConfigWhy13 (env : handshake.Env P V) : Prop where
  /-- An ALPN list that RFC 7301 section 3.1 does not allow, or of more than 8 names. -/
  | alpn : ¬ AlpnOk env.config.alpn → ConfigWhy13 env
  /-- An empty or overlong DNS name, or an address of neither 4 nor 16 octets. -/
  | server : ¬ NameOk env.server → ConfigWhy13 env
  /-- Suites, groups or key shares that `offer_is_valid` refuses (RFC 8446 section 4.2.8). -/
  | offer : ¬ OfferValid env.config → ConfigWhy13 env

/-- An error of `Client::with_tls12`'s construction: `Config` for a reason of `ConfigWhy`, or
`Provider` after the provider returned an error. -/
def CErr (inst : provider.Provider P H K E D) (env : handshake.Env P V) (e : error.Error) : Prop :=
  (e = .Config ∧ ConfigWhy env) ∨ (e = .Provider ∧ ProviderFails inst env.p)

/-- An error of `Client::new`'s construction: `Config` for a reason of `ConfigWhy13`, or
`Provider` after the provider returned an error. -/
def CErr13 (inst : provider.Provider P H K E D) (env : handshake.Env P V) (e : error.Error) :
    Prop :=
  (e = .Config ∧ ConfigWhy13 env) ∨ (e = .Provider ∧ ProviderFails inst env.p)

/-- A ClientHello that `versions::dual::start` draws from a checked configuration encodes, in one
record (RFC 8446 section 5.1, `dual_hello_size`). -/
theorem drawn12_fits {env : handshake.Env P V} {m : Tls.Spec.ClientHello} (henv : EnvOk env)
    (hm : Drawn12 env m) : ∃ c, Tls.Spec.encodeClientHello m = .ok c ∧ c.size ≤ 2 ^ 14 := by
  obtain ⟨sg, o, ks, t, f, hcf, hf, hks, hk3, -, ht6, -, rfl⟩ := hm
  have hb := hcf.bounds
  have hsl : o.suites.val.length = 3 := by rw [o.suites.property]; simp
  have hgl : o.groups.val.length = 6 := by rw [o.groups.property]; simp
  have hsch : verify.OFFERED_SCHEMES.val.length = 12 := by
    rw [verify.OFFERED_SCHEMES.property]; simp
  refine dual_hello_size f t ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf.cookie ?_
  · have := hb.suites; rw [hf.suites]; constructor <;> simp [hsl] <;> omega
  · have := hb.groups; rw [hf.groups]; constructor <;> simp [hgl] <;> omega
  · rw [hf.shares]; exact hks
  · rw [hf.shares]; exact hk3
  · intro s hs
    rw [hf.server] at hs
    cases h : env.server with
    | Dns d => rw [h] at hs; cases hs; exact henv.serverName _ h
    | Ip a => rw [h] at hs; cases hs
  · rw [hf.schemes]; constructor <;> simp [hsch]
  · rw [hf.alpn]; exact ⟨henv.count, henv.alpn⟩
  · simpa [Slice.length] using ht6

/-- A ClientHello that `State::start` draws from a checked configuration encodes, in one record
(RFC 8446 section 5.1, `built_hello_size`). -/
theorem drawn13_fits {env : handshake.Env P V} {m : Tls.Spec.ClientHello} (henv : EnvOk env)
    (hm : Drawn13 env m) : ∃ c, Tls.Spec.encodeClientHello m = .ok c ∧ c.size ≤ 2 ^ 14 := by
  obtain ⟨sg, o, pubs, hcf, -, hpb, rfl⟩ := hm
  exact built_hello_size env o pubs hcf.bounds hpb henv

/-- `fill_random`'s law, with its error: the provider returned it. -/
theorem random_fails {inst : provider.Provider P H K E D} {p : P} (law : GenLaw inst p)
    (out : Slice Std.U8) :
    inst.fill_random p out ⦃ x => x.2.length = out.length ∧
      ∀ e, x.1 = .Err e → ProviderFails inst p ⦄ := by
  obtain ⟨a, ha, hlen⟩ := ok_of_spec (law.random out)
  rw [ha, WP.spec_ok]
  refine ⟨hlen, fun e he => Or.inr (Or.inr (Or.inr (Or.inl ⟨out, e, a.2, ?_⟩)))⟩
  rw [ha, ← he]

/-- `offer_data` (`offer_data_spec`) with its error: `Provider` when `fill_random` returned an
error. -/
theorem offer_data_err_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    (law : GenLaw inst env.p) (hc : ConfigOk env.config)
    (out : Array group.NamedGroup 3#usize) (n : Std.Usize) (hp : Picked env.config out n) :
    handshake.offer_data inst vinst env out n ⦃ r => match r with
      | .Ok o => Configured env.config (out.val.take n.val) o
      | .Err e => e = .Provider ∧ ProviderFails inst env.p ⦄ := by
  have h3 : (3#usize).val = 3 := by simp
  have h6 : (6#usize).val = 6 := by simp
  obtain ⟨s1, s2⟩ := hc.suites
  obtain ⟨g1, g2⟩ := hc.groups
  obtain ⟨p1, p2, p3⟩ := hp
  have hol := out.property
  unfold handshake.offer_data
  simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair]
  have hrand := random_fails law
  step with hrand as ⟨r, s1', hs1, hf1⟩
  cases r with
  | Err e => simp only [core.result.Result.is_err, bind_ok, ite_true, WP.spec_ok]; exact ⟨trivial, hf1 _ rfl⟩
  | Ok u =>
  simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ite_false]
  step with hrand as ⟨r, s3, hs3, hf3⟩
  cases r with
  | Err e => simp only [core.result.Result.is_err, bind_ok, ite_true, WP.spec_ok]; exact ⟨trivial, hf3 _ rfl⟩
  | Ok u =>
  simp only [core.result.Result.is_err, bind_ok, Bool.false_eq_true, ite_false]
  step with write_suites_spec env.config.cipher_suites
    (Array.to_slice (Array.repeat 3#usize 0#u16)) (by simp; omega) as ⟨s5, hl5, h5⟩
  step with write_codes_spec env.config.groups
    (Array.to_slice (Array.repeat 6#usize 0#u16)) (by simp; omega) as ⟨s7, hl7, h7⟩
  step as ⟨s8, hs8⟩
  have hs8 : s8.val = out.val.take n.val := by rw [hs8]; simp [List.slice]
  have hs8l : s8.val.length = n.val := by rw [hs8, List.length_take]; omega
  step with write_codes_spec s8
    (Array.to_slice (Array.repeat 3#usize 0#u16)) (by simp; omega) as ⟨s10, hl10, h10⟩
  have b5 : (Array.from_slice (Array.repeat 3#usize 0#u16) s5).val = s5.val :=
    Array.from_slice_val _ _ (by rw [hl5]; simp)
  have b7 : (Array.from_slice (Array.repeat 6#usize 0#u16) s7).val = s7.val :=
    Array.from_slice_val _ _ (by rw [hl7]; simp)
  have b10 : (Array.from_slice (Array.repeat 3#usize 0#u16) s10).val = s10.val :=
    Array.from_slice_val _ _ (by rw [hl10]; simp)
  have e1 : (Slice.len env.config.cipher_suites).val = env.config.cipher_suites.val.length := by
    rw [Slice.len_val]
  have e2 : (Slice.len env.config.groups).val = env.config.groups.val.length := by
    rw [Slice.len_val]
  rw [hs8l, hs8] at h10
  refine ⟨⟨?_, ?_, p2⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; rw [b5, e1]; exact h5
  · dsimp only; rw [b7, e2]; exact h7
  · dsimp only; rw [b10]; exact h10
  · dsimp only; rw [List.length_take]; omega

/-- `groups_to_share` (`groups_to_share_spec`) with its error: `Config` for a configuration that
`offer_is_valid` refuses. -/
theorem groups_to_share_err_spec (c : client.Config V) (cached : Option group.NamedGroup) :
    handshake.groups_to_share c cached ⦃ r => match r with
      | .Ok (out, n) => ConfigOk c ∧ Picked c out n
      | .Err e => e = .Config ∧ ¬ OfferValid c ⦄ := by
  unfold handshake.groups_to_share
  step with spec_and (offer_is_valid_spec c) (offer_valid_or c) as ⟨b, hb, hb'⟩
  split
  swap
  · rename_i hbf
    rw [WP.spec_ok]
    exact ⟨rfl, fun hv => hbf (hb' hv)⟩
  rename_i hbt
  have hc := hb hbt
  have := hc.groups.1
  step as ⟨g0, hg0⟩
  have plain : (do
      let (n, out1) ← handshake.shared_in_order c.groups c.key_shares (Array.repeat 3#usize g0)
      ok (core.result.Result.Ok (E := error.Error) (out1, n))) ⦃ r => match r with
        | .Ok (out, n) => ConfigOk c ∧ Picked c out n
        | .Err e => e = .Config ∧ ¬ OfferValid c ⦄ := by
    step with shared_in_order_spec c hc as ⟨n, out1, h⟩
    exact ⟨hc, h⟩
  cases cached with
  | none => exact plain
  | some g =>
    dsimp only
    rw [contains_group]; simp only [bind_ok]
    split
    · rename_i hg
      step as ⟨a, ha⟩
      refine ⟨hc, by simp, by simp, ?_⟩
      have : a.val.take (1#usize : Std.Usize).val = [g] := by
        rw [ha]
        have := take_set_front (Array.repeat 3#usize g0).val 0 g (by simp)
        simpa using this
      rw [this, List.singleton_sublist]
      simpa using hg
    · exact plain

/-- `draw` (`draw_spec`) with its errors: `Config` for a configuration that `offer_is_valid`
refuses, and `Provider` after the provider's error. -/
theorem draw_err_spec {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} (law : GenLaw inst env.p) (cached : Option group.NamedGroup) :
    handshake.resume.draw inst vinst env cached ⦃ r => match r with
      | .Ok d => ∃ pu keys pubs, Drew inst env d pu keys pubs
      | .Err e => (e = .Config ∧ ¬ OfferValid env.config) ∨
          (e = .Provider ∧ ProviderFails inst env.p) ⦄ := by
  unfold handshake.resume.draw
  step with groups_to_share_err_spec env.config cached as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact Or.inl hr
  | Ok x =>
  obtain ⟨out, n⟩ := x
  obtain ⟨hc, hp⟩ := hr
  simp only [MessageP.branch_ok, bind_ok]
  step with offer_data_err_spec (vinst := vinst) law hc out n hp as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact Or.inr hr
  | Ok o =>
  simp only [MessageP.branch_ok, bind_ok]
  step with generate_shares_spec law out n hp.three handshake.Publics.NONE none_lens
    as ⟨r, pu, hg⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    exact Or.inr hg
  | Ok shares =>
  obtain ⟨l, keys, pubs, hl, hsh, hf, hpub, hpu, hgr⟩ := hg
  simp only [MessageP.branch_ok, bind_ok]
  step with joined_spec pu hpu.1 as ⟨v, hv⟩
  have := hp.three
  have hcount : pubs.length = o.n_shares.val := by
    rw [hr.count, ← hpub.length_eq, ← hf.length_eq, hl, List.length_take, out.property]
    simp; omega
  exact ⟨pu, keys, pubs, hc, ⟨hpu.1, hv, rfl⟩, ⟨out, n, hp, hr, hgr⟩,
    ⟨l, by omega, by rw [hsh, hl], hf⟩, hpub, hpu, hcount⟩

/-- `versions::dual::start` (`start_spec`) with its errors: `CErr`. -/
theorem start_err_spec {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} (henv : EnvOk env) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (law : GenLaw inst env.p) (hdit : Ccs12P.DitHolds) (cached : Option group.NamedGroup) :
    versions.dual.start inst vinst env cached ⦃ r => match r with
      | .Ok hl => ∃ hV hD, Started inst Abs env hl hV hD
      | .Err e => CErr inst env e ⦄ := by
  unfold versions.dual.start
  rw [show ecc_field.dit.dit_state.holds = ok true from hdit]
  simp only [bind_ok, massert, ↓reduceIte]
  apply WP.spec_bind (spec_and (Offer12P.suites_12_spec env.config.cipher_suites)
    (suites_12_or env.config.cipher_suites))
  rintro ⟨su, ns⟩ ⟨⟨hns, hsc⟩, hns0⟩
  apply WP.spec_bind (spec_and (groups_12_spec env.config.groups) (groups_12_or env.config.groups))
  rintro ⟨gr, ng⟩ ⟨hng, hng0⟩
  simp only at hns hsc hng hns0 hng0
  simp only [uncurry_apply_pair]
  split_ifs with h0 h1
  · simp only [WP.spec_ok]
    refine Or.inl ⟨rfl, .offer fun hv => hns0 (fun hnil => ?_) (by rw [h0]; rfl)⟩
    have := hv.1.suites.1
    rw [hnil] at this
    simp at this
  · simp only [WP.spec_ok]
    exact Or.inl ⟨rfl, .noEcdhe fun g hg he => hng0 ⟨g, hg, he⟩ (by rw [h1]; rfl)⟩
  simp only [lift, bind_ok]
  step with PrfP.get_range_to_spec (Array.to_slice su) ns (by simp [Slice.length]; omega)
    as ⟨o, t, hot, ht1, ht2⟩
  subst hot
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  step with draw_err_spec (vinst := vinst) law cached as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    rcases hr with ⟨rfl, hv⟩ | hp
    · exact Or.inl ⟨rfl, .offer hv⟩
    · exact Or.inr hp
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
  have h12t : t.length ≤ 6 := by omega
  have hs12' : ∀ x ∈ t.val, x.val ∈ Hello12P.codes12 := by
    intro x hx
    apply hsc
    have ht1' := ht1
    simp only [Array.val_to_slice] at ht1'
    rw [← ht1']
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  apply WP.spec_bind (dual_enc_spec inst henv d.offer hob ks hks hk3 hkg t h12t none
    (by simp))
  rintro ⟨r1, next⟩ hx
  simp only [uncurry_apply_pair]
  unfold DualEnc at hx
  cases r1 with
  | Err e =>
    simp only at hx
    simp only [MessageP.branch_err, bind_ok, MessageP.residual_err, WP.spec_ok]
    obtain ⟨-, f0, hf0, hne0⟩ := hx
    obtain ⟨c, hc, -⟩ := drawn12_fits henv
      ⟨_, d.offer, ks, t, f0, hcf, hf0, hks, hk3, hkg, h12t, hs12', rfl⟩
    exact absurd hc (hne0 c)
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
    obtain ⟨-, -, hlong⟩ := hpush
    obtain ⟨c, hc, hcs⟩ := drawn12_fits henv
      ⟨_, d.offer, ks, t, f, hcf, hf, hks, hk3, hkg, h12t, hs12', rfl⟩
    obtain rfl := ok_inj (henc.symm.trans hc)
    rw [bs_size, ← hd'] at hcs
    omega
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

/-- `Core::new` (`core_new_spec`) with its errors: `CErr`. -/
theorem core_new_err_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds) :
    versions.dual.Core.new pinst vinst p config server cached ⦃ r => match r with
      | .Ok x => Begun pinst vinst Abs cfg auth rel x
      | .Err e => CErr pinst.providerProviderInst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ e ⦄ := by
  unfold versions.dual.Core.new
  step with spec_and (protocols_spec config.alpn) (protocols_or config.alpn) as ⟨b, hb, hbo⟩
  by_cases hb1 : b = true
  swap
  · rw [ite_of_neg hb1, WP.spec_ok]; exact Or.inl ⟨rfl, .alpn fun h => hb1 (hbo h)⟩
  rw [ite_of_pos hb1]
  step with spec_and (name_valid_spec server) (name_or server) as ⟨b', hb', hbn⟩
  by_cases hb2 : b' = true
  swap
  · rw [ite_of_neg hb2, WP.spec_ok]; exact Or.inl ⟨rfl, .server fun h => hb2 (hbn h)⟩
  rw [ite_of_pos hb2]
  obtain ⟨h1, h2⟩ := hb hb1
  obtain ⟨h3, h4⟩ := hb' hb2
  have henv : EnvOk (⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ : handshake.Env P V) :=
    ⟨fun n hn => ⟨(h3 n hn).1, (h3 n hn).2.trans (by norm_num)⟩, h1, h2⟩
  simp only [lift, bind_ok]
  step with start_err_spec (vinst := vinst) henv Abs glaw hdit cached as ⟨r, hr⟩
  cases r with
  | Err e => question; exact hr
  | Ok hl =>
    question
    step with owned_name_spec server (fun d hd => (h3 d hd).2) h4 as ⟨o, ho⟩
    obtain ⟨hV, hD, hst⟩ := hr
    refine ⟨hV, hD, cfg12Of auth config.alpn hl.offer_12 hl.first.val, hl, rfl, hst.core.sent.1,
      hst.out, hst.core.sim, server, ho, law henv, law12 _ _, hst.core,
      ⟨ByteArray.empty, by rw [ByteArray.empty_append]; exact hst.out⟩, rfl, hst.inbox.1, rfl, ⟨0, ?_⟩,
      ⟨0, ?_⟩⟩
    · rw [hst.inbox.2]; exact undecided_empty cfg hV
    · rw [hst.inbox.2]; exact undecided_empty cfg hD

/-- **The dual client's construction errors.** `Client::with_tls12` (`with_tls12_spec`) fails only
with `Config` for a reason of `ConfigWhy`, or with `Provider` after the provider returned an error
(`CErr`). -/
theorem with_tls12_err_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hguard : VersionsP.DitReturns) (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds) :
    versions.Client.with_tls12 pinst vinst p config server cached ⦃ r => match r with
      | .Ok x => ∃ d, x = ⟨.Dual d⟩ ∧ Begun pinst vinst Abs cfg auth rel d.core
      | .Err e => CErr pinst.providerProviderInst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ e ⦄ := by
  obtain ⟨g, hg⟩ := hguard
  unfold versions.Client.with_tls12 versions.dual.Dual.new
  rw [hg, bind_ok]
  step with core_new_err_spec (vinst := vinst) (Abs := Abs) (cfg := cfg) (auth := auth) (rel := rel) p
    config server cached law law12 glaw hdit as ⟨r, hr⟩
  cases r with
  | Err e => question; question; exact hr
  | Ok x => question; question; exact ⟨⟨x⟩, rfl, hr⟩


/-- **`Client::with_tls12` gives a client** on a configuration that meets none of `ConfigWhy`'s
conditions, over a provider that does not fail. -/
theorem with_tls12_ok {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (hguard : VersionsP.DitReturns) (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ →
      Laws pinst.providerProviderInst vinst Abs ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg)
    (law12 : ∀ o f, Laws12 pinst vinst ⟨p, config, server, Array.to_slice verify.OFFERED_SCHEMES⟩ Abs
      (cfg12Of auth config.alpn o f) rel)
    (glaw : GenLaw pinst.providerProviderInst p) (hdit : DitHolds)
    (ha : AlpnOk config.alpn) (hn : NameOk server) (ho : OfferValid config)
    (hg : ∃ g ∈ config.groups.val, Ecdhe g)
    (hp : ¬ ProviderFails pinst.providerProviderInst p) :
    versions.Client.with_tls12 pinst vinst p config server cached ⦃ r => ∃ x, r = .Ok x ∧
      ∃ d, x = ⟨.Dual d⟩ ∧ Begun pinst vinst Abs cfg auth rel d.core ⦄ := by
  refine WP.spec_mono (with_tls12_err_spec (Abs := Abs) (cfg := cfg) (auth := auth) (rel := rel)
    hguard p config server cached law law12 glaw hdit) fun r hr => ?_
  cases r with
  | Ok x => exact ⟨x, rfl, hr⟩
  | Err e =>
    exfalso
    rcases hr with ⟨-, hw⟩ | ⟨-, hf⟩
    · cases hw with
      | alpn h => exact h ha
      | server h => exact h hn
      | offer h => exact h ho
      | noEcdhe h => obtain ⟨g, hg1, hg2⟩ := hg; exact h g hg1 hg2
    · exact hp hf
/-! ## The TLS 1.3 client's construction -/

/-- `State::start` (`state_start_spec`) with its errors: `CErr13`, or `BufferFull` when the drawn
ClientHello's records do not fit after the output's `q` octets. -/
theorem state_start_err_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V} (henv : EnvOk env)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (law : GenLaw inst env.p)
    (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap)
    (cached : Option group.NamedGroup) :
    handshake.State.start inst vinst env io cached ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.write = io.write ∧
      x.2.ccs_sent = io.ccs_sent ∧ match x.1 with
      | .Ok st => ∃ w h, st = .WaitServerHello w ∧ HelloRep inst Abs env w h ∧
          FirstHello env.config h ∧ ∃ ch r, h.messages = [ch] ∧ PlainRecords 0x0301 ch r ∧
            bs x.2.out.val = bs io.out.val ++ r
      | .Err e => CErr13 inst env e ∨ (e = .BufferFull ∧ ∃ m c, Drawn13 env m ∧
          Tls.Spec.encodeClientHello m = .ok c ∧ outCap < io.out.val.length + recordsLen c.size) ⦄ := by
  unfold handshake.State.start
  step with groups_to_share_err_spec env.config cached as ⟨r, hr⟩
  cases r with
  | Err e => question; exact ⟨hcap, trivial, trivial, trivial, Or.inl (Or.inl ⟨hr.1, .offer hr.2⟩)⟩
  | Ok x =>
  obtain ⟨out, n⟩ := x
  obtain ⟨hc, hp⟩ := hr
  question
  step with offer_data_err_spec (vinst := vinst) law hc out n hp as ⟨r, hr⟩
  cases r with
  | Err e => question; exact ⟨hcap, trivial, trivial, trivial, Or.inl (Or.inr hr)⟩
  | Ok o =>
  question
  step with generate_shares_spec law out n hp.three handshake.Publics.NONE none_lens
    as ⟨r, pu, hg⟩
  cases r with
  | Err e => question; exact ⟨hcap, trivial, trivial, trivial, Or.inl (Or.inr hg)⟩
  | Ok shares =>
  obtain ⟨l, keys, pubs, hl, hsh, hf, hpub, hpu, hgr⟩ := hg
  question
  have hcount : pubs.length = o.n_shares.val := by
    rw [hr.count, ← hpub.length_eq, ← hf.length_eq, hl, List.length_take, out.property]
    have := hp.three
    simp; omega
  have hne : ∀ p ∈ pubs, 1 ≤ p.size := by
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    exact (List.forall₂_iff_get.mp hpub).2 i (by rw [hpub.length_eq]; exact hi) hi |>.2
  have hpb : ∀ q ∈ pubs, 1 ≤ q.size ∧ q.size ≤ 1665 := by
    intro q hq
    refine ⟨hne q hq, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨h1, h2⟩ := hpu.2.2 i hi
    rw [h2, bs_size, List.length_take]
    omega
  step with encode_hello_spec (vinst := vinst) henv o hr.bounds pu hpu hcount hne none
    (by simp) as ⟨r, next, hx⟩
  cases r with
  | Err e =>
    obtain ⟨c, hc, -⟩ := drawn13_fits henv ⟨_, o, pubs, hr, hcount, hpb, rfl⟩
    exact absurd hc (hx.2 c)
  | Ok val =>
  obtain ⟨ch, at_⟩ := val
  obtain ⟨henc, ⟨ext, ne, hnext⟩, hoffs, hin⟩ := hx
  question
  have hd0 : (alloc.vec.Vec.deref ch).val = ch.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  step with spec_and (send_plaintext_spec inst io hcap (alloc.vec.Vec.deref ch) 769#u16)
    (send_plaintext_room inst io hcap (alloc.vec.Vec.deref ch) 769#u16)
    as ⟨r, io1, s1, s2, s3, s4, s5, s6⟩
  cases r with
  | Err e =>
    question
    exact ⟨s1, s2, s3, s4, Or.inr ⟨s6.1, _, bs ch.val, ⟨_, o, pubs, hr, hcount, hpb, rfl⟩,
      henc, by rw [bs_size, ← hd0]; exact s6.2⟩⟩
  | Ok u =>
  obtain ⟨r, hrec, hout⟩ := s5
  question
  have hd : (alloc.vec.Vec.deref ch).val = ch.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  rw [hd] at hrec
  have hkg : (o.share_groups.val.take o.n_shares.val).map (·.val) =
      keys.map (fun k => k.1.code) := by
    rw [hr.shares, show keys.map (fun k => k.1.code) = (keys.map (·.1)).map (·.code) from by simp,
      hgr, List.map_map]; rfl
  have hkeys : keys ≠ [] := by
    rintro rfl
    have h0 := hf.length_eq
    have h1 := hp.one
    rw [hl, List.length_nil] at h0
    omega
  have hob := hr.bounds
  refine ⟨s1, s2, s3, s4, _,
    { hello := builtHello env o (entriesOf o pubs) none, messages := [bs ch.val], keys,
      retry := none }, rfl, ⟨?_, hoffs, ?_, ⟨rfl, by rw [hd], encoded_short henc⟩, ?_⟩,
    ⟨rfl, ⟨_, henc, rfl⟩, hr.suites, ?_, ?_, hkeys, ?_, ?_⟩, bs ch.val, r, rfl, ?_, hout⟩
  · rw [hnext]; exact ⟨hob.suites, hob.groups, hob.shares⟩
  · have := hp.three
    exact ⟨l, by omega, by rw [hsh, hl], hf⟩
  · intro c a h
    cases h
    refine ⟨_, pubs, rfl, ?_, hne, ?_, ?_⟩
    · rw [hnext]; exact hcount
    · rw [hnext]; rfl
    · rw [hd]; exact ⟨rfl, hin⟩
  · rw [built_offer]; exact hr.groups
  · exact ⟨_, built_shares env o _ none, zip_shares _ _ _ hkg hpub⟩
  · rw [hgr]
    exact List.Nodup.map (fun _ _ h => specGroup_inj h) (hp.order.nodup hc.distinct)
  · rw [hgr]; exact hp.order.map _
  · simpa using hrec

/-- `Connection::start` (`start_connection_spec`) with its errors: `CErr13`. -/
theorem start_connection_err_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (cfg : Tls.Spec.ClientConfig Pk)
    (henv : EnvOk env) (law : GenLaw inst env.p) (cached : Option group.NamedGroup) :
    connection.Connection.start inst vinst env cached ⦃ y => match y with
      | .Ok x => ∃ h c ch, FirstHello env.config h ∧ h.messages = [ch] ∧
          Driven inst Abs env cfg h x c ByteArray.empty ByteArray.empty ∧
          PlainRecords 0x0301 ch (bs x.io.out.val)
      | .Err e => CErr13 inst env e ⦄ := by
  unfold connection.Connection.start
  step with state_start_err_spec (vinst := vinst) henv Abs law
    { out := alloc.vec.Vec.new Std.U8, read := none, write := none, ccs_sent := false }
    (by simp) cached as ⟨r, io, q1, q2, q3, q4, q5⟩
  cases r with
  | Err e =>
    question
    rcases q5 with h | ⟨-, m, c, hm, hc, hl⟩
    · exact h
    · obtain ⟨c', hc', hs'⟩ := drawn13_fits henv hm
      obtain rfl := ok_inj (hc.symm.trans hc')
      have := records_fit hs'
      revert hl
      simp <;> omega
  | Ok st =>
    obtain ⟨w, h, rfl, hrep, hfirst, ch, r, hm, hrec, hout⟩ := q5
    question
    have hout : bs io.out.val = r := by rw [hout]; simp [bs_nil]
    refine ⟨h, _, ch, hfirst, hm, ⟨⟨⟨.WaitServerHello w, 0, rfl, Nat.zero_le _, ?_⟩, ?_, ?_, ?_, ?_,
      ?_, ?_⟩, Or.inl ⟨rfl, ?_, ?_, ?_, _, .start, ?_⟩⟩, by rw [hout]; exact hrec⟩
    · exact ⟨rfl, hrep, q1, q2, q3⟩
    all_goals first
      | rfl
      | (exact Or.inl (by simp))
      | (intro _; rfl)
      | simp [bs_nil]

section
variable {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}
  {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello}

/-- `Client::new` (`new_spec`) with its errors: `CErr13`, `Config` for a reason of `ConfigWhy13`
or the provider's failure. -/
theorem new_err_spec (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ → Laws inst vinst Abs ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ cfg)
    (glaw : GenLaw inst p) :
    client.Client.new inst vinst p config server cached ⦃ r => match r with
      | .Ok x => ∃ h c ch, FirstHello config h ∧ h.messages = [ch] ∧
          Runs inst vinst Abs cfg h x c ByteArray.empty ByteArray.empty ∧
          PlainRecords 0x0301 ch (bs x.connection.io.out.val)
      | .Err e => CErr13 inst ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ e ⦄ := by
  unfold client.Client.new
  step with spec_and (protocols_spec config.alpn) (protocols_or config.alpn) as ⟨b, hb, hbo⟩
  by_cases hb1 : b = true
  swap
  · rw [ite_of_neg hb1, WP.spec_ok]; exact Or.inl ⟨rfl, .alpn fun h => hb1 (hbo h)⟩
  rw [ite_of_pos hb1]
  step with spec_and (name_valid_spec server) (name_or server) as ⟨b', hb', hbn⟩
  by_cases hb2 : b' = true
  swap
  · rw [ite_of_neg hb2, WP.spec_ok]; exact Or.inl ⟨rfl, .server fun h => hb2 (hbn h)⟩
  rw [ite_of_pos hb2]
  obtain ⟨h1, h2⟩ := hb hb1
  obtain ⟨h3, h4⟩ := hb' hb2
  have henv : EnvOk (⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ : handshake.Env P V) :=
    ⟨fun n hn => ⟨(h3 n hn).1, (h3 n hn).2.trans (by norm_num)⟩, h1, h2⟩
  simp only [lift, bind_ok]
  step with start_connection_err_spec (vinst := vinst) (Abs := Abs) cfg henv glaw cached as ⟨r, hr⟩
  cases r with
  | Err e => question; exact hr
  | Ok y =>
    question
    step with owned_name_spec server (fun d hd => (h3 d hd).2) h4 as ⟨o, ho⟩
    obtain ⟨h, c, ch, k1, k2, k3, k4⟩ := hr
    exact ⟨h, c, ch, k1, k2, ⟨server, ho, law henv, k3⟩, k4⟩

end


/-- **`Client::new` gives a client** on a configuration that meets none of `ConfigWhy13`'s
conditions, over a provider that does not fail. -/
theorem new_ok (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ → Laws inst vinst Abs ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ cfg)
    (glaw : GenLaw inst p) (ha : AlpnOk config.alpn) (hn : NameOk server) (ho : OfferValid config)
    (hp : ¬ ProviderFails inst p) :
    client.Client.new inst vinst p config server cached ⦃ r => ∃ x, r = .Ok x ∧
      ∃ h c ch, FirstHello config h ∧ h.messages = [ch] ∧
        Runs inst vinst Abs cfg h x c ByteArray.empty ByteArray.empty ∧
        PlainRecords 0x0301 ch (bs x.connection.io.out.val) ⦄ := by
  refine WP.spec_mono (new_err_spec p config server cached law glaw) fun r hr => ?_
  cases r with
  | Ok x => exact ⟨x, rfl, hr⟩
  | Err e =>
    exfalso
    rcases hr with ⟨-, hw⟩ | ⟨-, hf⟩
    · cases hw with
      | alpn h => exact h ha
      | server h => exact h hn
      | offer h => exact h ho
    · exact hp hf
end TlsClient.DualP
