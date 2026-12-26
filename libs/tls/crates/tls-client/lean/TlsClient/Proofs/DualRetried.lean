import TlsClient.Proofs.DualHrr

/-!
# `versions::dual::retried`

The second dual ClientHello after a HelloRetryRequest: the specification's dual client takes the
message to its second `WAIT_SH`, and the TLS 1.3 code starts there with the TLS 1.3 view of it.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.ScheduleP TlsClient.MessageP TlsClient.SuiteP
  TlsClient.ChecksP TlsClient.AgreeP

variable {P V H K E D Pk : Type}

theorem whole_take {l : List Std.U8} {k : Nat} (hw : Whole l) (hk : Whole (l.take k))
    (hkl : k ≤ l.length) : l.take k = l := by
  have a := hw.length
  have b := hk.length
  have h4 := hk.header
  rw [List.length_take, Nat.min_eq_left hkl] at b h4
  have g : ∀ i, i < 4 → (l.take k)[i]! = l[i]! := by
    intro i hi
    rw [getElem!_pos _ i (by rw [List.length_take]; omega), getElem!_pos l i (by omega),
      List.getElem_take]
  rw [g 1 (by omega), g 2 (by omega), g 3 (by omega)] at b
  exact List.take_of_length_le (by omega)

theorem ccs_record_bs : bs (Array.to_slice versions.dual.CCS_RECORD).val = ccsRecord false := by
  simp only [ccsRecord, versions.dual.CCS_RECORD, Array.val_to_slice]
  decide +kernel

theorem room_val (out : Slice Std.U8) :
    connection.resume.room out ⦃ n => n.val = outCap - out.val.length ⦄ := by
  unfold connection.resume.room
  step with out_capacity_spec as ⟨c, hc⟩
  have := c.hBounds
  show _ = _
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat] at this hc ⊢
  rw [Nat.mod_eq_of_lt (by omega), hc, show out.len.bv.toNat = out.val.length from Slice.len_val out]
  omega


theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

/-- The 24-bit length field bounds an encoded ClientHello. -/
theorem encoded_u24 {h : Tls.Spec.ClientHello} {l : List Std.U8}
    (hx : Tls.Spec.encodeClientHello h = .ok (bs l)) : l.length < 4 + 2 ^ 24 := by
  unfold Tls.Spec.encodeClientHello Tls.Spec.encodeHandshake Tls.Spec.Encoder.uint at hx
  obtain ⟨b, -, hx⟩ := except_inv hx
  obtain ⟨t, ht, hx⟩ := except_inv hx
  obtain ⟨n, hn, hx⟩ := except_inv hx
  split at ht
  · cases ht
    split at hn
    · rename_i hb
      cases hn
      have hs := congrArg ByteArray.size (Except.ok.inj hx)
      have e : ∀ w x, (Tls.Spec.uintBytes w x).size = w := fun w x => by
        simp [Tls.Spec.uintBytes, ByteArray.size]
      simp only [ByteArray.size_append, bs_size, e] at hs
      omega
    · cases hn
  · cases ht

theorem ccs_size : (ccsRecord false).size = 6 := by
  rw [ccsRecord, if_neg (by decide), enc_size]; rfl

theorem get_from4 (m : Slice Std.U8) (h : 4 ≤ m.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) m
      { start := 4#usize } = ok (some (m.drop 4#usize)) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [if_pos (by simp [Slice.length]; omega)]

theorem hrr_suite {o : Tls.Spec.Offer} {b : Tls.Spec.ServerHello} {r : Tls.Spec.RetryRequest}
    (h : Tls.Spec.checkHelloRetryRequest o b = .ok r) : r.cipherSuite = b.cipherSuite := by
  unfold Tls.Spec.checkHelloRetryRequest at h
  obtain ⟨v, -, h⟩ := except_inv h
  dsimp only at h
  split at h <;>
    (repeat' (first | (obtain ⟨_, -, h⟩ := except_inv h) | (dsimp only at h))) <;>
    (injection h with h; rw [← h])

theorem suites_impl_spec (o : tls12.handshake.Offer12) (hn : o.n_suites.val ≤ 6) :
    tls12.handshake.Offer12.impl.suites o ⦃ s => s.val = o.suites.val.take o.n_suites.val ⦄ := by
  unfold tls12.handshake.Offer12.impl.suites
  simp only [lift, bind_ok]
  step with PrfP.get_range_to_spec (Array.to_slice o.suites) o.n_suites (by simp [Slice.length]; omega)
    as ⟨o1, t, hot, ht1, ht2⟩
  subst hot
  simp only [core.option.Option.unwrap_or_default, WP.spec_ok]
  simpa using ht1

theorem ks_facts {o : handshake.OfferData} {pu : handshake.Publics} {pubs : List ByteArray}
    (hp : PubsAt pu pubs) (hcount : pubs.length = o.n_shares.val) (hne : ∀ p ∈ pubs, 1 ≤ p.size)
    (hob : OfferOk o) {es : Array messages.KeyShareEntry 3#usize}
    (hes : ∀ j (hj : j < es.val.length), (es.val[j]).group = o.share_groups.val[j]! ∧
      (es.val[j]).key_exchange.val = chunk pu j)
    {ks : Slice messages.KeyShareEntry} (hks1 : ks.val = es.val.take o.n_shares.val) :
    ks.val.map shareOf = entriesOf o pubs ∧
    (∀ kk ∈ ks.val, 1 ≤ kk.key_exchange.val.length ∧ kk.key_exchange.val.length ≤ 1665) ∧
    ks.val.length ≤ 3 ∧
    (ks.val.map shareOf).map (·.group) = (o.share_groups.val.take o.n_shares.val).map (·.val) := by
  have hes3 : es.val.length = 3 := by simp
  let k : Nat → messages.KeyShareEntry := fun i =>
    es.val[i % 3]'(by rw [hes3]; exact Nat.mod_lt _ (by decide))
  have hesk : es.val = [k 0, k 1, k 2] := by
    apply List.ext_getElem (by simp [hes3])
    intro i h1 h2
    have : i < 3 := by simpa [hes3] using h1
    interval_cases i <;> rfl
  have hk : ∀ i, i < 3 → (k i).group = o.share_groups.val[i]! ∧
      (k i).key_exchange.val = (pu.bytes.val[i]!).val.take (pu.lens.val[i]!).val := by
    intro i hi
    have e := hes i (by rw [hes3]; exact hi)
    simp only [k, Nat.mod_eq_of_lt hi]
    exact ⟨e.1, e.2⟩
  obtain ⟨E1, E2⟩ := entries_eq hp hcount hk
  rw [← hesk] at E1 E2
  have hks_eq : ks.val.map shareOf = entriesOf o pubs := by rw [hks1]; exact E1
  have hks_pub : ks.val.map (fun k => bs k.key_exchange.val) = pubs := by rw [hks1]; exact E2
  have hle : ∀ p ∈ pubs, p.size ≤ 1665 := by
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp'
    obtain ⟨h1, h2⟩ := hp.2.2 i hi
    rw [h2, bs_size, List.length_take]
    omega
  refine ⟨hks_eq, ?_, ?_, ?_⟩
  · intro kk hkk
    have hm : bs kk.key_exchange.val ∈ pubs := by
      rw [← hks_pub]; exact List.mem_map.mpr ⟨kk, hkk, rfl⟩
    have a := hne _ hm
    have b := hle _ hm
    rw [bs_size] at a b
    exact ⟨a, b⟩
  · rw [hks1, List.length_take, hes3]; omega
  · rw [hks_eq]; exact entries_groups hcount hob.shares

theorem share_only_spec (o : handshake.OfferData) (code : Std.U16) :
    handshake.resume.share_only o code ⦃ o' => ∃ sg, o' = { o with share_groups := sg, n_shares := 1#usize } ∧
      sg.val.take 1 = [code] ⦄ := by
  unfold handshake.resume.share_only
  step as ⟨a, ha⟩
  refine ⟨a, rfl, ?_⟩
  subst ha
  have hl := o.share_groups.property
  have hb0 : (o.share_groups.set 0#usize code).val[0]? = some code := by simp [hl]
  cases hbv : (o.share_groups.set 0#usize code).val with
  | nil => rw [hbv] at hb0; simp at hb0
  | cons a m => rw [hbv] at hb0; simp at hb0; simp [hb0]

/-- Why the dual client fails on its own to answer the HelloRetryRequest `msg` from `WAIT_SH` at
`hD`, with `w` octets in its output: more extensions than it reads (`Beyond`), the provider fails,
the specification's second ClientHello does not encode, or the specification's second ClientHello
`c` is over a record or doesn't fit after a change_cipher_spec and a record header. -/
def RetryWhy (inst : provider.Provider P H K E D) (p : P) (cfg : Tls.Spec.ClientConfig Pk)
    (hD : Tls.Spec.Hello) (msg : ByteArray) (w : Nat) (e : error.Error) : Prop :=
  Beyond e msg ∨ (e = .Provider ∧ ProviderFails inst p) ∨
    (e = .Config ∧ ∃ fresh a, Tls.Spec.clientStep cfg fresh (.waitSh hD) msg = .error a) ∨
    ∃ fresh h' c, Tls.Spec.clientStep cfg fresh (.waitSh hD) msg = .ok (.waitSh h', [c]) ∧
      ((e = .BufferFull ∧ outCap < w + 11 + c.size) ∨ (e = .Config ∧ 2 ^ 14 < c.size))

theorem RetryWhy.local {inst : provider.Provider P H K E D} {p : P} {cfg : Tls.Spec.ClientConfig Pk}
    {hD : Tls.Spec.Hello} {msg : ByteArray} {w : Nat} {e : error.Error}
    (h : RetryWhy inst p cfg hD msg w e) : LocalErr e := by
  rcases h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  · exact h.local
  all_goals simp [LocalErr]

/-- What `retried` leaves: the specification's dual client in its second `WAIT_SH` and the TLS 1.3
view of it, with the change_cipher_spec and the second ClientHello queued; or a refusal of the
specification's, one of `MsgAlt`'s, or an error of the client's own. -/
def RetriedOut (inst : provider.Provider P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (hD : Tls.Spec.Hello)
    (msg : ByteArray) (out : alloc.vec.Vec Std.U8)
    (x : core.result.Result (handshake.State P H K E D) error.Error × alloc.vec.Vec Std.U8) :
    Prop :=
  match x.1 with
  | .Ok st => ∃ fresh hV2 hD2 w' ch2, Tls.Spec.clientStep cfg fresh (.waitSh hD) msg =
        .ok (.waitSh hD2, [bs ch2]) ∧ st = .WaitServerHello w' ∧ HelloRep inst Abs env w' hV2 ∧
      HelloSim hV2 hD2 ∧ ch2.length ≤ 2 ^ 14 ∧ x.2.val.length ≤ outCap ∧
      bs x.2.val = bs out.val ++ ccsRecord false ++ Tls.Spec.encodeRecord 22 0x0303 (bs ch2)
  | .Err e => x.2.val.length ≤ outCap ∧ (∃ o, bs x.2.val = bs out.val ++ o) ∧
      ((∃ a, errAlert e = some a ∧ ((∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) msg = .error a) ∨
        MsgAlt cfg (.waitSh hD) msg a)) ∨ RetryWhy inst env.p cfg hD msg out.val.length e)

theorem retried_spec {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} (henv : EnvOk env) {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw inst env.p Abs) (glaw : GenLaw inst env.p) (cfg : Tls.Spec.ClientConfig Pk)
    {hl : versions.dual.Hello P H K E D} {hV hD : Tls.Spec.Hello} (hc : HelloCore inst Abs env hl hV hD)
    (hw : Whole hl.inbox.hs.val) (h65 : hl.inbox.hs.val.length ≤ 4 + 65535)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs hl.inbox.hs.val) = true)
    (out : alloc.vec.Vec Std.U8) (hout : out.val.length ≤ outCap) :
    versions.dual.retried inst vinst env hl out ⦃ x =>
      RetriedOut inst Abs env cfg hD (bs hl.inbox.hs.val) out x ⦄ := by
  have hdr := SessionP.deref_val hl.inbox.hs
  have ht2 := hrr_type hhrr
  have hdec := decode_whole 2 Tls.Spec.decodeServerHelloBody _ hw ht2
  have hDr := hc.sent.2.2.1
  have hDc := hc.sent.2.2.2
  -- The specification's step at `hD` as one chain.
  have hstep : ∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs hl.inbox.hs.val) =
      (Tls.Spec.decoded (Tls.Spec.Decoder.run Tls.Spec.decodeServerHelloBody
        (bs (hl.inbox.hs.val.drop 4)))).bind fun b =>
        (Tls.Spec.onHelloRetryRequest fresh hD (bs hl.inbox.hs.val) b).bind fun h' =>
          .ok (.waitSh h', h'.messages.getLast?.toList) := by
    intro fresh
    unfold Tls.Spec.clientStep
    dsimp only
    rw [if_neg (by rw [ht2]; decide)]
    simp only [hhrr, hDr, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [show Tls.Spec.HandshakeType.serverHello = 2 from rfl, hdec]
    rfl
  unfold versions.dual.retried
  step with InboxP.first_message_spec (alloc.vec.Vec.deref hl.inbox.hs) as ⟨r, hr⟩
  rw [hdr] at hr
  cases r with
  | Err e =>
    exfalso
    obtain ⟨-, h4, hl⟩ := hr
    have := hw.length
    rw [bs_get _ _ (by have := hw.header; omega), bs_get _ _ (by have := hw.header; omega),
      bs_get _ _ (by have := hw.header; omega)] at hl
    omega
  | Ok o =>
  cases o with
  | none =>
    exfalso
    obtain ⟨hp, -⟩ := hr
    have hm := is_message hw
    have h1 := hm.1
    have h2 := hm.2
    rcases hp with hp | hp <;> omega
  | some m =>
  obtain ⟨h4, hml, -, hmw, hmt⟩ := hr
  have hm : m.val = hl.inbox.hs.val := by rw [hmt]; exact whole_take hw (hmt ▸ hmw) hml
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [get_from4 m h4]
  simp only [bind_ok, core.option.Option.unwrap_or_default]
  have hdrop : (m.drop 4#usize).val = hl.inbox.hs.val.drop 4 := by simp [Slice.drop, hm]
  step with decode_server_hello_spec (m.drop 4#usize) as ⟨r, hd⟩
  rw [hdrop] at hd
  cases r with
  | Err e =>
    simp only [bind_ok, MessageP.residual_err, WP.spec_ok]
    refine ⟨hout, ⟨ByteArray.empty, by simp⟩, ?_⟩
    rcases hd with ⟨de, hx, ha⟩ | ⟨hl', hQ⟩
    · refine Or.inl ⟨de.alert, ha, Or.inl fun fresh => ?_⟩
      rw [hstep fresh, hx]; rfl
    · exact Or.inr (Or.inl (Or.inl ⟨hl', ht2, fun b hb => hQ b (by rw [← hdec]; exact hb)⟩))
  | Ok sh =>
  obtain ⟨b, hrun, hb⟩ := hd
  simp only [bind_ok]
  obtain ⟨hr1, hr2⟩ := hello_retry ht2 hrun
  have hbr : Tls.Spec.bytesEq b.random Tls.Spec.helloRetryRequestRandom = true := by
    rw [← hr1, hhrr]
  have hk : helloKind b.random = .helloRetryRequest := by
    unfold helloKind; rw [hbr]; rfl
  have hstep' : ∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs hl.inbox.hs.val) =
      (Tls.Spec.onHelloRetryRequest fresh hD (bs hl.inbox.hs.val) b).bind fun h' =>
          .ok (.waitSh h', h'.messages.getLast?.toList) := by
    intro fresh; rw [hstep fresh, hrun]; rfl
  obtain ⟨o, ho, hoo⟩ := hc.rep.offer
  simp only [handshake.resume.offer]
  rw [ho]
  simp only [bind_ok]
  step with check_hello_retry_request_spec o sh b hb hr2 hk as ⟨r, hcr⟩
  rw [hoo] at hcr
  have hsim := hc.sim.offer
  cases r with
  | Err e =>
    simp only [bind_ok, MessageP.residual_err, WP.spec_ok]
    refine ⟨hout, ⟨ByteArray.empty, by simp⟩, ?_⟩
    cases hch : Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello hV.hello) b with
    | ok r => rw [hch] at hcr; exact hcr.elim
    | error a =>
    rw [hch] at hcr
    refine Or.inl ⟨a, hcr, ?_⟩
    rcases hrr_err hsim hch with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine Or.inl fun fresh => ?_
      rw [hstep' fresh, onRetry_eq, h1]; rfl
    · subst h1
      refine Or.inr (Or.inr ⟨rfl, hD, b, rfl, by rw [show Tls.Spec.HandshakeType.serverHello = 2 from rfl, hdec]; exact hrun, ?_, h3, ?_⟩)
      · exact hsim.suites12 _ h3 h2
      · cases hch' : Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello hD.hello) b with
        | error a' => exact ⟨a', fun fresh => by rw [hstep' fresh, onRetry_eq, hch']; rfl⟩
        | ok r' =>
          refine ⟨.illegalParameter, fun fresh => ?_⟩
          rw [hstep' fresh, onRetry_eq, hch']
          simp only [ok_bind', hrr_suite hch', hsim.suites12 _ h3 h2]
          rfl
    · subst h1
      exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨b, by rw [show Tls.Spec.HandshakeType.serverHello = 2 from rfl, hdec]; exact hrun, h2⟩⟩)
  | Ok rr =>
  cases hch : Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello hV.hello) b with
  | error a => rw [hch] at hcr; exact hcr.elim
  | ok r =>
  rw [hch] at hcr
  have hcr : RetryOk rr r := hcr
  have hchD := hrr_ok hsim hch
  simp only [bind_ok]
  have hprior := hc.rep.prior
  obtain ⟨hret, hmsgs, hchl⟩ := hprior
  have b1 := hc.rep.bounds
  have herr0 : ∀ e : error.Error, ∀ a, errAlert e = some a →
      (∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs hl.inbox.hs.val) = .error a) →
      RetriedOut inst Abs env cfg hD (bs hl.inbox.hs.val) out (.Err e, out) := by
    intro e a he hs
    exact ⟨hout, ⟨ByteArray.empty, by simp⟩, Or.inl ⟨a, he, Or.inl hs⟩⟩
  have hloc0 : ∀ e : error.Error, RetryWhy inst env.p cfg hD (bs hl.inbox.hs.val) out.val.length e →
      RetriedOut inst Abs env cfg hD (bs hl.inbox.hs.val) out (.Err e, out) := by
    intro e he
    exact ⟨hout, ⟨ByteArray.empty, by simp⟩, Or.inr he⟩
  step with suite_from_code_spec rr.cipher_suite as ⟨o1, ho1⟩
  rw [hcr.suite] at ho1
  cases o1 with
  | none =>
    dsimp only
    step with illegal_spec as ⟨e, he⟩
    refine herr0 e _ he fun fresh => ?_
    rw [hstep' fresh, onRetry_eq, hchD]
    simp only [ok_bind']
    rw [← ho1]; rfl
  | some cs =>
  have hcs : Tls.Spec.CipherSuite.ofCode? r.cipherSuite = some (specSuite cs) := by rw [← ho1]; rfl
  have hens : (Tls.Spec.CipherSuite.ofCode? r.cipherSuite).isSome = true := by rw [hcs]; rfl
  dsimp only
  step with SuiteP.hash_spec cs as ⟨alg, halg⟩
  have hmsg' : m.val.length ≤ 2 ^ 32 := by omega
  step with after_retry_spec hlaw alg (alloc.vec.Vec.deref hl.first) m (by rw [hm]; exact hhrr)
    (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hchl) hmsg' as ⟨t, ht⟩
  rw [halg, hm] at ht
  step with suites_impl_spec hl.offer_12 hc.offer12.1.1 as ⟨t12, ht12⟩
  have hs12 : ∀ x ∈ t12.val, x.val ∈ Hello12P.codes12 := by
    intro x hx
    apply hc.offer12.1.2
    unfold Hello12P.suitesOf
    rw [← ht12]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have ht12l : t12.length ≤ 6 := by
    have := hc.offer12.1.1
    simp only [Slice.length, ht12, List.length_take]; omega
  have hs12v : t12.val.map (·.val) = Hello12P.suitesOf hl.offer_12 := by
    unfold Hello12P.suitesOf; rw [ht12]
  have hfloor : ∀ c, rr.cookie = some c → 1 ≤ c.val.length ∧ c.val.length < 65536 := by
    intro c hcc
    have h1 := retry_cookie_found hch
    have h2 := hcr.cookie
    rw [hcc] at h2
    have := cookie_size hb.extensions (h1 _ h2.symm)
    simpa using this
  have hck : (rr.cookie.map fun c => bs c.val) = r.cookie := hcr.cookie
  obtain ⟨pu, pubs, hdr', hpa, hpn, hpne, hVh, hDh⟩ := hc.drawn
  have hD' : (alloc.vec.Vec.deref hl.first).val = hl.first.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  cases hg : rr.group with
  | none =>
    have hsg : r.selectedGroup = none := by rw [← hcr.group, hg]; rfl
    apply WP.spec_bind (entries_d_spec inst hl.drawn hdr')
    rintro ⟨es, n⟩ ⟨hn, hes⟩
    dsimp only at hn hes
    simp only [uncurry_apply_pair, lift, bind_ok]
    step with PrfP.get_range_to_spec (Array.to_slice es) n (by
        simp [Slice.length]; rw [hn]; exact b1.shares)
      as ⟨o3, ks, hok, hks1, hks2⟩
    subst hok
    simp only [core.option.Option.unwrap_or_default, bind_ok]
    simp only [Array.val_to_slice, hn] at hks1
    obtain ⟨hks_eq, hks, hk3, hkg⟩ := ks_facts hpa hpn hpne b1 hes hks1
    apply WP.spec_bind (dual_enc_spec inst henv hl.drawn.offer b1 ks hks hk3 hkg t12 ht12l rr.cookie
      hfloor)
    rintro ⟨r1, next⟩ hx
    simp only [uncurry_apply_pair]
    unfold DualEnc at hx
    cases r1 with
    | Err e =>
      simp only at hx
      simp only [bind_ok, MessageP.residual_err, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨rfl, f, hf, hne⟩ := hx
      have hdh0 : dualHelloOf f t12 = dualBuilt env hl.drawn.offer (entriesOf hl.drawn.offer pubs)
          r.cookie (Hello12P.suitesOf hl.offer_12) := by
        rw [dual_built hf t12, hks_eq, hck, hs12v]
      refine hloc0 _ (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => ⟨ByteArray.empty, ByteArray.empty⟩,
        .internalError, ?_⟩)))
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [hDh, hDc, retry_dual]
      dsimp only
      rw [← hdh0]
      cases hc : Tls.Spec.encodeClientHello (dualHelloOf f t12) with
      | ok c => exact absurd hc (hne c)
      | error x => simp [Tls.Spec.computed, Except.toOption, ok_bind'] <;> rfl
    | Ok ch2 =>
    obtain ⟨f, hf, henc, ⟨ext, nx, hnext⟩, hoffs⟩ := hx
    dsimp only at hnext hoffs
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hdh0 : dualHelloOf f t12 = dualBuilt env hl.drawn.offer (entriesOf hl.drawn.offer pubs)
        r.cookie (Hello12P.suitesOf hl.offer_12) := by
      rw [dual_built hf t12, hks_eq, hck, hs12v]
    have hspec : Tls.Spec.clientStep cfg (fun _ => ⟨ByteArray.empty, ByteArray.empty⟩) (.waitSh hD)
        (bs hl.inbox.hs.val) = .ok (.waitSh (Tls.Spec.Hello.mk (dualHelloOf f t12)
          (hD.messages ++ [bs hl.inbox.hs.val, bs ch2.val]) hD.keys (some r) none), [bs ch2.val]) := by
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [hDh, hDc, retry_dual]
      dsimp only
      rw [← hdh0, henc]
      simp [Tls.Spec.computed, Except.toOption, ok_bind']
    have hd2 : (alloc.vec.Vec.deref ch2).val = ch2.val := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    have hc2 := encoded_short henc
    have hc24 := encoded_u24 henc
    step with room_val (alloc.vec.Vec.deref out) as ⟨i, hi⟩
    have hl6 : (Slice.len (Array.to_slice versions.dual.CCS_RECORD)).val = 6 := by
      rw [Slice.len_val]; simp [versions.dual.CCS_RECORD, Array.make]
    have hh5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
    have hl2 : (alloc.vec.Vec.len ch2).val = ch2.val.length := by simp [alloc.vec.Vec.len]
    step as ⟨i2, hi2⟩
    have hmx : i2.val + (alloc.vec.Vec.len ch2).val ≤ Usize.max := by
      rw [hi2, hl6, hh5, hl2]; have := usize_big; omega
    step as ⟨i4, hi4⟩
    split_ifs with hroom
    · simp only [WP.spec_ok]
      have hr : i.val < i4.val := hroom
      have hdv : (alloc.vec.Vec.deref out).val = out.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [hdv] at hi
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      exact hloc0 _ (Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inl ⟨rfl, by rw [bs_size]; omega⟩⟩)))
    have hroom' : out.val.length + 11 + ch2.val.length ≤ outCap := by
      have hr : ¬ i.val < i4.val := hroom
      have hdv : (alloc.vec.Vec.deref out).val = out.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [hdv] at hi
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      omega
    step with update_spec hlaw ht (alloc.vec.Vec.deref ch2) (Or.inl (by simp))
      (by rw [hd2]; exact hc2) (by simp) as ⟨t', _, ht'⟩
    rw [hd2] at ht'
    step with extend_u8 out (Array.to_slice versions.dual.CCS_RECORD) (by
      simp [versions.dual.CCS_RECORD, Array.make]; omega) as ⟨out1, hout1⟩
    apply WP.spec_bind (push_hs_spec out1 messages.TLS12 (alloc.vec.Vec.deref ch2) (by
      rw [hout1]; simp [versions.dual.CCS_RECORD, Array.make]; unfold outCap at hroom'; have := usize_big; omega))
    rintro ⟨r4, out2⟩ hpush
    simp only [uncurry_apply_pair]
    have hob1 : bs out1.val = bs out.val ++ ccsRecord false := by
      rw [hout1, bs_append, ccs_record_bs]
    cases r4 with
    | Err e =>
      obtain ⟨he, hob⟩ := hpush
      simp only [bind_ok, MessageP.residual_err, WP.spec_ok]
      obtain ⟨hob, hlong⟩ := hob
      refine ⟨by rw [hob, hout1]; simp [versions.dual.CCS_RECORD, Array.make]; omega, ⟨ccsRecord false, by rw [hob, hob1]⟩, Or.inr ?_⟩
      rw [he]
      rw [hd2] at hlong
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inr ⟨rfl, by rw [bs_size]; exact hlong⟩⟩))
    | Ok u =>
    obtain ⟨h14, hob⟩ := hpush
    dsimp only at h14 hob
    rw [hd2] at h14 hob
    simp only [bind_ok, handshake.resume.retried, WP.spec_ok]
    have hdh : dualHelloOf f t12 = dualBuilt env hl.drawn.offer (entriesOf hl.drawn.offer pubs)
        r.cookie (Hello12P.suitesOf hl.offer_12) := by
      rw [dual_built hf t12, hks_eq, hck, hs12v]
    refine ⟨fun _ => ⟨ByteArray.empty, ByteArray.empty⟩,
      Tls.Spec.Hello.mk (helloOf f) (hV.messages ++ [bs hl.inbox.hs.val, bs ch2.val]) hV.keys (some r) none,
      Tls.Spec.Hello.mk (dualHelloOf f t12) (hD.messages ++ [bs hl.inbox.hs.val, bs ch2.val]) hD.keys
        (some r) none, _, ch2.val, ?_, rfl, ⟨?_, ?_, hc.rep.shares, ?_, ?_⟩, ⟨?_, hc.sim.keys, rfl, ?_⟩,
      h14, ?_, ?_⟩
    · rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [hDh, hDc, retry_dual]
      dsimp only
      rw [← hdh, henc]
      simp [Tls.Spec.computed, Except.toOption, ok_bind']
    · rw [hnext]; exact ⟨b1.suites, b1.groups, b1.shares⟩
    · exact hoffs
    · refine ⟨r, specSuite cs, rfl, hcr.suite, hcr.version, hsg.symm, hcs, ?_, ?_⟩
      · rw [hmsgs]; exact ht'
      · rw [hmsgs]; simp
    · intro c a h; cases h
    · show hD.messages ++ _ = hV.messages ++ _
      rw [hc.sim.messages]
    · exact offer_sim f t12 hs12
    · show out2.val.length ≤ outCap
      have := congrArg ByteArray.size hob
      rw [ByteArray.size_append, bs_size, bs_size, enc_size, bs_size] at this
      have h1 := congrArg ByteArray.size hob1
      rw [ByteArray.size_append, bs_size, bs_size] at h1
      have := ccs_size
      omega
    · rw [hob, hob1]; simp [messages.TLS12]
  | some code =>
    have hsg : r.selectedGroup = some code.val := by rw [← hcr.group, hg]; rfl
    step with group_from_code_spec code as ⟨o2, ho2⟩
    cases o2 with
    | none =>
      dsimp only
      step with illegal_spec as ⟨e, he⟩
      refine herr0 e _ he fun fresh => ?_
      rw [hstep' fresh, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [← ho2]
      rfl
    | some g =>
    dsimp only
    apply WP.spec_bind (generate_spec glaw g (Array.repeat 1665#usize 0#u8))
    rintro ⟨r3, fresh1⟩ hgen
    dsimp only at hgen
    simp only [uncurry_apply_pair]
    cases r3 with
    | Err e =>
      simp only [bind_ok, MessageP.residual_err, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨rfl, hpf⟩ := hgen; exact hloc0 _ (Or.inr (Or.inl ⟨rfl, hpf⟩))
    | Ok val =>
    obtain ⟨share, n⟩ := val
    obtain ⟨hn1665, hsg', key, hkept, hpub, hpub1⟩ := hgen
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with share_only_spec hl.drawn.offer code as ⟨o', sg, ho', hsg1⟩
    simp only [lift, bind_ok]
    step with PrfP.get_range_to_spec (Array.to_slice fresh1) n (by simp [Slice.length]; omega)
      as ⟨o4, s4, ho4, hs4v, hs4l⟩
    subst ho4
    simp only [core.option.Option.unwrap_or_default, bind_ok]
    simp only [Array.val_to_slice] at hs4v
    set pub := bs (fresh1.val.take n.val) with hpubd
    have hob' : OfferOk o' := by rw [ho']; exact ⟨b1.suites, b1.groups, by simp⟩
    let ks := Array.to_slice (Array.make 1#usize [({ group := code, key_exchange := s4 } :
      messages.KeyShareEntry)])
    have hks5 : ks.val = [{ group := code, key_exchange := s4 }] := by simp [ks, Array.make]
    have hks : ∀ kk ∈ ks.val, 1 ≤ kk.key_exchange.val.length ∧ kk.key_exchange.val.length ≤ 1665 := by
      intro kk hkk
      rw [hks5, List.mem_singleton] at hkk
      subst hkk
      have := hpub1
      rw [hpubd, bs_size, List.length_take] at this
      simp only [Slice.length] at hs4l
      dsimp only
      have : fresh1.val.length = 1665 := by simp
      omega
    have hkg : (ks.val.map shareOf).map (·.group) =
        (o'.share_groups.val.take o'.n_shares.val).map (·.val) := by
      rw [hks5, ho']
      dsimp only
      rw [show (1#usize : Std.Usize).val = 1 from rfl, hsg1]
      rfl
    apply WP.spec_bind (dual_enc_spec inst henv o' hob' ks hks (by rw [hks5]; simp) hkg t12 ht12l
      rr.cookie hfloor)
    rintro ⟨r1, next⟩ hx
    simp only [uncurry_apply_pair]
    unfold DualEnc at hx
    cases r1 with
    | Err e =>
      simp only at hx
      simp only [bind_ok, MessageP.residual_err, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨rfl, f, hf, hne⟩ := hx
      subst ho'
      have hdh0 : dualHelloOf f t12 = dualBuilt env hl.drawn.offer [⟨code.val, pub⟩]
          r.cookie (Hello12P.suitesOf hl.offer_12) := by
        rw [dual_built hf t12, hck, hs12v, hks5]
        simp only [List.map_cons, List.map_nil, shareOf, hs4v]
        rfl
      refine hloc0 _ (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => key, .internalError, ?_⟩)))
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [← ho2]
      simp only [Option.map_some]
      try dsimp only
      rw [hpub]
      simp only [Tls.Spec.computed, ok_bind']
      rw [hDh, hDc, retry_dual]
      dsimp only
      rw [← hdh0]
      cases hc : Tls.Spec.encodeClientHello (dualHelloOf f t12) with
      | ok c => exact absurd hc (hne c)
      | error x => simp [Tls.Spec.computed, Except.toOption, ok_bind'] <;> rfl
    | Ok ch2 =>
    obtain ⟨f, hf, henc, ⟨ext, nx, hnext⟩, hoffs⟩ := hx
    dsimp only at hnext hoffs
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    subst ho'
    have hdh0 : dualHelloOf f t12 = dualBuilt env hl.drawn.offer [⟨code.val, pub⟩]
        r.cookie (Hello12P.suitesOf hl.offer_12) := by
      rw [dual_built hf t12, hck, hs12v, hks5]
      simp only [List.map_cons, List.map_nil, shareOf, hs4v]
      rfl
    have hspec : Tls.Spec.clientStep cfg (fun _ => key) (.waitSh hD) (bs hl.inbox.hs.val) =
        .ok (.waitSh (Tls.Spec.Hello.mk (dualHelloOf f t12)
          (hD.messages ++ [bs hl.inbox.hs.val, bs ch2.val]) [(specGroup g, key)] (some r) none),
          [bs ch2.val]) := by
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [← ho2]
      simp only [Option.map_some]
      try dsimp only
      rw [hpub]
      simp only [Tls.Spec.computed, ok_bind']
      rw [hDh, hDc, retry_dual]
      dsimp only
      rw [← hdh0, henc]
      simp [Tls.Spec.computed, Except.toOption, ok_bind']
    have hd2 : (alloc.vec.Vec.deref ch2).val = ch2.val := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    have hc2 := encoded_short henc
    have hc24 := encoded_u24 henc
    step with room_val (alloc.vec.Vec.deref out) as ⟨i, hi⟩
    have hl6 : (Slice.len (Array.to_slice versions.dual.CCS_RECORD)).val = 6 := by
      rw [Slice.len_val]; simp [versions.dual.CCS_RECORD, Array.make]
    have hh5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
    have hl2 : (alloc.vec.Vec.len ch2).val = ch2.val.length := by simp [alloc.vec.Vec.len]
    step as ⟨i2, hi2⟩
    have hmx : i2.val + (alloc.vec.Vec.len ch2).val ≤ Usize.max := by
      rw [hi2, hl6, hh5, hl2]; have := usize_big; omega
    step as ⟨i4, hi4⟩
    split_ifs with hroom
    · simp only [WP.spec_ok]
      have hr : i.val < i4.val := hroom
      have hdv : (alloc.vec.Vec.deref out).val = out.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [hdv] at hi
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      exact hloc0 _ (Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inl ⟨rfl, by rw [bs_size]; omega⟩⟩)))
    have hroom' : out.val.length + 11 + ch2.val.length ≤ outCap := by
      have hr : ¬ i.val < i4.val := hroom
      have hdv : (alloc.vec.Vec.deref out).val = out.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [hdv] at hi
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      omega
    step with update_spec hlaw ht (alloc.vec.Vec.deref ch2) (Or.inl (by simp))
      (by rw [hd2]; exact hc2) (by simp) as ⟨t', _, ht'⟩
    rw [hd2] at ht'
    step with extend_u8 out (Array.to_slice versions.dual.CCS_RECORD) (by
      simp [versions.dual.CCS_RECORD, Array.make]; omega) as ⟨out1, hout1⟩
    apply WP.spec_bind (push_hs_spec out1 messages.TLS12 (alloc.vec.Vec.deref ch2) (by
      rw [hout1]; simp [versions.dual.CCS_RECORD, Array.make]; unfold outCap at hroom'; have := usize_big; omega))
    rintro ⟨r4, out2⟩ hpush
    simp only [uncurry_apply_pair]
    have hob1 : bs out1.val = bs out.val ++ ccsRecord false := by
      rw [hout1, bs_append, ccs_record_bs]
    cases r4 with
    | Err e =>
      obtain ⟨he, hob⟩ := hpush
      simp only [bind_ok, MessageP.residual_err, WP.spec_ok]
      obtain ⟨hob, hlong⟩ := hob
      refine ⟨by rw [hob, hout1]; simp [versions.dual.CCS_RECORD, Array.make]; omega, ⟨ccsRecord false, by rw [hob, hob1]⟩, Or.inr ?_⟩
      rw [he]
      rw [hd2] at hlong
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inr ⟨rfl, by rw [bs_size]; exact hlong⟩⟩))
    | Ok u =>
    obtain ⟨h14, hob⟩ := hpush
    dsimp only at h14 hob
    rw [hd2] at h14 hob
    simp only [bind_ok, handshake.resume.retried, WP.spec_ok]
    have hdh : dualHelloOf f t12 = dualBuilt env hl.drawn.offer [⟨code.val, pub⟩]
        r.cookie (Hello12P.suitesOf hl.offer_12) := by
      rw [dual_built hf t12, hck, hs12v, hks5]
      simp only [List.map_cons, List.map_nil, shareOf, hs4v]
      rfl
    refine ⟨fun _ => key,
      Tls.Spec.Hello.mk (helloOf f) (hV.messages ++ [bs hl.inbox.hs.val, bs ch2.val])
        [(specGroup g, key)] (some r) none,
      Tls.Spec.Hello.mk (dualHelloOf f t12) (hD.messages ++ [bs hl.inbox.hs.val, bs ch2.val])
        [(specGroup g, key)] (some r) none, _, ch2.val, ?_, rfl,
      ⟨?_, ?_, ⟨[share], by simp, by simp [Array.make], List.Forall₂.cons hkept List.Forall₂.nil⟩,
        ?_, ?_⟩, ⟨?_, rfl, rfl, ?_⟩, h14, ?_, ?_⟩
    · rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [← ho2]
      simp only [Option.map_some]
      try dsimp only
      rw [hpub]
      simp only [Tls.Spec.computed, ok_bind']
      rw [hDh, hDc, retry_dual]
      dsimp only
      rw [← hdh, henc]
      simp [Tls.Spec.computed, Except.toOption, ok_bind']
    · rw [hnext]; exact ⟨b1.suites, b1.groups, by simp⟩
    · exact hoffs
    · refine ⟨r, specSuite cs, rfl, hcr.suite, hcr.version, by rw [← hcr.group, hg], hcs, ?_, ?_⟩
      · rw [hmsgs]; exact ht'
      · rw [hmsgs]; simp
    · intro c a h; cases h
    · show hD.messages ++ _ = hV.messages ++ _
      rw [hc.sim.messages]
    · exact offer_sim f t12 hs12
    · show out2.val.length ≤ outCap
      have := congrArg ByteArray.size hob
      rw [ByteArray.size_append, bs_size, bs_size, enc_size, bs_size] at this
      have h1 := congrArg ByteArray.size hob1
      rw [ByteArray.size_append, bs_size, bs_size] at h1
      have := ccs_size
      omega
    · rw [hob, hob1]; simp [messages.TLS12]


end TlsClient.DualP
