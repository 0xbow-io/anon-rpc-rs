import TlsClient.Proofs.LinkDecide
import TlsClient.Proofs.DualRetried

/-!
# `link::retried`

The second link hello after a HelloRetryRequest: the specification's client takes the message to
its second `WAIT_SH` at the link hello, with the cookie where the link client's sort puts it
(`retry_link`), and the TLS 1.3 code starts there with the 1.3 view of it.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.SuiteP TlsClient.AgreeP

variable {P V H K E D Pk : Type}

theorem hrr_okX {X : Nat → Prop} {o o' : Tls.Spec.Offer} (hs : OfferSimX X o o')
    {b : Tls.Spec.ServerHello} {r : Tls.Spec.RetryRequest}
    (h : Tls.Spec.checkHelloRetryRequest o b = .ok r) :
    Tls.Spec.checkHelloRetryRequest o' b = .ok r := by
  unfold Tls.Spec.checkHelloRetryRequest at h ⊢
  cases hc : Tls.Spec.checkServerHelloCommon o b true with
  | error a => rw [hc] at h; cases h
  | ok v => rw [common_ok hs hc, hs.groups, hs.shares]; rw [hc] at h; exact h

theorem hrr_errX {X : Nat → Prop} {o o' : Tls.Spec.Offer} (hs : OfferSimX X o o')
    {b : Tls.Spec.ServerHello}
    {a : Tls.Spec.AlertDescription} (h : Tls.Spec.checkHelloRetryRequest o b = .error a) :
    Tls.Spec.checkHelloRetryRequest o' b = .error a ∨
      (a = .illegalParameter ∧ b.cipherSuite ∉ o.cipherSuites ∧ b.cipherSuite ∈ o'.cipherSuites) ∨
      (a = .unsupportedExtension ∧ ExtX X b.extensions) := by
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

theorem link_ccs_bs : bs (Array.to_slice link.CCS_RECORD).val = ccsRecord false := by
  simp only [ccsRecord, link.CCS_RECORD, Array.val_to_slice]
  decide +kernel

theorem whole_message_spec (s : Slice Std.U8) (hw : Whole s.val) (h65 : s.val.length ≤ 4 + 65535) :
    link.whole_message s ⦃ r => ∃ m, r = .Ok m ∧ m.val = s.val ⦄ := by
  unfold link.whole_message
  step with InboxP.first_message_spec s as ⟨r, hr⟩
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
  simp only [branch_ok, bind_ok, WP.spec_ok]
  exact ⟨m, rfl, by rw [hmt]; exact whole_take hw (hmt ▸ hmw) hml⟩

theorem LinkOffer.share_only {od od' : handshake.OfferData} {r s : Array Std.U8 32#usize}
    {g : Std.U16} (h : LinkOffer od r s g) {code : Std.U16} {sg : Array Std.U16 3#usize}
    (ho : od' = { od with share_groups := sg, n_shares := 1#usize }) (hs : sg.val.take 1 = [code]) :
    LinkOffer od' r s code := by
  subst ho
  exact ⟨h.random, h.sid, h.suites, h.n_suites, h.groups, h.n_groups, hs, rfl, h.ext, h.n_ext⟩

/-- What `retried` leaves: the specification's client in its second `WAIT_SH` at the link hello
and the TLS 1.3 view of it, with the change_cipher_spec and the second ClientHello queued; or a
refusal of the specification's, one of `MsgAltX L13`'s, or an error of the client's own. -/
def LinkRetriedOut (inst : provider.Provider P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (hD : Tls.Spec.Hello)
    (msg : ByteArray) (out : alloc.vec.Vec Std.U8)
    (x : core.result.Result (handshake.State P H K E D) error.Error × alloc.vec.Vec Std.U8) :
    Prop :=
  match x.1 with
  | .Ok st => ∃ fresh hV2 hD2 w' ch2, Tls.Spec.clientStep cfg fresh (.waitSh hD) msg =
        .ok (.waitSh hD2, [bs ch2]) ∧ st = .WaitServerHello w' ∧ HelloRep inst Abs env w' hV2 ∧
      HelloSimX L13 hV2 hD2 ∧ ch2.length ≤ 2 ^ 14 ∧ x.2.val.length ≤ outCap ∧
      bs x.2.val = bs out.val ++ ccsRecord false ++ Tls.Spec.encodeRecord 22 0x0303 (bs ch2)
  | .Err e => x.2.val.length ≤ outCap ∧ (∃ o, bs x.2.val = bs out.val ++ o) ∧
      ((∃ a, errAlert e = some a ∧ ((∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) msg = .error a) ∨
        MsgAltX L13 cfg (.waitSh hD) msg a)) ∨ RetryWhy inst env.p cfg hD msg out.val.length e)

theorem link_retried_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {n : Slice Std.U8} (hsn : env.server = .Dns n)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw pinst.providerProviderInst env.p Abs) (glaw : GenLaw pinst.providerProviderInst env.p)
    (cfg : Tls.Spec.ClientConfig Pk)
    {h : link.Hello P H K E D} {hV hD : Tls.Spec.Hello}
    (hc : LinkCore pinst.providerProviderInst h n.val hV hD)
    (hw : Whole h.inbox.hs.val) (h65 : h.inbox.hs.val.length ≤ 4 + 65535)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs h.inbox.hs.val) = true)
    (out : alloc.vec.Vec Std.U8) (hout : out.val.length ≤ outCap) :
    link.retried pinst vinst env h out ⦃ x =>
      LinkRetriedOut pinst.providerProviderInst Abs env cfg hD (bs h.inbox.hs.val) out x ⦄ := by
  have hdr := SessionP.deref_val h.inbox.hs
  have ht2 := hrr_type hhrr
  have hdec := decode_whole 2 Tls.Spec.decodeServerHelloBody _ hw ht2
  have hDr := hc.sent.2.2.1
  have hDc := hc.sent.2.2.2
  obtain ⟨lh, hlo, hDh, hVh⟩ := hc.lh
  have hstep : ∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs h.inbox.hs.val) =
      (Tls.Spec.decoded (Tls.Spec.Decoder.run Tls.Spec.decodeServerHelloBody
        (bs (h.inbox.hs.val.drop 4)))).bind fun b =>
        (Tls.Spec.onHelloRetryRequest fresh hD (bs h.inbox.hs.val) b).bind fun h' =>
          .ok (.waitSh h', h'.messages.getLast?.toList) := by
    intro fresh
    unfold Tls.Spec.clientStep
    dsimp only
    rw [if_neg (by rw [ht2]; decide)]
    simp only [hhrr, hDr, Option.isSome_none, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [show Tls.Spec.HandshakeType.serverHello = 2 from rfl, hdec]
    rfl
  unfold link.retried
  apply WP.spec_bind (whole_message_spec (alloc.vec.Vec.deref h.inbox.hs) (by rw [hdr]; exact hw)
    (by rw [hdr]; exact h65))
  rintro r ⟨m, rfl, hm⟩
  rw [hdr] at hm
  have h4 : 4 ≤ m.val.length := by rw [hm]; exact hw.header
  simp only [bind_ok, branch_ok]
  rw [get_from4 m h4]
  simp only [bind_ok, core.option.Option.unwrap_or_default]
  have hdrop : (m.drop 4#usize).val = h.inbox.hs.val.drop 4 := by simp [Slice.drop, hm]
  step with decode_server_hello_spec (m.drop 4#usize) as ⟨r, hd⟩
  rw [hdrop] at hd
  cases r with
  | Err e =>
    simp only [bind_ok, residual_err, branch_err, WP.spec_ok]
    refine ⟨hout, ⟨ByteArray.empty, by simp⟩, ?_⟩
    rcases hd with ⟨de, hx, ha⟩ | ⟨hl', hQ⟩
    · refine Or.inl ⟨de.alert, ha, Or.inl fun fresh => ?_⟩
      rw [hstep fresh, hx]; rfl
    · exact Or.inr (Or.inl (Or.inl ⟨hl', ht2, fun b hb => hQ b (by rw [← hdec]; exact hb)⟩))
  | Ok sh =>
  obtain ⟨b, hrun, hb⟩ := hd
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨hr1, hr2⟩ := hello_retry ht2 hrun
  have hbr : Tls.Spec.bytesEq b.random Tls.Spec.helloRetryRequestRandom = true := by
    rw [← hr1, hhrr]
  have hk : helloKind b.random = .helloRetryRequest := by
    unfold helloKind; rw [hbr]; rfl
  have hstep' : ∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs h.inbox.hs.val) =
      (Tls.Spec.onHelloRetryRequest fresh hD (bs h.inbox.hs.val) b).bind fun h' =>
          .ok (.waitSh h', h'.messages.getLast?.toList) := by
    intro fresh; rw [hstep fresh, hrun]; rfl
  obtain ⟨od, hodeq, hod⟩ := ChecksP.ok_of_spec (link_offer_spec h.random h.session_id)
  simp only [group.NamedGroup.code, lift, bind_ok, link.offered] at hodeq ⊢
  rw [hodeq]
  simp only [bind_ok]
  have hod' : LinkOffer od lh.random lh.session_id 29#u16 := by
    rw [hlo.random, hlo.sid]; exact hod
  obtain ⟨o, ho, hoo⟩ := hod'.rep (UScalar.eq_of_val_eq (by rw [hlo.group]; rfl))
  simp only [handshake.resume.offer]
  rw [ho]
  simp only [bind_ok]
  step with check_hello_retry_request_spec o sh b hb hr2 hk as ⟨r, hcr⟩
  rw [hoo] at hcr
  have hsim : OfferSimX L13 (Tls.Spec.Offer.ofClientHello (linkView lh))
      (Tls.Spec.Offer.ofClientHello hD.hello) := by
    rw [hDh]; exact link_sim lh (linkOrder_perm _ false)
  have hmV : hV.messages = [bs h.first.val] := by rw [hc.view]; exact hc.sent.2.1
  have hkV : hV.keys = hD.keys := hc.keysV
  have hfl : h.first.val.length ≤ 2 ^ 32 := by have := hc.short; omega
  cases r with
  | Err e =>
    simp only [bind_ok, residual_err, branch_err, core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]
    refine ⟨hout, ⟨ByteArray.empty, by simp⟩, ?_⟩
    cases hch : Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello (linkView lh)) b with
    | ok r => rw [hch] at hcr; exact hcr.elim
    | error a =>
    rw [hch] at hcr
    refine Or.inl ⟨a, hcr, ?_⟩
    rcases hrr_errX hsim hch with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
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
  cases hch : Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello (linkView lh)) b with
  | error a => rw [hch] at hcr; exact hcr.elim
  | ok r =>
  rw [hch] at hcr
  have hcr : RetryOk rr r := hcr
  have hchD := hrr_okX hsim hch
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have herr0 : ∀ e : error.Error, ∀ a, errAlert e = some a →
      (∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs h.inbox.hs.val) = .error a) →
      LinkRetriedOut pinst.providerProviderInst Abs env cfg hD (bs h.inbox.hs.val) out (.Err e, out) := by
    intro e a he hs
    exact ⟨hout, ⟨ByteArray.empty, by simp⟩, Or.inl ⟨a, he, Or.inl hs⟩⟩
  have hloc0 : ∀ e : error.Error,
      RetryWhy pinst.providerProviderInst env.p cfg hD (bs h.inbox.hs.val) out.val.length e →
      LinkRetriedOut pinst.providerProviderInst Abs env cfg hD (bs h.inbox.hs.val) out (.Err e, out) := by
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
  have hmsg' : m.val.length ≤ 2 ^ 32 := by rw [hm]; omega
  step with after_retry_spec hlaw alg (alloc.vec.Vec.deref h.first) m (by rw [hm]; exact hhrr)
    (by rw [SessionP.deref_val]; exact hfl) hmsg' as ⟨t, ht⟩
  rw [halg, hm, SessionP.deref_val] at ht
  have hfloor : ∀ c, rr.cookie = some c → 1 ≤ c.val.length ∧ c.val.length < 65536 := by
    intro c hcc
    have h1 := retry_cookie_found hch
    have h2 := hcr.cookie
    rw [hcc] at h2
    have := cookie_size hb.extensions (h1 _ h2.symm)
    simpa using this
  have hck : r.cookie = rr.cookie.map fun c => bs c.val := hcr.cookie.symm
  have hdns : client.ServerName.dns env.server = ok (some n) := by rw [hsn]; rfl
  obtain ⟨key, hkD, hgen⟩ := hc.key
  have hsn1 := hc.nmLen
  cases hg : rr.group with
  | none =>
    have hsg : r.selectedGroup = none := by rw [← hcr.group, hg]; rfl
    simp only [lift, bind_ok]
    step with PrfP.get_range_to_spec (Array.to_slice h.public) h.public_len
      (by simp [Slice.length]; exact hc.plen) as ⟨o4, t4, ho4, ht41, ht42⟩
    subst ho4
    simp only [core.option.Option.unwrap_or_default, bind_ok, hdns]
    simp only [Array.val_to_slice] at ht41
    let lh2 : link.hello.LinkHello :=
      ⟨h.random, h.session_id, h.order_seed, n, 29#u16, t4, rr.cookie⟩
    have hpub1 : 1 ≤ t4.val.length := by
      have := hgen.2.2; rw [bs_size] at this; rw [ht41]; exact this
    have hfl2 : LinkFloors lh2 := ⟨hsn1.1, hpub1, fun c hcc => (hfloor c hcc).1⟩
    have hsame : Tls.Spec.retryHello hD.hello r none hD.cookieAt =
        linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome) := by
      rw [hDh, hDc, ← hlo.seed]
      refine retry_link lh.order_seed r none hlo.random.symm hlo.sid.symm hlo.sni.symm hlo.cookie
        ⟨UScalar.eq_of_val_eq (by rw [hlo.group]; rfl), by rw [hlo.share]; exact ht41⟩ hck
    apply WP.spec_bind (link_hello_spec lh2 hfl2)
    rintro r3 hr3
    cases r3 with
    | Err e =>
      simp only [core.result.Result.map_err,
        link.retried.closure.Insts.CoreOpsFunctionFnOnceTupleOverflowError.call_once, bind_ok,
        bind_ok]
      question
      rcases hr3 with hbig | hbig | hne
      · exfalso; simp [cache.MAX_NAME_LEN, lh2] at hbig; omega
      · exfalso
        have := x25519_share_size hgen.2.1
        rw [bs_size] at this
        simp [link.hello.MAX_SHARE, lh2, Slice.length, ht41] at hbig
        simp at this; omega
      refine hloc0 _ (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => key, .internalError, ?_⟩)))
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      try dsimp only
      rw [hsame]
      cases hcx : Tls.Spec.encodeClientHello (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome)) with
      | ok c => exact absurd hcx (hne c)
      | error x => simp [Tls.Spec.computed, Except.toOption, ok_bind'] <;> rfl
    | Ok ch2 =>
    simp only [core.result.Result.map_err_ok]
    question
    have henc : Tls.Spec.encodeClientHello (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome)) =
        .ok (bs ch2.val) := hr3
    have hspec : Tls.Spec.clientStep cfg (fun _ => key) (.waitSh hD) (bs h.inbox.hs.val) =
        .ok (.waitSh (Tls.Spec.Hello.mk (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome))
          (hD.messages ++ [bs h.inbox.hs.val, bs ch2.val]) hD.keys (some r) none), [bs ch2.val]) := by
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      try dsimp only
      rw [hsame, henc]
      simp [Tls.Spec.computed, Except.toOption, ok_bind']
    have hd2 : (alloc.vec.Vec.deref ch2).val = ch2.val := SessionP.deref_val ch2
    have hc2 := encoded_short henc
    have hc24 := encoded_u24 henc
    step with room_val (alloc.vec.Vec.deref out) as ⟨i, hi⟩
    have hl6 : (Slice.len (Array.to_slice link.CCS_RECORD)).val = 6 := by
      rw [Slice.len_val]; simp [link.CCS_RECORD, Array.make]
    have hh5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
    have hl2 : (alloc.vec.Vec.len ch2).val = ch2.val.length := by simp [alloc.vec.Vec.len]
    step as ⟨i2, hi2⟩
    have hmx : i2.val + (alloc.vec.Vec.len ch2).val ≤ Usize.max := by
      rw [hi2, hl6, hh5, hl2]; have := usize_big; omega
    step as ⟨i4, hi4⟩
    have hdv : (alloc.vec.Vec.deref out).val = out.val := SessionP.deref_val out
    rw [hdv] at hi
    split_ifs with hroom
    · simp only [WP.spec_ok]
      have hr : i.val < i4.val := hroom
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      exact hloc0 _ (Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inl ⟨rfl, by rw [bs_size]; omega⟩⟩)))
    have hroom' : out.val.length + 11 + ch2.val.length ≤ outCap := by
      have hr : ¬ i.val < i4.val := hroom
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      omega
    step with update_spec hlaw ht (alloc.vec.Vec.deref ch2) (Or.inl (by simp))
      (by rw [hd2]; exact hc2) (by simp) as ⟨t', _, ht'⟩
    rw [hd2] at ht'
    step with extend_u8 out (Array.to_slice link.CCS_RECORD) (by
      simp [link.CCS_RECORD, Array.make]; omega) as ⟨out1, hout1⟩
    apply WP.spec_bind (push_hs_spec out1 messages.TLS12 (alloc.vec.Vec.deref ch2) (by
      rw [hout1]; simp [link.CCS_RECORD, Array.make]; unfold outCap at hroom'; have := usize_big; omega))
    rintro ⟨r4, out2⟩ hpush
    simp only [uncurry_apply_pair]
    have hob1 : bs out1.val = bs out.val ++ ccsRecord false := by
      rw [hout1, bs_append, link_ccs_bs]
    cases r4 with
    | Err e =>
      obtain ⟨he, hob⟩ := hpush
      simp only [bind_ok, residual_err, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨hob, hlong⟩ := hob
      refine ⟨by rw [hob, hout1]; simp [link.CCS_RECORD, Array.make]; omega,
        ⟨ccsRecord false, by rw [hob, hob1]⟩, Or.inr ?_⟩
      rw [he]
      rw [hd2] at hlong
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inr ⟨rfl, by rw [bs_size]; exact hlong⟩⟩))
    | Ok u =>
    obtain ⟨h14, hob⟩ := hpush
    dsimp only at h14 hob
    rw [hd2] at h14 hob
    simp only [bind_ok, handshake.resume.retried, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hod2 : LinkOffer od lh2.random lh2.session_id lh2.share_group := hod
    refine ⟨fun _ => key,
      Tls.Spec.Hello.mk (linkView lh2) (hV.messages ++ [bs h.inbox.hs.val, bs ch2.val]) hD.keys
        (some r) none,
      Tls.Spec.Hello.mk (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome))
        (hD.messages ++ [bs h.inbox.hs.val, bs ch2.val]) hD.keys (some r) none, _, ch2.val, hspec,
      rfl, ⟨hod.bounds, hod2.rep rfl, ?_, ?_, ?_⟩, ⟨?_, rfl, rfl, link_sim lh2 (linkOrder_perm _ _)⟩,
      h14, ?_, ?_⟩
    · refine ⟨[h.share], by simp, by simp [Array.make], ?_⟩
      rw [hkD]
      exact List.Forall₂.cons hgen.1 List.Forall₂.nil
    · refine ⟨r, specSuite cs, rfl, hcr.suite, hcr.version, hsg.symm, hcs, ?_, ?_⟩
      · show TransRep Abs t' _ (hV.messages ++ _)
        rw [hmV]; exact ht'
      · show (hV.messages ++ _).length = 3
        rw [hmV]; simp
    · intro c a h'; cases h'
    · show hD.messages ++ _ = hV.messages ++ _
      rw [hmV, hc.sent.2.1]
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
    have hcg := hrr_group hch hsg
    rw [view_offer] at hcg
    have hlg : lh.share_group.val = 29 := hlo.group
    have hc2324 : code.val = 23 ∨ code.val = 24 := by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, hlg] at hcg
      omega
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
    have hgc : specGroup g = .secp256r1 ∨ specGroup g = .secp384r1 := by
      simp only [Option.map_some] at ho2
      rcases hc2324 with h' | h' <;> rw [h'] at ho2
      · exact Or.inl (Option.some.inj (ho2.trans (rfl : Tls.Spec.NamedGroup.ofCode? 23 = some .secp256r1)))
      · exact Or.inr (Option.some.inj (ho2.trans (rfl : Tls.Spec.NamedGroup.ofCode? 24 = some .secp384r1)))
    dsimp only
    apply WP.spec_bind (generate_spec glaw g (Array.repeat 1665#usize 0#u8))
    rintro ⟨r3, fresh1⟩ hgen'
    dsimp only at hgen'
    simp only [uncurry_apply_pair]
    cases r3 with
    | Err e =>
      simp only [bind_ok, MessageP.residual_err, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨rfl, hpf⟩ := hgen'; exact hloc0 _ (Or.inr (Or.inl ⟨rfl, hpf⟩))
    | Ok val =>
    obtain ⟨share, nn⟩ := val
    obtain ⟨hn1665, hsg', key2, hkept, hpub, hpub1⟩ := hgen'
    try simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step with share_only_spec od code as ⟨o', sg, ho', hsg1⟩
    try simp only [lift, bind_ok]
    step with PrfP.get_range_to_spec (Array.to_slice fresh1) nn (by simp [Slice.length]; omega)
      as ⟨o4, t4, ho4, ht41, ht42⟩
    subst ho4
    simp only [core.option.Option.unwrap_or_default, bind_ok, hdns]
    simp only [Array.val_to_slice] at ht41
    have h97 := curve_share_size hgc hpub
    let lh2 : link.hello.LinkHello :=
      ⟨h.random, h.session_id, h.order_seed, n, code, t4, rr.cookie⟩
    have hpub1' : 1 ≤ t4.val.length := by
      rw [bs_size] at hpub1; rw [ht41]; exact hpub1
    have hfl2 : LinkFloors lh2 := ⟨hsn1.1, hpub1', fun c hcc => (hfloor c hcc).1⟩
    have hsame : Tls.Spec.retryHello hD.hello r (some ⟨code.val, bs (fresh1.val.take nn.val)⟩)
        hD.cookieAt = linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome) := by
      rw [hDh, hDc, ← hlo.seed]
      refine retry_link lh.order_seed r (some _) hlo.random.symm hlo.sid.symm hlo.sni.symm hlo.cookie
        ?_ hck
      show _ = (⟨code.val, bs t4.val⟩ : Tls.Spec.KeyShareEntry)
      rw [ht41]
    apply WP.spec_bind (link_hello_spec lh2 hfl2)
    rintro r3 hr3
    cases r3 with
    | Err e =>
      simp only [core.result.Result.map_err,
        link.retried.closure.Insts.CoreOpsFunctionFnOnceTupleOverflowError.call_once, bind_ok,
        bind_ok]
      question
      rcases hr3 with hbig | hbig | hne
      · exfalso; simp [cache.MAX_NAME_LEN, lh2] at hbig; omega
      · exfalso
        rw [bs_size] at h97
        simp [link.hello.MAX_SHARE, lh2, Slice.length, ht41] at hbig
        simp at h97; omega
      refine hloc0 _ (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => key2, .internalError, ?_⟩)))
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [← ho2]
      simp only [Option.map_some]
      try dsimp only
      rw [hpub]
      simp only [Tls.Spec.computed, ok_bind']
      try dsimp only
      rw [hsame]
      cases hcx : Tls.Spec.encodeClientHello (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome)) with
      | ok c => exact absurd hcx (hne c)
      | error x => simp [Tls.Spec.computed, Except.toOption, ok_bind'] <;> rfl
    | Ok ch2 =>
    simp only [core.result.Result.map_err_ok]
    question
    have henc : Tls.Spec.encodeClientHello (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome)) =
        .ok (bs ch2.val) := hr3
    have hspec : Tls.Spec.clientStep cfg (fun _ => key2) (.waitSh hD) (bs h.inbox.hs.val) =
        .ok (.waitSh (Tls.Spec.Hello.mk (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome))
          (hD.messages ++ [bs h.inbox.hs.val, bs ch2.val]) [(specGroup g, key2)] (some r) none),
          [bs ch2.val]) := by
      rw [hstep' _, onRetry_eq, hchD]
      simp only [ok_bind', ensure_true hens, hsg]
      rw [← ho2]
      simp only [Option.map_some]
      try dsimp only
      rw [hpub]
      simp only [Tls.Spec.computed, ok_bind']
      try dsimp only
      rw [hsame, henc]
      simp [Tls.Spec.computed, Except.toOption, ok_bind']
    have hd2 : (alloc.vec.Vec.deref ch2).val = ch2.val := SessionP.deref_val ch2
    have hc2 := encoded_short henc
    have hc24 := encoded_u24 henc
    step with room_val (alloc.vec.Vec.deref out) as ⟨i, hi⟩
    have hl6 : (Slice.len (Array.to_slice link.CCS_RECORD)).val = 6 := by
      rw [Slice.len_val]; simp [link.CCS_RECORD, Array.make]
    have hh5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
    have hl2 : (alloc.vec.Vec.len ch2).val = ch2.val.length := by simp [alloc.vec.Vec.len]
    step as ⟨i2, hi2⟩
    have hmx : i2.val + (alloc.vec.Vec.len ch2).val ≤ Usize.max := by
      rw [hi2, hl6, hh5, hl2]; have := usize_big; omega
    step as ⟨i4, hi4⟩
    have hdv : (alloc.vec.Vec.deref out).val = out.val := SessionP.deref_val out
    rw [hdv] at hi
    split_ifs with hroom
    · simp only [WP.spec_ok]
      have hr : i.val < i4.val := hroom
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      exact hloc0 _ (Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inl ⟨rfl, by rw [bs_size]; omega⟩⟩)))
    have hroom' : out.val.length + 11 + ch2.val.length ≤ outCap := by
      have hr : ¬ i.val < i4.val := hroom
      rw [hi4, hi2, hl6, hh5, hl2, hi] at hr
      omega
    step with update_spec hlaw ht (alloc.vec.Vec.deref ch2) (Or.inl (by simp))
      (by rw [hd2]; exact hc2) (by simp) as ⟨t', _, ht'⟩
    rw [hd2] at ht'
    step with extend_u8 out (Array.to_slice link.CCS_RECORD) (by
      simp [link.CCS_RECORD, Array.make]; omega) as ⟨out1, hout1⟩
    apply WP.spec_bind (push_hs_spec out1 messages.TLS12 (alloc.vec.Vec.deref ch2) (by
      rw [hout1]; simp [link.CCS_RECORD, Array.make]; unfold outCap at hroom'; have := usize_big; omega))
    rintro ⟨r4, out2⟩ hpush
    simp only [uncurry_apply_pair]
    have hob1 : bs out1.val = bs out.val ++ ccsRecord false := by
      rw [hout1, bs_append, link_ccs_bs]
    cases r4 with
    | Err e =>
      obtain ⟨he, hob⟩ := hpush
      simp only [bind_ok, residual_err, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
      obtain ⟨hob, hlong⟩ := hob
      refine ⟨by rw [hob, hout1]; simp [link.CCS_RECORD, Array.make]; omega,
        ⟨ccsRecord false, by rw [hob, hob1]⟩, Or.inr ?_⟩
      rw [he]
      rw [hd2] at hlong
      exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hspec, Or.inr ⟨rfl, by rw [bs_size]; exact hlong⟩⟩))
    | Ok u =>
    obtain ⟨h14, hob⟩ := hpush
    dsimp only at h14 hob
    rw [hd2] at h14 hob
    simp only [bind_ok, handshake.resume.retried, WP.spec_ok, core.result.Result.Insts.CoreOpsTry.branch]
    have hod2 : LinkOffer o' lh2.random lh2.session_id lh2.share_group := hod.share_only ho' hsg1
    refine ⟨fun _ => key2,
      Tls.Spec.Hello.mk (linkView lh2) (hV.messages ++ [bs h.inbox.hs.val, bs ch2.val]) [(specGroup g, key2)]
        (some r) none,
      Tls.Spec.Hello.mk (linkHelloOf lh2 (linkOrder h.order_seed lh2.cookie.isSome))
        (hD.messages ++ [bs h.inbox.hs.val, bs ch2.val]) [(specGroup g, key2)] (some r) none, _, ch2.val, hspec,
      rfl, ⟨hod2.bounds, hod2.rep rfl, ?_, ?_, ?_⟩, ⟨?_, rfl, rfl, link_sim lh2 (linkOrder_perm _ _)⟩,
      h14, ?_, ?_⟩
    · exact ⟨[share], by simp, by simp [Array.make], List.Forall₂.cons hkept List.Forall₂.nil⟩
    · refine ⟨r, specSuite cs, rfl, hcr.suite, hcr.version, by rw [← hcr.group, hg], hcs, ?_, ?_⟩
      · show TransRep Abs t' _ (hV.messages ++ _)
        rw [hmV]; exact ht'
      · show (hV.messages ++ _).length = 3
        rw [hmV]; simp
    · intro c a h'; cases h'
    · show hD.messages ++ _ = hV.messages ++ _
      rw [hmV, hc.sent.2.1]
    · show out2.val.length ≤ outCap
      have := congrArg ByteArray.size hob
      rw [ByteArray.size_append, bs_size, bs_size, enc_size, bs_size] at this
      have h1 := congrArg ByteArray.size hob1
      rw [ByteArray.size_append, bs_size, bs_size] at h1
      have := ccs_size
      omega
    · rw [hob, hob1]; simp [messages.TLS12]

/-- What `retry` leaves: the TLS 1.3 client in its second `WAIT_SH`, before any more of the
server's octets, or `fail_hello`'s state on a refusal of `LinkRetriedOut`'s. -/
def LinkRetryOut (inst : provider.Provider P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (h : link.Hello P H K E D)
    (hD : Tls.Spec.Hello) : link.Link P H K E D → Prop
  | .Tls13 c => ∃ fresh hV2 hD2 ch2,
      Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs h.inbox.hs.val) = .ok (.waitSh hD2, [bs ch2]) ∧
      HelloSimX L13 hV2 hD2 ∧ ch2.length ≤ 2 ^ 14 ∧
      bs c.io.out.val = bs h.out.val ++ ccsRecord false ++ Tls.Spec.encodeRecord 22 0x0303 (bs ch2) ∧
      DrivenG true inst Abs env cfg hV2 h.inbox.ccs.val c (startOf hV2) ByteArray.empty ByteArray.empty
  | .Failed e out' => ((∃ a, errAlert e = some a ∧
        ((∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs h.inbox.hs.val) = .error a) ∨
          MsgAltX L13 cfg (.waitSh hD) (bs h.inbox.hs.val) a)) ∨
        RetryWhy inst env.p cfg hD (bs h.inbox.hs.val) h.out.val.length e) ∧
      ∃ o, FailOut e (bs h.out.val ++ o) out'
  | _ => False

theorem link_retry_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {n : Slice Std.U8} (hsn : env.server = .Dns n)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw pinst.providerProviderInst env.p Abs) (glaw : GenLaw pinst.providerProviderInst env.p)
    (cfg : Tls.Spec.ClientConfig Pk)
    {h : link.Hello P H K E D} {hV hD : Tls.Spec.Hello}
    (hc : LinkCore pinst.providerProviderInst h n.val hV hD)
    (hw : Whole h.inbox.hs.val) (h65 : h.inbox.hs.val.length ≤ 4 + 65535)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs h.inbox.hs.val) = true)
    (hout : h.out.val.length ≤ outCap) (hccs : h.inbox.ccs.val ≤ 2) :
    link.retry pinst vinst env h ⦃ l => LinkRetryOut pinst.providerProviderInst Abs env cfg h hD l ⦄ := by
  unfold link.retry
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]
  apply WP.spec_bind (link_retried_spec (vinst := vinst) (h := { h with out := _ }) hsn hlaw glaw cfg hc
    hw h65 hhrr h.out hout)
  rintro ⟨r, out1⟩ hr
  unfold LinkRetriedOut at hr
  cases r with
  | Ok st =>
    obtain ⟨fresh, hV2, hD2, w', ch2, hstep, rfl, hrep, hsim, h14, hlen, hob⟩ := hr
    dsimp only at hlen hob
    step with conn_spec pinst.providerProviderInst { out := out1, ccs := true, ccs_received := h.inbox.ccs } _ hlen
      as ⟨c, hcd⟩
    subst hcd
    exact ⟨fresh, hV2, hD2, ch2, hstep, hsim, h14, hob,
      fresh_driven cfg (rep_dual hrep) out1 hlen true _ hccs⟩
  | Err e =>
    obtain ⟨hlen, ⟨o, ho⟩, hwhy⟩ := hr
    dsimp only at hlen ho
    apply WP.spec_mono (link_fail_spec pinst out1 hlen e)
    rintro l ⟨out', rfl, hf⟩
    exact ⟨hwhy, o, by rw [← ho]; exact hf⟩

end TlsClient.LinkP
