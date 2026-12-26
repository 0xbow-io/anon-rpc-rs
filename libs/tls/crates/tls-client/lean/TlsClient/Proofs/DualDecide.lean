import TlsClient.Proofs.DualRetried
import TlsClient.Proofs.Public
import TlsClient.Proofs.DualLeft
import TlsClient.Proofs.Authentic
import TlsClient.Proofs.DualPlain12

/-!
# The dual client's choice

`versions::dual::decide` takes the version the first handshake message chooses: after a
HelloRetryRequest the TLS 1.3 client starts again in its second `WAIT_SH`, and otherwise the
chosen version's client reads the octets so far.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP

variable {P V H K E D Pk : Type}

/-- The TLS 1.3 client in `WAIT_SH` before any of the server's octets. -/
def startOf (h : Tls.Spec.Hello) : Tls.Spec.Connection :=
  ⟨.waitSh h, 0, ByteArray.empty, ByteArray.empty, false⟩

theorem conn_spec (inst : provider.Provider P H K E D) (sent : connection.resume.Sent)
    (st : handshake.State P H K E D) (hout : sent.out.val.length ≤ outCap) :
    connection.resume.connection inst sent st ⦃ c => c =
      { phase := .Live st,
        io := { out := sent.out, read := none, write := none, ccs_sent := sent.ccs },
        rx := alloc.vec.Vec.new Std.U8, plain_at := 0#usize, plain_end := 0#usize,
        hs := alloc.vec.Vec.new Std.U8, ccs_received := sent.ccs_received,
        empty_records := 0#usize, peer_closed := false } ⦄ := by
  unfold connection.resume.connection
  step with out_capacity_spec as ⟨c, hc⟩
  have : (alloc.vec.Vec.len sent.out) ≤ c := by
    have h1 : (alloc.vec.Vec.len sent.out).val = sent.out.val.length := by simp [alloc.vec.Vec.len]
    scalar_tac
  simp [massert, this]

/-- A connection that starts in `WAIT_SH` is the TLS 1.3 client's before any octets. -/
theorem fresh_driven {inst : provider.Provider P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {env : handshake.Env P V} (cfg : Tls.Spec.ClientConfig Pk) {w : handshake.WaitServerHello P H K E D}
    {h : Tls.Spec.Hello} (hrep : HelloRepG true inst Abs env w h) (out : alloc.vec.Vec Std.U8)
    (hout : out.val.length ≤ outCap) (ccs : Bool) (n : Std.Usize) (hn : n.val ≤ 2) :
    DrivenG true inst Abs env cfg h n.val
      { phase := .Live (.WaitServerHello w),
        io := { out := out, read := none, write := none, ccs_sent := ccs },
        rx := alloc.vec.Vec.new Std.U8, plain_at := 0#usize, plain_end := 0#usize,
        hs := alloc.vec.Vec.new Std.U8, ccs_received := n,
        empty_records := 0#usize, peer_closed := false } (startOf h) ByteArray.empty
      ByteArray.empty := by
  refine ⟨⟨⟨.WaitServerHello w, 0, rfl, Nat.zero_le _, ⟨rfl, hrep, hout, rfl, rfl⟩⟩, ?_,
    (Or.inl (by show (0 : Nat) < 4; decide)), ?_, ?_,
    hn, ?_⟩, Or.inl ⟨rfl, ?_, ?_, ?_, _, .start, ?_⟩⟩
  all_goals first
    | rfl
    | (exact Or.inl (by simp))
    | (unfold Tls.Spec.IsPartial; simp)
    | (intro _; rfl)
    | simp [bs_nil, startOf]

/-- What is left of the dual first flight: the ClientHello's record, but for the octets the
caller has taken from its front. -/
def HelloOut (hl : versions.dual.Hello P H K E D) : Prop :=
  ∃ pre, pre ++ bs hl.out.val = Tls.Spec.encodeRecord 22 0x0301 (bs hl.first.val)

theorem hello_cap {hl : versions.dual.Hello P H K E D} (hout : HelloOut hl)
    (hs : hl.first.val.length ≤ 2 ^ 14) : hl.out.val.length ≤ outCap := by
  obtain ⟨pre, hpre⟩ := hout
  have := congrArg ByteArray.size hpre
  rw [ByteArray.size_append, bs_size, enc_size, bs_size] at this
  unfold outCap
  omega

/-- What `fail` leaves after the octets `before`: the alert record, when the error has one. -/
def FailOut (e : error.Error) (before : ByteArray) (out : alloc.vec.Vec Std.U8) : Prop :=
  (error.Error.alert e = ok none ∧ bs out.val = before) ∨
    ∃ d c, error.Error.alert e = ok (some d) ∧ error.AlertDescription.code d = ok c ∧
      bs out.val = before ++ Tls.Spec.encodeRecord 21 0x0303 (bs [2#u8, c])

theorem fail_d_spec (inst : provider.Provider P H K E D) (out : alloc.vec.Vec Std.U8)
    (hout : out.val.length ≤ outCap) (e : error.Error) :
    versions.dual.fail inst out e ⦃ ph => ∃ out', ph = .Failed e out' ∧
      FailOut e (bs out.val) out' ⦄ := by
  unfold versions.dual.fail
  obtain ⟨o, ho⟩ : ∃ o, error.Error.alert e = ok o := by cases e <;> exact ⟨_, rfl⟩
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none => simp only [WP.spec_ok]; exact ⟨out, rfl, Or.inl ⟨ho, rfl⟩⟩
  | some d =>
    obtain ⟨c, hc⟩ : ∃ c, error.AlertDescription.code d = ok c := by cases d <;> exact ⟨_, rfl⟩
    unfold inbox.alert_record
    simp only [record.ContentType.code, hc, bind_ok, lift]
    refine WP.spec_bind (extend_max _ _ ?_) ?_
    · simp [Array.make]; have := usize_big; unfold outCap at hout; omega
    intro o1 h1
    simp only [WP.spec_ok]
    refine ⟨o1, rfl, Or.inr ⟨d, c, ho, hc, ?_⟩⟩
    rw [h1, bs_append]
    congr 1
    rw [← bs_ofBA (Tls.Spec.encodeRecord _ _ _), enc_data, ofBA_bs]
    congr 1
    simp only [Array.val_to_slice, Array.make, inbox.FATAL, bs_size, List.length_cons,
      List.length_nil]
    rfl

end TlsClient.DualP

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP

variable {P V H K E D Pk : Type}

theorem rep_dual {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {w : handshake.WaitServerHello P H K E D} {h : Tls.Spec.Hello}
    (hr : HelloRep inst Abs env w h) : HelloRepG true inst Abs env w h :=
  ⟨hr.bounds, hr.offer, hr.shares, hr.prior, fun ch sa hp => Or.inr (hr.first ch sa hp)⟩

/-- What `retry` leaves: the TLS 1.3 client in its second `WAIT_SH`, before any more of the
server's octets, or `fail`'s phase on a refusal of `RetriedOut`'s. -/
def RetryOut (inst : provider.Provider P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (hl : versions.dual.Hello P H K E D)
    (hD : Tls.Spec.Hello) : versions.dual.Phase P H K E D → Prop
  | .Tls13 c => ∃ fresh hV2 hD2 ch2,
      Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs hl.inbox.hs.val) = .ok (.waitSh hD2, [bs ch2]) ∧
      HelloSim hV2 hD2 ∧ ch2.length ≤ 2 ^ 14 ∧
      bs c.io.out.val = bs hl.out.val ++ ccsRecord false ++ Tls.Spec.encodeRecord 22 0x0303 (bs ch2) ∧
      DrivenG true inst Abs env cfg hV2 hl.inbox.ccs.val c (startOf hV2) ByteArray.empty ByteArray.empty
  | .Failed e out' => ((∃ a, errAlert e = some a ∧
        ((∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs hl.inbox.hs.val) = .error a) ∨
          MsgAlt cfg (.waitSh hD) (bs hl.inbox.hs.val) a)) ∨
        RetryWhy inst env.p cfg hD (bs hl.inbox.hs.val) hl.out.val.length e) ∧
      ∃ o, FailOut e (bs hl.out.val ++ o) out'
  | _ => False

theorem retry_spec {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} (henv : EnvOk env) {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw inst env.p Abs) (glaw : GenLaw inst env.p) (cfg : Tls.Spec.ClientConfig Pk)
    {hl : versions.dual.Hello P H K E D} {hV hD : Tls.Spec.Hello} (hc : HelloCore inst Abs env hl hV hD)
    (hw : Whole hl.inbox.hs.val) (h65 : hl.inbox.hs.val.length ≤ 4 + 65535)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs hl.inbox.hs.val) = true)
    (hout : hl.out.val.length ≤ outCap) (hccs : hl.inbox.ccs.val ≤ 2) :
    versions.dual.retry inst vinst env hl ⦃ ph => RetryOut inst Abs env cfg hl hD ph ⦄ := by
  unfold versions.dual.retry
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]
  apply WP.spec_bind (retried_spec (vinst := vinst) (hl := { hl with out := _ }) henv hlaw glaw cfg hc
    hw h65 hhrr hl.out hout)
  rintro ⟨r, out1⟩ hr
  unfold RetriedOut at hr
  cases r with
  | Ok st =>
    obtain ⟨fresh, hV2, hD2, w', ch2, hstep, rfl, hrep, hsim, h14, hlen, hob⟩ := hr
    dsimp only at hlen hob
    step with conn_spec inst { out := out1, ccs := true, ccs_received := hl.inbox.ccs } _ hlen as ⟨c, hcd⟩
    subst hcd
    exact ⟨fresh, hV2, hD2, ch2, hstep, hsim, h14, hob, fresh_driven cfg (rep_dual hrep) out1 hlen true _ hccs⟩
  | Err e =>
    obtain ⟨hlen, ⟨o, ho⟩, hwhy⟩ := hr
    dsimp only at hlen ho
    apply WP.spec_mono (fail_d_spec inst out1 hlen e)
    rintro ph ⟨out', rfl, hf⟩
    exact ⟨hwhy, o, by rw [← ho]; exact hf⟩

open TlsClient.InboxP in
/-- A record whose header the 1.3 client refuses ends the handshake octets before any message is
whole. -/
theorem header_none {W hs0 r : List Std.U8} (hp : Plain W hs0) (hpart : Tls.Spec.IsPartial (bs hs0))
    (h5 : 5 ≤ r.length) (ht : ¬ (typeOk (recType r) ∧ recLen r ≤ 2 ^ 14)) :
    Tls.Spec.Dual.firstMessage (bs (W ++ r)) = none := by
  apply first_none (hs := hs0) _ hpart
  rw [bs_size, ho_bs]
  obtain ⟨m, hm, he⟩ := hoL_plain hp r (W ++ r).length (by simp)
  rw [he]
  have : hoL m r = [] := by
    cases m with
    | zero => rfl
    | succ m =>
      unfold hoL
      rw [if_neg]
      intro hc
      apply ht
      refine ⟨?_, hc.2.2.1⟩
      unfold typeOk
      omega
  rw [this, List.append_nil]

/-- What the TLS 1.3 client leaves after the octets `rx` from its first `WAIT_SH`: the
specification's client after all of them, or a refusal of a prefix. -/
def Tls13Out (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (hV : Tls.Spec.Hello)
    (out0 : ByteArray) (rx : List Std.U8) (c1 : connection.Connection P H K E D) : Prop :=
  ((∃ c', DrivenG true inst Abs env cfg hV 0 c1 c' (bs rx) ByteArray.empty) ∧
      ∃ o, bs c1.io.out.val = out0 ++ o) ∨
    ∃ e, c1.phase = .Failed e ∧ ∃ n, n ≤ rx.length ∧
      FailedG true inst vinst env cfg hV 0 (bs (rx.take n)) out0 c1.io e

open TlsClient.InboxP in
theorem decide13_spec {inst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {cfg : Tls.Spec.ClientConfig Pk} (law : Laws inst.providerProviderInst vinst Abs env cfg)
    {hl : versions.dual.Hello P H K E D} {hV hD : Tls.Spec.Hello}
    (hc : HelloCore inst.providerProviderInst Abs env hl hV hD)
    (hout : HelloOut hl)
    {W hs0 r : List Std.U8} (hp : Plain W hs0) (hpre : Pre cfg hV W hs0)
    (hrx : hl.inbox.rx.val = W ++ r) {v : inbox.Version} (hwhy : DecideWhy W hs0 r hl.inbox v)
    (hv : v = .Tls13) :
    versions.dual.decide inst vinst env hl .Tls13 ⦃ ph => ∃ c1, ph = .Tls13 c1 ∧
      Tls13Out inst.providerProviderInst vinst Abs env cfg hV (bs hl.out.val) hl.inbox.rx.val c1 ⦄ := by
  have hret : hV.retry = none := hc.rep.prior.1
  have hcap : hl.out.val.length ≤ outCap := hello_cap hout hc.short
  unfold versions.dual.decide
  dsimp only
  simp only [handshake.resume.first, bind_ok]
  step with conn_spec _ { out := hl.out, ccs := false, ccs_received := 0#usize } _ hcap as ⟨c, hcd⟩
  subst hcd
  have hdr := fresh_driven cfg hc.rep hl.out hcap false 0#usize (by simp)
  apply WP.spec_bind (input_spec law _ hdr (alloc.vec.Vec.deref hl.inbox.rx))
  rintro ⟨r1, c1⟩ hy
  try simp only [uncurry_apply_pair]
  try simp only [WP.spec_ok]
  refine ⟨c1, rfl, ?_⟩
  have hdv : (alloc.vec.Vec.deref hl.inbox.rx).val = hl.inbox.rx.val := SessionP.deref_val _
  dsimp only at hy
  rw [hdv] at hy
  cases r1 with
  | Err e =>
    obtain ⟨hph, n, hn, hf⟩ := hy
    rw [ByteArray.empty_append] at hf
    exact Or.inr ⟨e, hph, n, hn, hf⟩
  | Ok n =>
  obtain ⟨hn, hor, ⟨c', hd⟩, o, ho⟩ := hy
  rw [ByteArray.empty_append] at hd
  have hfull : n.val = hl.inbox.rx.val.length := by
    rcases hor with h | hne
    · exact h
    exfalso
    rcases hd.run with ⟨hpa, -⟩ | ⟨hcnt0, data, hrec, hlt, hle, hdata⟩
    · exact hne hpa
    have hrun := hcnt0.run
    have hsz : 0 < data.size := by
      rw [hdata, bs_size, List.length_drop, List.length_take]
      omega
    have hy : ∃ y, bs hl.inbox.rx.val = bs (hl.inbox.rx.val.take n.val) ++ y :=
      ⟨bs (hl.inbox.rx.val.drop n.val), by rw [← bs_append, List.take_append_drop]⟩
    have hempty : c'.received = ByteArray.empty := by
      cases hwhy with
      | peek hr ht hl' _ _ _ _ _ _ _ =>
        have hP : PlainL hl.inbox.rx.val := by
          rw [hrx]; exact (plainL_of hp).snoc hr (Or.inl ht) hl'
        exact (plain_run hrun _ hP hy).2.1
      | ccs hr ht hl' _ _ =>
        have hP : PlainL hl.inbox.rx.val := by
          rw [hrx]; exact (plainL_of hp).snoc hr (Or.inr (Or.inl ht)) hl'
        exact (plain_run hrun _ hP hy).2.1
      | long hr ht hl' _ _ =>
        have hP : PlainL hl.inbox.rx.val := by
          rw [hrx]; exact (plainL_of hp).snoc hr (Or.inl ht) hl'
        exact (plain_run hrun _ hP hy).2.1
      | header h5 _ ht =>
        rcases SessionP.run_received hrun with h0 | ⟨e, he⟩
        · exact h0
        exfalso
        rcases left_first hret hrun with ⟨h', hs, -⟩ | ⟨m, hm⟩
        · rw [hs] at he; cases he
        · obtain ⟨y, hy⟩ := hy
          have := first_ext (y := y) hm
          rw [← hy, hrx, header_none hp hpre.1 h5 ht] at this
          cases this
    rw [hempty, ByteArray.empty_append] at hrec
    rw [← hrec] at hsz
    simp at hsz
  rw [hfull, List.take_length] at hd
  exact Or.inl ⟨⟨c', hd⟩, o, ho⟩

open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

theorem new12_spec (inst : provider.Provider P H K E D) (out ch : alloc.vec.Vec Std.U8)
    (offer : tls12.handshake.Offer12) (hout : out.val.length ≤ outCap) :
    tls12.connection.Connection12.new inst out ch offer ⦃ x => x =
      { phase := .Live (.WaitServerHello ch), offer, out, read := none, write := none,
        pending_read := none, rx := alloc.vec.Vec.new Std.U8, plain_at := 0#usize,
        plain_end := 0#usize, hs := alloc.vec.Vec.new Std.U8, empty_records := 0#usize,
        peer_closed := false } ⦄ := by
  unfold tls12.connection.Connection12.new
  step with out_capacity12_spec as ⟨c, hc⟩
  have : (alloc.vec.Vec.len out) ≤ c := by
    have h1 : (alloc.vec.Vec.len out).val = out.val.length := by simp [alloc.vec.Vec.len]
    scalar_tac
  simp [massert, this]

/-- A TLS 1.2 connection that starts in its first state is the specification's before any
octets. -/
theorem fresh12_driven {I : provider.RecordKey K} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {alpn : Slice (Slice Std.U8)} {cfg : Tls.Spec.Tls12.Config12 Pk} {offer : tls12.handshake.Offer12}
    (hcfg : CfgRep12 cfg alpn offer) {ch out : alloc.vec.Vec Std.U8}
    (hch : bs ch.val = cfg.clientHello) (hchl : ch.val.length < 2 ^ 20)
    (hout : out.val.length ≤ outCap) :
    let x : tls12.connection.Connection12 P H K E D :=
      { phase := .Live (.WaitServerHello ch), offer, out, read := none, write := none,
        pending_read := none, rx := alloc.vec.Vec.new Std.U8, plain_at := 0#usize,
        plain_end := 0#usize, hs := alloc.vec.Vec.new Std.U8, empty_records := 0#usize,
        peer_closed := false }
    Driven12 I Abs alpn cfg (outs x) [] x Tls.Spec.Tls12.Conn12.start ByteArray.empty
      ByteArray.empty := by
  intro x
  refine ⟨⟨⟨_, rfl, hch, hchl⟩, hcfg, hout, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩,
    ⟨[], rfl, .nil _⟩, Or.inl ⟨rfl, Or.inl ?_, ?_, rfl, _, Counted12.start, ?_⟩⟩
  · intro w h; cases h
  · trivial
  · intro acc f t h; cases h
  · show (none : Option (tls12.record.Protection12 K)) = none; rfl
  · show ByteArray.empty = bs []; rw [bs_nil]
  · exact Or.inl (by show (0 : Nat) < 4; decide)
  · show (alloc.vec.Vec.new Std.U8).val.length < 4 + 65535; simp
  · show (0#usize : Std.Usize).val ≤ 32; simp
  · show (alloc.vec.Vec.new Std.U8).val.length < 5; simp
  · intro h; cases h
  · show ByteArray.empty = ByteArray.empty ++ bs (alloc.vec.Vec.new Std.U8).val; simp [bs_nil]

/-- What the TLS 1.2 client leaves after the octets `rx` from its first state: the
specification's client after all of them, or a refusal of a prefix. -/
def Tls12Out (F : error.Error → Prop) (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Tls.Spec.Tls12.Config12 Pk) (o0 : Outs K) (rx : List Std.U8)
    (c1 : tls12.connection.Connection12 P H K E D) : Prop :=
  (∃ c', Driven12 I Abs alpn cfg o0 [] c1 c' (bs rx) ByteArray.empty) ∨
    ∃ e, c1.phase = .Failed e ∧ ∃ n, ∃ x1 : tls12.connection.Connection12 P H K E D,
      n ≤ rx.length ∧ Failing12 F I cfg [] o0.1.val.length (bs (rx.take n)) x1 e ∧
      (error.Error.alert e = ok none → c1 = { x1 with phase := .Failed e }) ∧
      (∀ d, error.Error.alert e = ok (some d) → ∃ code, error.AlertDescription.code d = ok code ∧
        AlertQueued I x1 { c1 with phase := x1.phase } tls12.connection.FATAL code)

open TlsClient.InboxP in
theorem decide12_spec {inst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    {hl : versions.dual.Hello P H K E D}
    (law : Laws12 inst vinst env Abs (cfg12Of auth env.config.alpn hl.offer_12 hl.first.val) rel)
    {hV hD : Tls.Spec.Hello} (hc : HelloCore inst.providerProviderInst Abs env hl hV hD)
    (hout : HelloOut hl)
    {cfg : Tls.Spec.ClientConfig Pk}
    {W hs0 r : List Std.U8} (hp : Plain W hs0) (hpre : Pre cfg hV W hs0)
    (hrx : hl.inbox.rx.val = W ++ r) {v : inbox.Version} (hwhy : DecideWhy W hs0 r hl.inbox v)
    (hv : v = .Tls12) :
    versions.dual.decide inst vinst env hl .Tls12 ⦃ ph => ∃ c1, ph = .Tls12 c1 ∧
      Tls12Out (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst
        Abs env.config.alpn (cfg12Of auth env.config.alpn hl.offer_12 hl.first.val) (hl.out, none, none)
        hl.inbox.rx.val c1 ⦄ := by
  have hcap : hl.out.val.length ≤ outCap := hello_cap hout hc.short
  obtain ⟨hrw, hrl⟩ : WholeRec r ∧ True := by
    cases hwhy with
    | peek hr _ _ _ _ _ _ _ _ _ => exact ⟨hr, trivial⟩
    | header => cases hv
    | ccs => cases hv
    | long => cases hv
  have hcfg : CfgRep12 (cfg12Of auth env.config.alpn hl.offer_12 hl.first.val) env.config.alpn
      hl.offer_12 :=
    ⟨rfl, rfl, rfl, rfl, hc.offer12.1, hc.offer12.2.1⟩
  unfold versions.dual.decide
  dsimp only
  step with new12_spec inst.providerProviderInst hl.out hl.first hl.offer_12 hcap as ⟨x0, hx0⟩
  subst hx0
  have hdr := fresh12_driven (P := P) (H := H) (D := D) (E := E)
    (I := inst.providerProviderInst.RecordKeyInst) (Abs := Abs) hcfg (ch := hl.first) rfl
    (by have := hc.short; omega) hcap
  apply WP.spec_bind (input12_spec law _ hdr (alloc.vec.Vec.deref hl.inbox.rx))
  rintro ⟨r1, c1⟩ hy
  try simp only [uncurry_apply_pair]
  try simp only [WP.spec_ok]
  refine ⟨c1, rfl, ?_⟩
  have hdv : (alloc.vec.Vec.deref hl.inbox.rx).val = hl.inbox.rx.val := SessionP.deref_val _
  dsimp only at hy
  rw [hdv] at hy
  cases r1 with
  | Err e =>
    obtain ⟨hph, n, x1, hn, hf, h1, h2⟩ := hy
    rw [ByteArray.empty_append] at hf
    exact Or.inr ⟨e, hph, n, x1, hn, hf, h1, h2⟩
  | Ok n =>
  obtain ⟨hn, hor, c', hd⟩ := hy
  rw [ByteArray.empty_append] at hd
  have hfull : n.val = hl.inbox.rx.val.length := by
    rcases hor with h | hne
    · exact h
    exfalso
    rcases hd.run with ⟨hpa, -⟩ | ⟨hcnt, data, hrec, hlt, hle, hdata⟩
    · exact hne hpa
    have hsz : 0 < data.size := by
      rw [hdata, bs_size, List.length_drop, List.length_take]
      omega
    have hy : bs (W ++ r) = bs (hl.inbox.rx.val.take n.val) ++ bs (hl.inbox.rx.val.drop n.val) := by
      rw [← bs_append, List.take_append_drop, hrx]
    have hempty := (plain_run12 hcnt.run hpre.1 hrw _ (plainC_of hp) hy).1
    rw [hempty, ByteArray.empty_append] at hrec
    rw [← hrec] at hsz
    simp at hsz
  rw [hfull, List.take_length] at hd
  exact Or.inl ⟨c', hd⟩

end TlsClient.DualP
