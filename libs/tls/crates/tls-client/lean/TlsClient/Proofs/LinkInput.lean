import TlsClient.Proofs.LinkRetried

/-!
# `link::hello_input`

Before the inbox chooses a version, the link client keeps the first hello; once it chooses, the
chosen version's client reads the octets. `LinkInv` is the link client's state after the server's
octets: at the hello, what `link::start` left; after it, `PhaseInvX L13`'s phases.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P

variable {P V H K E D Pk : Type}

/-- The link client's state as the dual client's phase, once the hello is over. -/
def toPhase : link.Link P H K E D → versions.dual.Phase P H K E D
  | .Hello _ => .Closed (alloc.vec.Vec.new Std.U8)
  | .Tls13 c => .Tls13 c
  | .Tls12 c => .Tls12 c
  | .Failed e out => .Failed e out
  | .Closed out => .Closed out

theorem failure_eq (pinst : prf.PrfProvider P H K E D) (l : link.Link P H K E D) :
    link.failure pinst l = versions.dual.failure pinst.providerProviderInst (toPhase l) := by
  cases l <;> rfl

/-- The 1.2 configuration of the offer that `decide` makes for TLS 1.2. -/
def Cfg12At (auth : Tls.Spec.Authentication Pk) (alpn : Slice (Slice Std.U8))
    (h : link.Hello P H K E D) (cfg12 : Tls.Spec.Tls12.Config12 Pk) : Prop :=
  ∃ o0, tls12.handshake.Offer12.new h.random (Array.to_slice link.hello.SUITES_12)
      (Array.to_slice link.hello.GROUPS) .Link = ok o0 ∧
    cfg12 = cfg12Of auth alpn { o0 with server_name := true, status_request := true } h.first.val

/-- The link client after the server's octets `seen`, of which the caller has read the
application data `dlv`. -/
def LinkInv (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (cfg12 : Tls.Spec.Tls12.Config12 Pk)
    (auth : Tls.Spec.Authentication Pk) (nm : List Std.U8) (hV hD : Tls.Spec.Hello)
    (seen : List Std.U8) (dlv : ByteArray) : link.Link P H K E D → Prop
  | .Hello h => LinkCore pinst.providerProviderInst h nm hV hD ∧ LinkOut h ∧
      Cfg12At auth env.config.alpn h cfg12 ∧ h.inbox.rx.val = seen ∧
      dlv = ByteArray.empty ∧
      (∃ a, Undecided cfg hV h.inbox a) ∧ ∃ a, Undecided cfg hD h.inbox a
  | l => PhaseInvX L13 pinst vinst Abs env cfg cfg12 auth hV hD seen dlv (toPhase l)

theorem link_core_inbox {inst : provider.Provider P H K E D} {h : link.Hello P H K E D}
    {nm : List Std.U8} {hV hD : Tls.Spec.Hello}
    (hc : LinkCore inst h nm hV hD) (i : inbox.Inbox) :
    LinkCore inst { h with inbox := i } nm hV hD := by
  obtain ⟨⟨lh, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hb, hb'⟩, h2, h3, h4, h5, h6, h7⟩ := hc
  exact ⟨⟨lh, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hb, hb'⟩, h2, h3, h4, h5, h6, h7⟩

/-- `link::hello_input`: the inbox takes the octets; when it chooses, the chosen version's client
reads them. -/
theorem hello_input_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {n : Slice Std.U8} (hsn : env.server = .Dns n)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {cfg : Tls.Spec.ClientConfig Pk} {cfg12 : Tls.Spec.Tls12.Config12 Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (law : Laws pinst.providerProviderInst vinst Abs env cfg)
    (law12 : ∀ o f, Laws12 pinst vinst env Abs (cfg12Of auth env.config.alpn o f) rel)
    {hV hD : Tls.Spec.Hello}
    {h : link.Hello P H K E D} {seen : List Std.U8}
    (hi : LinkInv pinst vinst Abs env cfg cfg12 auth n.val hV hD seen ByteArray.empty (.Hello h))
    (data : Slice Std.U8) :
    link.hello_input pinst vinst env h data ⦃ y => y.2.val ≤ data.val.length ∧
      ((∃ h', y.1 = .Hello h') → y.2.val = data.val.length) ∧
      LinkInv pinst vinst Abs env cfg cfg12 auth n.val hV hD (seen ++ data.val.take y.2.val)
        ByteArray.empty y.1 ⦄ := by
  obtain ⟨hc, hout, ⟨o0, hn0, hcfg⟩, hrx, -, ⟨aV, huV⟩, ⟨aD, huD⟩⟩ := hi
  have hcap := link_cap hout hc.short
  have tV := take_spec cfg hV h.inbox huV data
  have tD := take_spec cfg hD h.inbox huD data
  unfold link.hello_input
  rw [show ecc_field.dit.dit_state.holds = ok true from (law12 o0 []).dit]
  simp only [bind_ok, massert, if_true]
  apply WP.spec_bind (EncodeP.spec_and tV tD)
  rintro ⟨⟨taken, used⟩, i⟩ ⟨tV, tD⟩
  simp only [uncurry_apply_pair]
  unfold TakeOut at tV tD
  dsimp only at tV tD
  rw [hrx] at tV tD
  have hc' := link_core_inbox hc i
  cases taken with
  | More =>
    obtain ⟨hu, hrx', aV', huV'⟩ := tV
    obtain ⟨-, -, aD', huD'⟩ := tD
    simp only [WP.spec_ok]
    refine ⟨by omega, fun _ => hu, hc', hout, ⟨o0, hn0, hcfg⟩, ?_, rfl, ⟨aV', huV'⟩, ⟨aD', huD'⟩⟩
    rw [hrx', hu, List.take_length]
  | Fail e =>
    obtain ⟨hu, -⟩ := tV
    obtain ⟨-, hwD⟩ := tD
    dsimp only
    apply WP.spec_bind (link_fail_spec pinst h.out hcap e)
    rintro l ⟨out', rfl, hf⟩
    simp only [WP.spec_ok]
    refine ⟨hu, ?_, 0, Or.inl hwD, _, _, Nat.zero_le _, hf, left_self _⟩
    rintro ⟨_, h⟩
    cases h
  | Decide v =>
    obtain ⟨hu, hrx', W, hs0, r, hp, hpre, hrw, hwhy, -⟩ := tV
    obtain ⟨-, -, WD, hsD, rD, hpD, hpreD, hrwD, hwhyD, kD, hkD, hkD'⟩ := tD
    have hseen : seen ++ data.val.take used.val = i.rx.val := hrx'.symm
    dsimp only
    cases v with
    | Retry =>
      have key : ∀ v, DecideWhy WD hsD rD i v → v = .Retry → WholeRec rD ∧ recType rD = 22 ∧
          recLen rD ≤ 2 ^ 14 ∧ i.hs.val = hsD ++ rD.drop 5 ∧ SessionP.Whole i.hs.val ∧
          i.hs.val.length ≤ 4 + 65535 ∧ Tls.Spec.isHelloRetryRequest (bs i.hs.val) = true ∧
          i.hs.val[0]!.val = 2 ∧ i.ccs.val ≤ 2 := by
        intro v hw hv
        cases hw with
        | @peek k hr ht hl hh hk4 hk hkm hw hc hre =>
          have hk' : k = i.hs.val.length := hre hv
          have htk : i.hs.val.take k = i.hs.val := by rw [hk', List.take_length]
          rw [htk] at hw hv
          have h4 : 4 ≤ i.hs.val.length := by omega
          exact ⟨hr, ht, hl, hh, hw, by omega, (decide_retry _ h4).1 hv, retry_first h4 hv, hc⟩
        | header => cases hv
        | ccs => cases hv
        | long => cases hv
      obtain ⟨hr, ht, hl, hhs, hW, h65, hhrr, h2t, hccs⟩ := key _ hwhyD rfl
      apply WP.spec_bind (link_retry_spec (vinst := vinst) hsn law.hash law.gen cfg hc' hW h65 hhrr
        hcap hccs)
      rintro l hl'
      simp only [WP.spec_ok]
      refine ⟨hu, ?_, ?_⟩
      · rintro ⟨h', rfl⟩
        exact hl'.elim
      rw [hseen]
      obtain ⟨seq, hrunW⟩ := hpreD.2
      cases l
      case Tls13 c =>
        obtain ⟨fresh, hV2, hD2, ch2, hstep, hsim, -, -, hdrv⟩ := hl'
        dsimp only at hstep
        rw [hhs] at hstep
        have hrun := hrr_run hrunW hr ht hl (by rw [← hhs]; exact hW) (by rw [← hhs]; exact h2t) hstep
        have hfm : Tls.Spec.Dual.firstMessage (bs i.rx.val) = some (bs i.hs.val) := by
          have := first_message_at (msg := []) hpD hr ht hl (k := (hsD ++ rD.drop 5).length) le_rfl
            (by rw [List.take_length, ← hhs]; exact hW) []
          rw [List.take_length, ← hhs, List.append_nil] at this
          rw [hrwD]
          exact this
        refine ⟨i.rx.val, [], hV2, i.ccs.val, by simp, Or.inr ⟨hD2, by rw [hrwD]; exact hrun, hsim,
          hrr_some hstep, bs i.hs.val, hfm, hhrr⟩, ?_, fun h0 => ?_, Or.inl ⟨startOf hV2, ?_⟩⟩
        · rw [hrwD, hkD' ht]
          have := hkD.snoc hr
          rwa [if_neg (by rw [ht]; decide)] at this
        · exfalso
          rw [hrwD] at h0
          have hl0 := congrArg List.length h0
          have := hr.1
          simp only [List.length_append, List.length_nil] at hl0
          omega
        · rw [bs_nil]
          exact hdrv
      case Failed e out' =>
        obtain ⟨hwhy', o, hfo⟩ := hl'
        dsimp only at hwhy'
        rw [hhs] at hwhy'
        exact ⟨_, Or.inr ⟨WD, hsD, rD, seq, hrwD, hpD, hrunW, hr, ht, hl, by rw [← hhs]; exact hW,
          by rw [← hhs]; exact hhrr, hwhy'⟩, _, _, by simp only [ByteArray.size_append, bs_size]; omega,
          hfo, left_self _⟩
      all_goals exact hl'.elim
    | Tls13 =>
      apply WP.spec_bind (link_decide13_spec (vinst := vinst) law (h := { h with inbox := i }) hc' hout
        hp hpre hrw hwhy rfl)
      rintro l ⟨c1, rfl, hc1⟩
      simp only [WP.spec_ok]
      refine ⟨hu, ?_, ?_⟩
      · rintro ⟨_, h⟩
        cases h
      rw [hseen]
      refine ⟨[], i.rx.val, hV, 0, by simp, Or.inl ⟨rfl, rfl⟩, .nil, fun _ => ⟨W ++ r, [], by
        rw [hrw, List.append_nil], ?_⟩, ?_⟩
      · rcases why13 hp hpre hwhy rfl with hf | hf
        · exact Or.inl hf
        · exact Or.inr ⟨W, hs0, r, i, rfl, hp, hpre, hf⟩
      · rcases hc1 with ⟨hd, -⟩ | ⟨e, he, n, hn, hf⟩
        · exact Or.inl hd
        · exact Or.inr ⟨e, he, n, hn, _, _, hf, left_self _⟩
    | Tls12 =>
      have key : ∀ v, DecideWhy W hs0 r i v → v = .Tls12 → WholeRec r ∧
          ∀ y : List Std.U8, Tls.Spec.Dual.chooses12 (bs (W ++ r ++ y)) = true := by
        intro v hw hv
        cases hw with
        | @peek k hr ht hl hh hk4 hk hkm hw hc hre =>
          rw [hh] at hk hw hv
          have h4 : 4 ≤ ((hs0 ++ r.drop 5).take k).length := by rw [List.length_take]; omega
          refine ⟨hr, fun y => ?_⟩
          unfold Tls.Spec.Dual.chooses12
          rw [first_message_at (msg := []) hp hr ht hl hk hw y]
          exact (decide_tls12 _ h4).1 hv
        | header => cases hv
        | ccs => cases hv
        | long => cases hv
      obtain ⟨hr, hfix⟩ := key _ hwhy rfl
      apply WP.spec_bind (link_decide12_spec (vinst := vinst) (rel := rel) (auth := auth)
        (h := { h with inbox := i }) law12 hc' hout hp hpre hrw hwhy rfl)
      rintro l ⟨c1, o1, rfl, hn1, -, hc1⟩
      have ho1 : o1 = o0 := by rw [hn0] at hn1; simp only [Result.ok.injEq] at hn1; exact hn1.symm
      subst ho1
      rw [← hcfg] at hc1
      simp only [WP.spec_ok]
      refine ⟨hu, ?_, ?_⟩
      · rintro ⟨_, h⟩
        cases h
      rw [hseen]
      refine ⟨W ++ r, [], W, hs0, r, by rw [hrw, List.append_nil], rfl, hp, hpre.1, hr, hfix,
        (h.out, none, none), [], ?_⟩
      rcases hc1 with ⟨c', hd⟩ | ⟨e, he, n, x1, hn, hf, -, -⟩
      · exact Or.inl ⟨c', hd⟩
      · exact Or.inr ⟨e, he, n, hn, x1, hf⟩

end TlsClient.LinkP
