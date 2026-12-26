import TlsClient.Proofs.DualFix

/-!
# The dual client's phases

`PhaseInv` relates each phase of `versions::dual::Core` to the specification, after the server's
octets `seen` that the phase has taken:

- `Hello`: the inbox holds `seen`, undecided for the TLS 1.3 client at both hellos;
- `Tls13`: the TLS 1.3 client at the 1.3 view of the first hello after `seen`, or at the second
  hello after the HelloRetryRequest's octets and the rest of `seen`;
- `Tls12`: the TLS 1.2 client after `seen`, whose first message chooses TLS 1.2;
- `Failed`: the inbox's refusal, or the refusal of the HelloRetryRequest.

`advance_spec` proves that `versions::dual::advance` keeps it.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP
open TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- Where the TLS 1.3 client's octets start: at the first hello (`pre` empty), or at the second
after `pre`, octets whose first message is a HelloRetryRequest that the specification's client at
the dual hello reads to its second `WAIT_SH`. -/
def Ctx13X (X : Nat → Prop) (cfg : Tls.Spec.ClientConfig Pk) (hV hD : Tls.Spec.Hello) (pre : List Std.U8)
    (h2 : Tls.Spec.Hello) : Prop :=
  (pre = [] ∧ h2 = hV) ∨
    ∃ hD2, Tls.Spec.Run cfg hD (bs pre) (startConn hD2) ∧ HelloSimX X h2 hD2 ∧
      hD2.retry.isSome = true ∧ ∃ m, Tls.Spec.Dual.firstMessage (bs pre) = some m ∧
        Tls.Spec.isHelloRetryRequest m = true

abbrev Ctx13 {Pk : Type} := @Ctx13X Pk D12

/-- How the inbox chose TLS 1.3 at the first hello: the octets `L` fix the version, or a rule
that `AltWhy13` names chose. -/
def Chose13 (cfg : Tls.Spec.ClientConfig Pk) (hV : Tls.Spec.Hello) (L : List Std.U8) : Prop :=
  Fixed13 cfg hV L ∨ ∃ W hs0 r x, L = W ++ r ∧ Plain W hs0 ∧ Pre cfg hV W hs0 ∧ AltWhy13 W hs0 r x

/-- The refusal of a phase that failed before a version's client ran: the inbox's (`FailWhy`), or
the HelloRetryRequest's. -/
def FailInvX (X : Nat → Prop) (inst : provider.Provider P H K E D) (p : P) (cfg : Tls.Spec.ClientConfig Pk)
    (hD : Tls.Spec.Hello) (seen : List Std.U8) (w : Nat) (e : error.Error) : Prop :=
  FailWhy cfg hD seen e ∨
    ∃ W hs0 r seq, seen = W ++ r ∧ Plain W hs0 ∧ Tls.Spec.Run cfg hD (bs W) (preConn hD seq hs0) ∧
      WholeRec r ∧
      recType r = 22 ∧ recLen r ≤ 2 ^ 14 ∧ SessionP.Whole (hs0 ++ r.drop 5) ∧
      Tls.Spec.isHelloRetryRequest (bs (hs0 ++ r.drop 5)) = true ∧
      ((∃ a, errAlert e = some a ∧
        ((∀ fresh, Tls.Spec.clientStep cfg fresh (.waitSh hD) (bs (hs0 ++ r.drop 5)) = .error a) ∨
          MsgAltX X cfg (.waitSh hD) (bs (hs0 ++ r.drop 5)) a)) ∨
        RetryWhy inst p cfg hD (bs (hs0 ++ r.drop 5)) w e)

abbrev FailInv {P H K E D Pk : Type} := @FailInvX P H K E D Pk D12

/-- `out` is what is left of the queued octets `q` once the caller has taken some from the
front. -/
def Left (out q : alloc.vec.Vec Std.U8) : Prop := ∃ pre, pre ++ bs out.val = bs q.val

theorem left_self (q : alloc.vec.Vec Std.U8) : Left q q := ⟨ByteArray.empty, ByteArray.empty_append⟩

/-- The dual client's phase after the server's octets `seen`, of which the caller has read the
application data `dlv`. -/
def PhaseInvX (X : Nat → Prop) (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (cfg12 : Tls.Spec.Tls12.Config12 Pk)
    (auth : Tls.Spec.Authentication Pk) (hV hD : Tls.Spec.Hello) (seen : List Std.U8)
    (dlv : ByteArray) : versions.dual.Phase P H K E D → Prop
  | .Hello hl => HelloCore pinst.providerProviderInst Abs env hl hV hD ∧
      HelloOut hl ∧
      cfg12 = cfg12Of auth env.config.alpn hl.offer_12 hl.first.val ∧ hl.inbox.rx.val = seen ∧
      dlv = ByteArray.empty ∧
      (∃ a, Undecided cfg hV hl.inbox a) ∧ ∃ a, Undecided cfg hD hl.inbox a
  | .Tls13 c => ∃ pre post h2 k0, seen = pre ++ post ∧ Ctx13X X cfg hV hD pre h2 ∧
      CcsCount pre k0 ∧ (pre = [] → ∃ L z, seen = L ++ z ∧ Chose13 cfg hV L) ∧
      ((∃ c', DrivenG true pinst.providerProviderInst Abs env cfg h2 k0 c c' (bs post) dlv) ∨
        ∃ e, c.phase = .Failed e ∧ ∃ n ≤ post.length, ∃ out0 io,
          FailedG true pinst.providerProviderInst vinst env cfg h2 k0 (bs (post.take n)) out0 io e ∧
          Left c.io.out io.out)
  | .Tls12 c => ∃ L z W hs0 r, seen = L ++ z ∧ L = W ++ r ∧ Plain W hs0 ∧
      Tls.Spec.IsPartial (bs hs0) ∧ WholeRec r ∧
      (∀ y : List Std.U8, Tls.Spec.Dual.chooses12 (bs (L ++ y)) = true) ∧
      ∃ (o0 : Outs K) (l0 : List Tls.Spec.Tls12.Sent12),
      ((∃ c', Driven12 pinst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg12 o0 l0 c c'
          (bs seen) dlv) ∨
        ∃ e, c.phase = .Failed e ∧ ∃ n ≤ seen.length, ∃ x1 : tls12.connection.Connection12 P H K E D,
          Failing12 (Ske12P.Why12 pinst.providerProviderInst vinst env)
            pinst.providerProviderInst.RecordKeyInst cfg12 l0 o0.1.val.length (bs (seen.take n)) x1 e)
  | .Failed e out => ∃ w, FailInvX X pinst.providerProviderInst env.p cfg hD seen w e ∧
      ∃ before out', w ≤ before.size ∧ FailOut e before out' ∧ Left out out'
  | .Closed _ => False

abbrev PhaseInv {P V H K E D Pk : Type} := @PhaseInvX P V H K E D Pk D12

theorem retry_first {l : List Std.U8} (h4 : 4 ≤ l.length) (hd : decideOf (bs l) = .Retry) :
    l[0]!.val = 2 := by
  unfold decideOf at hd
  rw [type_bs l h4] at hd
  split_ifs at hd with h0
  · exact h0

theorem hl_cap {hl : versions.dual.Hello P H K E D} (hout : HelloOut hl)
    (hs : hl.first.val.length ≤ 2 ^ 14) : hl.out.val.length ≤ outCap :=
  hello_cap hout hs

theorem core_inbox {inst : provider.Provider P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {env : handshake.Env P V} {hl : versions.dual.Hello P H K E D} {hV hD : Tls.Spec.Hello}
    (hc : HelloCore inst Abs env hl hV hD) (i : inbox.Inbox) :
    HelloCore inst Abs env { hl with inbox := i } hV hD := by
  cases hc
  constructor <;> assumption

/-- `versions::dual::advance`: the inbox takes the octets; when it chooses, the chosen version's
client reads them. -/
theorem advance_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {cfg : Tls.Spec.ClientConfig Pk} {cfg12 : Tls.Spec.Tls12.Config12 Pk}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (law : Laws pinst.providerProviderInst vinst Abs env cfg)
    (law12 : Laws12 pinst vinst env Abs cfg12 rel) {hV hD : Tls.Spec.Hello}
    {hl : versions.dual.Hello P H K E D} {seen : List Std.U8}
    (hi : PhaseInv pinst vinst Abs env cfg cfg12 auth hV hD seen ByteArray.empty (.Hello hl))
    (data : Slice Std.U8) :
    versions.dual.advance pinst vinst env hl data ⦃ y => y.2.val ≤ data.val.length ∧
      ((∃ h', y.1 = .Hello h') → y.2.val = data.val.length) ∧ PhaseInv pinst vinst Abs env cfg cfg12 auth hV hD (seen ++ data.val.take y.2.val) ByteArray.empty
        y.1 ⦄ := by
  obtain ⟨hc, hout, hcfg, hrx, -, ⟨aV, huV⟩, ⟨aD, huD⟩⟩ := hi
  subst hcfg
  have hcap := hl_cap hout hc.short
  have tV := take_spec cfg hV hl.inbox huV data
  have tD := take_spec cfg hD hl.inbox huD data
  unfold versions.dual.advance
  apply WP.spec_bind (EncodeP.spec_and tV tD)
  rintro ⟨⟨taken, used⟩, i⟩ ⟨tV, tD⟩
  simp only [uncurry_apply_pair]
  unfold TakeOut at tV tD
  dsimp only at tV tD
  rw [hrx] at tV tD
  have hc' := core_inbox hc i
  cases taken with
  | More =>
    obtain ⟨hu, hrx', aV', huV'⟩ := tV
    obtain ⟨-, -, aD', huD'⟩ := tD
    simp only [WP.spec_ok]
    refine ⟨by omega, fun _ => hu, hc', hout, rfl, ?_, rfl, ⟨aV', huV'⟩, ⟨aD', huD'⟩⟩
    rw [hrx', hu, List.take_length]
  | Fail e =>
    obtain ⟨hu, -⟩ := tV
    obtain ⟨-, hwD⟩ := tD
    dsimp only
    apply WP.spec_bind (fail_d_spec pinst.providerProviderInst hl.out hcap e)
    rintro ph ⟨out', rfl, hf⟩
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
      apply WP.spec_bind (retry_spec (vinst := vinst) law.envOk law.hash law.gen cfg hc' hW h65 hhrr
        hcap hccs)
      rintro ph hph
      simp only [WP.spec_ok]
      refine ⟨hu, ?_, ?_⟩
      · rintro ⟨h', rfl⟩
        exact hph.elim
      rw [hseen]
      obtain ⟨seq, hrunW⟩ := hpreD.2
      cases ph
      case Tls13 c =>
        obtain ⟨fresh, hV2, hD2, ch2, hstep, hsim, -, -, hdrv⟩ := hph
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
        obtain ⟨hwhy', o, hfo⟩ := hph
        dsimp only at hwhy'
        rw [hhs] at hwhy'
        exact ⟨_, Or.inr ⟨WD, hsD, rD, seq, hrwD, hpD, hrunW, hr, ht, hl, by rw [← hhs]; exact hW,
          by rw [← hhs]; exact hhrr, hwhy'⟩, _, _, by simp only [ByteArray.size_append, bs_size]; omega,
          hfo, left_self _⟩
      all_goals exact hph.elim
    | Tls13 =>
      apply WP.spec_bind (decide13_spec (vinst := vinst) law (hl := { hl with inbox := i }) hc' hout
        hp hpre hrw hwhy rfl)
      rintro ph ⟨c1, rfl, hc1⟩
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
      apply WP.spec_bind (decide12_spec (vinst := vinst) (rel := rel) (hl := { hl with inbox := i }) law12 hc' hout hp hpre hrw hwhy
        rfl)
      rintro ph ⟨c1, rfl, hc1⟩
      simp only [WP.spec_ok]
      refine ⟨hu, ?_, ?_⟩
      · rintro ⟨_, h⟩
        cases h
      rw [hseen]
      refine ⟨W ++ r, [], W, hs0, r, by rw [hrw, List.append_nil], rfl, hp, hpre.1, hr, hfix,
        (hl.out, none, none), [], ?_⟩
      rcases hc1 with ⟨c', hd⟩ | ⟨e, he, n, x1, hn, hf, -, -⟩
      · exact Or.inl ⟨c', hd⟩
      · exact Or.inr ⟨e, he, n, hn, x1, hf⟩

/-- The phase has failed with `e`. -/
def FailsWith : versions.dual.Phase P H K E D → error.Error → Prop
  | .Tls13 c, e => c.phase = .Failed e
  | .Tls12 c, e => c.phase = .Failed e
  | .Failed e' _, e => e' = e
  | _, _ => False

/-- The phase holds application data that the caller hasn't read. -/
def Pending : versions.dual.Phase P H K E D → Prop
  | .Tls13 c => c.plain_at ≠ c.plain_end
  | .Tls12 c => c.plain_at ≠ c.plain_end
  | _ => False

theorem failure_spec (inst : provider.Provider P H K E D) (ph : versions.dual.Phase P H K E D) :
    versions.dual.failure inst ph = ok none ∨
      ∃ e, versions.dual.failure inst ph = ok (some e) ∧ FailsWith ph e := by
  unfold versions.dual.failure
  cases ph with
  | Hello _ => exact Or.inl rfl
  | Tls13 c =>
    unfold connection.Connection.error
    cases hc : c.phase with
    | Live _ => exact Or.inl (by simp only [hc])
    | Closed => exact Or.inl (by simp only [hc])
    | Failed e => exact Or.inr ⟨e, by simp only [hc], hc⟩
  | Tls12 c =>
    unfold tls12.connection.Connection12.error
    cases hc : c.phase with
    | Live _ => exact Or.inl (by simp only [hc])
    | Closed => exact Or.inl (by simp only [hc])
    | Failed e => exact Or.inr ⟨e, by simp only [hc], hc⟩
  | Failed e _ => exact Or.inr ⟨e, rfl, rfl⟩
  | Closed _ => exact Or.inl rfl

theorem none_fails {inst : provider.Provider P H K E D} {ph : versions.dual.Phase P H K E D}
    {e : error.Error} (hf : versions.dual.failure inst ph = ok none) (h : FailsWith ph e) : False := by
  cases ph with
  | Tls13 c =>
    simp only [FailsWith] at h
    simp only [versions.dual.failure, connection.Connection.error, h, Result.ok.injEq,
      reduceCtorEq] at hf
  | Tls12 c =>
    simp only [FailsWith] at h
    simp only [versions.dual.failure, tls12.connection.Connection12.error, h, Result.ok.injEq,
      reduceCtorEq] at hf
  | Failed e' _ => simp only [versions.dual.failure, Result.ok.injEq, reduceCtorEq] at hf
  | Hello _ => exact h
  | Closed _ => exact h

section Phases

variable {X : Nat → Prop}

variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
  {cfg : Tls.Spec.ClientConfig Pk} {cfg12 : Tls.Spec.Tls12.Config12 Pk}
  {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
  {hV hD : Tls.Spec.Hello}

/-- What a version's client leaves after reading `data` in its phase. -/
def MoreOutX (X : Nat → Prop) (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (cfg12 : Tls.Spec.Tls12.Config12 Pk)
    (auth : Tls.Spec.Authentication Pk) (hV hD : Tls.Spec.Hello) (seen : List Std.U8)
    (dlv : ByteArray) (data : List Std.U8) (r : core.result.Result Std.Usize error.Error)
    (ph : versions.dual.Phase P H K E D) : Prop :=
  match r with
  | .Ok n => (∀ e, ¬ FailsWith ph e) ∧ n.val ≤ data.length ∧ (n.val = data.length ∨ Pending ph) ∧
      PhaseInvX X pinst vinst Abs env cfg cfg12 auth hV hD (seen ++ data.take n.val) dlv ph
  | .Err e => FailsWith ph e ∧ ∃ n ≤ data.length,
      PhaseInvX X pinst vinst Abs env cfg cfg12 auth hV hD (seen ++ data.take n) dlv ph

abbrev MoreOut {P V H K E D Pk : Type} := @MoreOutX P V H K E D Pk D12

/-- The TLS 1.3 client's phase reads `data`. -/
theorem in13_spec (law : Laws pinst.providerProviderInst vinst Abs env cfg)
    {c : connection.Connection P H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hi : PhaseInvX X pinst vinst Abs env cfg cfg12 auth hV hD seen dlv (.Tls13 c)) (data : Slice Std.U8) :
    connection.Connection.input pinst.providerProviderInst vinst c env data ⦃ y =>
      MoreOutX X pinst vinst Abs env cfg cfg12 auth hV hD seen dlv data.val y.1 (.Tls13 y.2) ⦄ := by
  obtain ⟨pre, post, h2, k0, hseen, hctx, hk0, hcho, hd | ⟨e, he, n, hn, out0, hf⟩⟩ := hi
  · obtain ⟨c', hd⟩ := hd
    apply WP.spec_mono (input_spec law c hd data)
    rintro ⟨r, c1⟩ hy
    cases r with
    | Ok n =>
      obtain ⟨k1, k2, ⟨c2, k3⟩, -⟩ := hy
      refine ⟨fun e he => ?_, k1, k2, pre, post ++ data.val.take n.val, h2, k0, by rw [hseen, List.append_assoc], hctx,
        hk0, fun h0 => ?_, Or.inl ⟨c2, by rw [bs_append]; exact k3⟩⟩
      · obtain ⟨st, ws, hl, -⟩ := k3.between.live
        change c1.phase = _ at he
        rw [hl] at he; cases he
      obtain ⟨L, z, hL, hc⟩ := hcho h0
      exact ⟨L, z ++ data.val.take n.val, by rw [hL, List.append_assoc], hc⟩
    | Err e =>
      obtain ⟨k1, n, hn, k2⟩ := hy
      refine ⟨k1, n, hn, pre, post ++ data.val.take n, h2, k0, by rw [hseen, List.append_assoc], hctx,
        hk0, fun h0 => ?_, Or.inr ⟨e, k1, (post ++ data.val.take n).length, le_rfl, bs c.io.out.val, ?_⟩⟩
      · obtain ⟨L, z, hL, hc⟩ := hcho h0
        exact ⟨L, z ++ data.val.take n, by rw [hL, List.append_assoc], hc⟩
      · rw [List.take_length, bs_append]; exact ⟨_, k2, left_self _⟩
  · unfold connection.Connection.input connection.Connection.live
    rw [he]
    simp only [bind_ok, branch_err, residual_err, WP.spec_ok]
    refine ⟨he, 0, by omega, pre, post, h2, k0, by rw [hseen]; simp, hctx, hk0, fun h0 => ?_,
      Or.inr ⟨e, he, n, hn, out0, hf⟩⟩
    obtain ⟨L, z, hL, hc⟩ := hcho h0
    exact ⟨L, z, by rw [hL]; simp, hc⟩

/-- The TLS 1.2 client's phase reads `data`. -/
theorem in12_spec (law12 : Laws12 pinst vinst env Abs cfg12 rel)
    {c : tls12.connection.Connection12 P H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hi : PhaseInvX X pinst vinst Abs env cfg cfg12 auth hV hD seen dlv (.Tls12 c)) (data : Slice Std.U8) :
    tls12.connection.Connection12.input pinst vinst c env data ⦃ y =>
      MoreOutX X pinst vinst Abs env cfg cfg12 auth hV hD seen dlv data.val y.1 (.Tls12 y.2) ⦄ := by
  obtain ⟨L, z, W, hs0, r, hseen, hL, hp, hpart, hr, hfix, o0, l0, hd | ⟨e, he, n, hn, x1, hf⟩⟩ := hi
  · obtain ⟨c', hd⟩ := hd
    apply WP.spec_mono (input12_spec law12 c hd data)
    rintro ⟨r1, c1⟩ hy
    cases r1 with
    | Ok n =>
      obtain ⟨k1, k2, c2, k3⟩ := hy
      refine ⟨fun e he => ?_, k1, k2, L, z ++ data.val.take n.val, W, hs0, r, by rw [hseen, List.append_assoc], hL, hp,
        hpart, hr, hfix, o0, l0, Or.inl ⟨c2, by rw [bs_append]; exact k3⟩⟩
      obtain ⟨st, hl, -⟩ := k3.between.live
      change c1.phase = _ at he
      rw [hl] at he; cases he
    | Err e =>
      obtain ⟨k1, n, x1, hn, k2, -, -⟩ := hy
      refine ⟨k1, n, hn, L, z ++ data.val.take n, W, hs0, r, by rw [hseen, List.append_assoc], hL,
        hp, hpart, hr, hfix, o0, l0, Or.inr ⟨e, k1, (seen ++ data.val.take n).length, le_rfl, x1, ?_⟩⟩
      rw [List.take_length, bs_append]; exact k2
  · unfold tls12.connection.Connection12.input tls12.connection.Connection12.live
    rw [he]
    simp only [bind_ok, branch_err, residual_err, WP.spec_ok]
    exact ⟨he, 0, by omega, L, z, W, hs0, r, by rw [hseen]; simp, hL, hp, hpart, hr, hfix, o0, l0,
      Or.inr ⟨e, he, n, by simpa using hn, x1, by simpa using hf⟩⟩

end Phases

/-- The environment that `Core::step` gives the phases. -/
def coreEnv (x : versions.dual.Core P V H K E D) (sn : client.ServerName) : handshake.Env P V :=
  ⟨x.provider, x.config, sn, Array.to_slice verify.OFFERED_SCHEMES⟩

/-- The dual client after the server's octets `seen`, of which the caller has read the
application data `dlv`: its laws hold and its phase is `PhaseInv`'s. -/
def CoreInv (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (cfg12 : Tls.Spec.Tls12.Config12 Pk) (auth : Tls.Spec.Authentication Pk)
    (rel : x509_verify.signature.PublicKey → Pk → Prop) (hV hD : Tls.Spec.Hello)
    (x : versions.dual.Core P V H K E D) (seen : List Std.U8) (dlv : ByteArray) : Prop :=
  HelloSim hV hD ∧ ∃ sn, client.OwnedName.get x.server = ok sn ∧
    Laws pinst.providerProviderInst vinst Abs (coreEnv x sn) cfg ∧
    Laws12 pinst vinst (coreEnv x sn) Abs cfg12 rel ∧
    PhaseInv pinst vinst Abs (coreEnv x sn) cfg cfg12 auth hV hD seen dlv x.phase

/-- What `Core::step` leaves after `data`. -/
def CoreOut (pinst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Tls.Spec.ClientConfig Pk)
    (cfg12 : Tls.Spec.Tls12.Config12 Pk) (auth : Tls.Spec.Authentication Pk)
    (rel : x509_verify.signature.PublicKey → Pk → Prop) (hV hD : Tls.Spec.Hello)
    (seen : List Std.U8) (dlv : ByteArray) (data : List Std.U8)
    (y : core.result.Result Std.Usize error.Error × versions.dual.Core P V H K E D) : Prop :=
  match y.1 with
  | .Ok n => (∀ e, ¬ FailsWith y.2.phase e) ∧ n.val ≤ data.length ∧
      (n.val = data.length ∨ Pending y.2.phase) ∧
      CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD y.2 (seen ++ data.take n.val) dlv
  | .Err e => FailsWith y.2.phase e ∧ ∃ n ≤ data.length,
      CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD y.2 (seen ++ data.take n) dlv

theorem take_more (seen d t : List Std.U8) (u m : Nat) (ht : t = d.drop u) :
    seen ++ d.take u ++ t.take m = seen ++ d.take (u + m) := by
  rw [ht, List.take_add, List.append_assoc]

/-- `Core::step`: the server's octets in pieces of any length. -/
theorem core_step_spec {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {auth : Tls.Spec.Authentication Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} {hV hD : Tls.Spec.Hello}
    {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv) (data : Slice Std.U8) :
    versions.dual.Core.step pinst vinst x data ⦃ y =>
      CoreOut pinst vinst Abs cfg cfg12 auth rel hV hD seen dlv data.val y ⦄ := by
  obtain ⟨hsim, sn, hsn, law, law12, hph⟩ := hx
  rcases x with ⟨prov, conf, srv, ph⟩
  unfold versions.dual.Core.step
  rw [show ecc_field.dit.dit_state.holds = ok true from law12.dit]
  try simp only [bind_ok, massert, ↓reduceIte, lift]
  dsimp only at hsn hph law law12 ⊢
  rw [hsn]
  try simp only [bind_ok]
  cases ph with
  | Tls13 c =>
    apply WP.spec_bind (in13_spec law hph data)
    rintro ⟨r, c1⟩ hy
    try simp only [uncurry_apply_pair]
    try simp only [WP.spec_ok]
    cases r with
    | Ok n => exact ⟨hy.1, hy.2.1, hy.2.2.1, hsim, sn, hsn, law, law12, hy.2.2.2⟩
    | Err e => obtain ⟨k1, n, hn, k2⟩ := hy; exact ⟨k1, n, hn, hsim, sn, hsn, law, law12, k2⟩
  | Tls12 c =>
    apply WP.spec_bind (in12_spec law12 hph data)
    rintro ⟨r, c1⟩ hy
    try simp only [uncurry_apply_pair]
    try simp only [WP.spec_ok]
    cases r with
    | Ok n => exact ⟨hy.1, hy.2.1, hy.2.2.1, hsim, sn, hsn, law, law12, hy.2.2.2⟩
    | Err e => obtain ⟨k1, n, hn, k2⟩ := hy; exact ⟨k1, n, hn, hsim, sn, hsn, law, law12, k2⟩
  | Failed e o =>
    try simp only [WP.spec_ok]
    exact ⟨rfl, 0, by omega, hsim, sn, hsn, law, law12, by simpa using hph⟩
  | Closed _ => exact hph.elim
  | Hello h =>
    have hdlv : dlv = ByteArray.empty := hph.2.2.2.2.1
    subst hdlv
    simp only [core.mem.replace]
    apply WP.spec_bind (advance_spec law law12 hph data)
    rintro ⟨phase, used⟩ ⟨hu, hhello, hpi⟩
    dsimp only at hu hhello hpi
    try simp only [uncurry_apply_pair]
    obtain ⟨t, ht, htv⟩ := Msgs12P.from_get data used hu
    simp only [ht, bind_ok, Msgs12P.unwrap_some]
    have hmk : ∀ ph' : versions.dual.Phase P H K E D, ∀ m : Nat,
        PhaseInv pinst vinst Abs ⟨prov, conf, sn, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg cfg12 auth hV hD
          (seen ++ data.val.take m) ByteArray.empty ph' →
        CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD ⟨prov, conf, srv, ph'⟩
          (seen ++ data.val.take m) ByteArray.empty :=
      fun ph' m h => ⟨hsim, sn, hsn, law, law12, h⟩
    cases phase with
    | Hello h' =>
      try simp only [versions.dual.failure, bind_ok]
      step as ⟨i, hi⟩
      try simp only [WP.spec_ok]
      have := hhello ⟨h', rfl⟩
      refine ⟨fun e h => h, by omega, Or.inl (by omega), ?_⟩
      rw [hi, Nat.add_zero]
      exact hmk _ _ hpi
    | Failed e o =>
      simp only [versions.dual.failure, bind_ok, WP.spec_ok]
      exact ⟨rfl, used.val, hu, hmk _ _ hpi⟩
    | Closed _ => exact hpi.elim
    | Tls13 c =>
      rw [is_empty_ok]
      simp only [bind_ok]
      split_ifs with hre
      · rcases failure_spec pinst.providerProviderInst (.Tls13 c) with hf | ⟨e, hf, hfw⟩
        · rw [hf]
          try simp only [bind_ok]
          step as ⟨i, hi⟩
          try simp only [WP.spec_ok]
          have hd : t.val = [] := of_decide_eq_true hre
          rw [htv] at hd
          have := List.drop_eq_nil_iff.mp hd
          refine ⟨fun e h => none_fails hf h, by omega, Or.inl (by omega), ?_⟩
          rw [hi, Nat.add_zero]
          exact hmk _ _ hpi
        · rw [hf]
          try simp only [bind_ok]
          try simp only [WP.spec_ok]
          exact ⟨hfw, used.val, hu, hmk _ _ hpi⟩
      · unfold connection.Connection.error
        cases hcp : c.phase with
        | Failed e =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, Bool.false_eq_true,
            ↓reduceIte, versions.dual.failure, connection.Connection.error, hcp]
          try simp only [WP.spec_ok]
          exact ⟨hcp, used.val, hu, hmk _ _ hpi⟩
        | Live st =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, ↓reduceIte]
          apply WP.spec_bind (in13_spec law hpi t)
          rintro ⟨r, c1⟩ hy
          try simp only [uncurry_apply_pair]
          cases r with
          | Ok val =>
            obtain ⟨-, k1, k2, k3⟩ := hy
            rw [take_more _ _ _ _ _ htv] at k3
            rw [branch_ok]
            simp only [bind_ok]
            rcases failure_spec pinst.providerProviderInst (.Tls13 c1) with hf | ⟨e, hf, hfw⟩
            · rw [hf]
              try simp only [bind_ok]
              have htl : t.val.length = data.val.length - used.val := by rw [htv, List.length_drop]
              step as ⟨i, hi⟩
              try simp only [WP.spec_ok]
              refine ⟨fun e h => none_fails hf h, by omega, ?_, ?_⟩
              · rcases k2 with k2 | k2
                · exact Or.inl (by omega)
                · exact Or.inr k2
              · rw [hi]
                exact hmk _ _ k3
            · rw [hf]
              try simp only [bind_ok]
              try simp only [WP.spec_ok]
              have htl : t.val.length = data.val.length - used.val := by rw [htv, List.length_drop]
              exact ⟨hfw, used.val + val.val, by omega, hmk _ _ k3⟩
          | Err e =>
            obtain ⟨k1, n, hn, k3⟩ := hy
            rw [take_more _ _ _ _ _ htv] at k3
            rw [branch_err]
            simp only [bind_ok, residual_err]
            try simp only [WP.spec_ok]
            have htl : t.val.length = data.val.length - used.val := by rw [htv, List.length_drop]
            exact ⟨k1, used.val + n, by omega, hmk _ _ k3⟩
        | Closed =>
          exfalso
          obtain ⟨pre, post, h2, k0, -, -, -, -, ⟨c', hd⟩ | ⟨e, he, -⟩⟩ := hpi
          · obtain ⟨st, ws, hl, -⟩ := hd.between.live
            rw [hcp] at hl; cases hl
          · rw [hcp] at he; cases he
    | Tls12 c =>
      rw [is_empty_ok]
      simp only [bind_ok]
      split_ifs with hre
      · rcases failure_spec pinst.providerProviderInst (.Tls12 c) with hf | ⟨e, hf, hfw⟩
        · rw [hf]
          try simp only [bind_ok]
          step as ⟨i, hi⟩
          try simp only [WP.spec_ok]
          have hd : t.val = [] := of_decide_eq_true hre
          rw [htv] at hd
          have := List.drop_eq_nil_iff.mp hd
          refine ⟨fun e h => none_fails hf h, by omega, Or.inl (by omega), ?_⟩
          rw [hi, Nat.add_zero]
          exact hmk _ _ hpi
        · rw [hf]
          try simp only [bind_ok]
          try simp only [WP.spec_ok]
          exact ⟨hfw, used.val, hu, hmk _ _ hpi⟩
      · unfold tls12.connection.Connection12.error
        cases hcp : c.phase with
        | Failed e =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, Bool.false_eq_true,
            ↓reduceIte, versions.dual.failure, tls12.connection.Connection12.error, hcp]
          try simp only [WP.spec_ok]
          exact ⟨hcp, used.val, hu, hmk _ _ hpi⟩
        | Live st =>
          simp only [bind_ok, core.option.Option.is_none, Option.isNone, ↓reduceIte]
          apply WP.spec_bind (in12_spec law12 hpi t)
          rintro ⟨r, c1⟩ hy
          try simp only [uncurry_apply_pair]
          cases r with
          | Ok val =>
            obtain ⟨-, k1, k2, k3⟩ := hy
            rw [take_more _ _ _ _ _ htv] at k3
            rw [branch_ok]
            simp only [bind_ok]
            rcases failure_spec pinst.providerProviderInst (.Tls12 c1) with hf | ⟨e, hf, hfw⟩
            · rw [hf]
              try simp only [bind_ok]
              have htl : t.val.length = data.val.length - used.val := by rw [htv, List.length_drop]
              step as ⟨i, hi⟩
              try simp only [WP.spec_ok]
              refine ⟨fun e h => none_fails hf h, by omega, ?_, ?_⟩
              · rcases k2 with k2 | k2
                · exact Or.inl (by omega)
                · exact Or.inr k2
              · rw [hi]
                exact hmk _ _ k3
            · rw [hf]
              try simp only [bind_ok]
              try simp only [WP.spec_ok]
              have htl : t.val.length = data.val.length - used.val := by rw [htv, List.length_drop]
              exact ⟨hfw, used.val + val.val, by omega, hmk _ _ k3⟩
          | Err e =>
            obtain ⟨k1, n, hn, k3⟩ := hy
            rw [take_more _ _ _ _ _ htv] at k3
            rw [branch_err]
            simp only [bind_ok, residual_err]
            try simp only [WP.spec_ok]
            have htl : t.val.length = data.val.length - used.val := by rw [htv, List.length_drop]
            exact ⟨k1, used.val + n, by omega, hmk _ _ k3⟩
        | Closed =>
          exfalso
          obtain ⟨L, z, W, hs0, r, -, -, -, -, -, -, o0, l0, ⟨c', hd⟩ | ⟨e, he, -⟩⟩ := hpi
          · obtain ⟨st, hl, -⟩ := hd.between.live
            rw [hcp] at hl; cases hl
          · rw [hcp] at he; cases he

end TlsClient.DualP
