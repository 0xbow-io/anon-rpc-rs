import TlsClient.Proofs.LinkStart
import TlsClient.Proofs.DualCore

/-!
# `link::decide` and `link::fail_hello`

Once the inbox chooses TLS 1.3 or TLS 1.2, the link client starts that version's client at its
first state, with the 1.3 view of the first hello or the TLS 1.2 offer `decide` makes, and gives it
the server's octets.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.LinkP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.DualP TlsClient.ChecksP TlsClient.RecordP
  TlsClient.MessageP TlsClient.ScheduleP

variable {P V H K E D Pk : Type}

/-- What is left of the link client's first flight: the ClientHello's record, but for the octets
the caller has taken from its front. -/
def LinkOut (h : link.Hello P H K E D) : Prop :=
  ∃ pre, pre ++ bs h.out.val = Tls.Spec.encodeRecord 22 0x0301 (bs h.first.val)

theorem link_cap {h : link.Hello P H K E D} (hout : LinkOut h) (hs : h.first.val.length ≤ 2 ^ 14) :
    h.out.val.length ≤ outCap := by
  obtain ⟨pre, hpre⟩ := hout
  have := congrArg ByteArray.size hpre
  rw [ByteArray.size_append, bs_size, enc_size, bs_size] at this
  unfold outCap
  omega

theorem link_fail_spec (inst : prf.PrfProvider P H K E D) (out : alloc.vec.Vec Std.U8)
    (hout : out.val.length ≤ outCap) (e : error.Error) :
    link.fail_hello inst out e ⦃ l => ∃ out', l = .Failed e out' ∧ FailOut e (bs out.val) out' ⦄ := by
  unfold link.fail_hello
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

theorem link_offer_bind {α : Type} {k : handshake.OfferData → Result α} {Q : α → Prop}
    (r s : Array Std.U8 32#usize) (hk : ∀ od, LinkOffer od r s 29#u16 → k od ⦃ Q ⦄) :
    (do
      let i ← group.NamedGroup.code group.NamedGroup.X25519
      let s2 ← lift (Array.to_slice (Array.make 1#usize [i]))
      let o ← link.offered r s s2
      let offer ← handshake.resume.offer_data o
      k offer) ⦃ Q ⦄ := by
  have h := link_offer_spec r s
  simp only [group.NamedGroup.code, lift, bind_ok, link.offered] at h ⊢
  exact WP.spec_bind h hk

open TlsClient.InboxP in
theorem link_decide13_spec {inst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {cfg : Tls.Spec.ClientConfig Pk} (law : Laws inst.providerProviderInst vinst Abs env cfg)
    {h : link.Hello P H K E D} {nm : List Std.U8} {hV hD : Tls.Spec.Hello}
    (hc : LinkCore inst.providerProviderInst h nm hV hD) (hout : LinkOut h)
    {W hs0 r : List Std.U8} (hp : Plain W hs0) (hpre : Pre cfg hV W hs0)
    (hrx : h.inbox.rx.val = W ++ r) {v : inbox.Version} (hwhy : DecideWhy W hs0 r h.inbox v)
    (hv : v = .Tls13) :
    link.decide inst vinst env h .Tls13 ⦃ l => ∃ c1, l = .Tls13 c1 ∧
      Tls13Out inst.providerProviderInst vinst Abs env cfg hV (bs h.out.val) h.inbox.rx.val c1 ⦄ := by
  have hret : hV.retry = none := by rw [hc.view]; exact hc.sent.2.2.1
  have hcap : h.out.val.length ≤ outCap := link_cap hout hc.short
  unfold link.decide
  dsimp only
  apply link_offer_bind
  intro od hod
  simp only [handshake.resume.first, bind_ok]
  step with conn_spec _ { out := h.out, ccs := false, ccs_received := 0#usize } _ hcap as ⟨c, hcd⟩
  subst hcd
  have hdr := fresh_driven cfg (hc.rep (Abs := Abs) env hod) h.out hcap false 0#usize (by simp)
  apply WP.spec_bind (input_spec law _ hdr (alloc.vec.Vec.deref h.inbox.rx))
  rintro ⟨r1, c1⟩ hy
  try simp only [uncurry_apply_pair]
  try simp only [WP.spec_ok]
  refine ⟨c1, rfl, ?_⟩
  have hdv : (alloc.vec.Vec.deref h.inbox.rx).val = h.inbox.rx.val := SessionP.deref_val _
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
  have hfull : n.val = h.inbox.rx.val.length := by
    rcases hor with h' | hne
    · exact h'
    exfalso
    rcases hd.run with ⟨hpa, -⟩ | ⟨hcnt0, data, hrec, hlt, hle, hdata⟩
    · exact hne hpa
    have hrun := hcnt0.run
    have hsz : 0 < data.size := by
      rw [hdata, bs_size, List.length_drop, List.length_take]
      omega
    have hy : ∃ y, bs h.inbox.rx.val = bs (h.inbox.rx.val.take n.val) ++ y :=
      ⟨bs (h.inbox.rx.val.drop n.val), by rw [← bs_append, List.take_append_drop]⟩
    have hempty : c'.received = ByteArray.empty := by
      cases hwhy with
      | peek hr ht hl' _ _ _ _ _ _ _ =>
        have hP : PlainL h.inbox.rx.val := by
          rw [hrx]; exact (plainL_of hp).snoc hr (Or.inl ht) hl'
        exact (plain_run hrun _ hP hy).2.1
      | ccs hr ht hl' _ _ =>
        have hP : PlainL h.inbox.rx.val := by
          rw [hrx]; exact (plainL_of hp).snoc hr (Or.inr (Or.inl ht)) hl'
        exact (plain_run hrun _ hP hy).2.1
      | long hr ht hl' _ _ =>
        have hP : PlainL h.inbox.rx.val := by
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

/-- The TLS 1.2 offer the link client makes: its random, the TLS 1.2 suites and groups, the
link's signature schemes, and `server_name` and `status_request`. -/
structure LinkOffer12 (o : tls12.handshake.Offer12) (random : Array Std.U8 32#usize) : Prop where
  ok : Offer12P.Offer12Ok o
  groups : o.n_groups.val ≤ 3
  random : o.client_random = random
  suites : o.suites.val.take o.n_suites.val = link.hello.SUITES_12.val
  schemes : o.schemes = .Link
  sni : o.server_name = true
  status : o.status_request = true

theorem link_offer12_spec (random : Array Std.U8 32#usize) :
    (do
      let s ← lift (Array.to_slice link.hello.SUITES_12)
      let s1 ← lift (Array.to_slice link.hello.GROUPS)
      let offer ← tls12.handshake.Offer12.new random s s1 tls12.handshake.Schemes.Link
      ok { offer with server_name := true, status_request := true }) ⦃ o =>
        LinkOffer12 o random ⦄ := by
  simp only [lift, bind_ok]
  have h1 := Offer12P.offer_new_spec random (Array.to_slice link.hello.SUITES_12)
    (Array.to_slice link.hello.GROUPS) .Link (by simp [Slice.length, link.hello.SUITES_12])
    (by simp [Slice.length, link.hello.GROUPS])
  have h2 := offer_new_groups random (Array.to_slice link.hello.SUITES_12)
    (Array.to_slice link.hello.GROUPS) .Link (by simp [Slice.length, link.hello.SUITES_12])
    (by simp [Slice.length, link.hello.GROUPS])
  apply WP.spec_bind (EncodeP.spec_and h1 h2)
  rintro o ⟨⟨hn, hs, -, -, hr⟩, ⟨hg, hsc⟩⟩
  simp only [WP.spec_ok]
  have hs' : o.suites.val.take o.n_suites.val = link.hello.SUITES_12.val := by rw [hs]; simp
  refine ⟨⟨?_, ?_⟩, ?_, hr, hs', hsc, rfl, rfl⟩
  · show o.n_suites.val ≤ 6
    rw [hn]; simp [Slice.length, link.hello.SUITES_12]
  · intro c hc
    have : c ∈ link.hello.SUITES_12.val.map (·.val) := by
      have hc' : c ∈ (o.suites.val.take o.n_suites.val).map (·.val) := hc
      rwa [hs'] at hc'
    simpa [Hello12P.codes12, link.hello.SUITES_12, Array.make] using this
  · show o.n_groups.val ≤ 3
    rw [hg]; simp [Slice.length, link.hello.GROUPS]

open TlsClient.InboxP in
theorem link_decide12_spec {inst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {auth : Tls.Spec.Authentication Pk} {rel : x509_verify.signature.PublicKey → Pk → Prop}
    (law12 : ∀ o f, Laws12 inst vinst env Abs (cfg12Of auth env.config.alpn o f) rel)
    {h : link.Hello P H K E D} {nm : List Std.U8} {hV hD : Tls.Spec.Hello}
    (hc : LinkCore inst.providerProviderInst h nm hV hD) (hout : LinkOut h)
    {cfg : Tls.Spec.ClientConfig Pk}
    {W hs0 r : List Std.U8} (hp : Plain W hs0) (hpre : Pre cfg hV W hs0)
    (hrx : h.inbox.rx.val = W ++ r) {v : inbox.Version} (hwhy : DecideWhy W hs0 r h.inbox v)
    (hv : v = .Tls12) :
    link.decide inst vinst env h .Tls12 ⦃ l => ∃ c1 o0, l = .Tls12 c1 ∧
      tls12.handshake.Offer12.new h.random (Array.to_slice link.hello.SUITES_12)
        (Array.to_slice link.hello.GROUPS) .Link = ok o0 ∧
      LinkOffer12 { o0 with server_name := true, status_request := true } h.random ∧
      Tls12Out (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst
        Abs env.config.alpn (cfg12Of auth env.config.alpn
          { o0 with server_name := true, status_request := true } h.first.val) (h.out, none, none)
        h.inbox.rx.val c1 ⦄ := by
  have hcap : h.out.val.length ≤ outCap := link_cap hout hc.short
  obtain ⟨hrw, -⟩ : WholeRec r ∧ True := by
    cases hwhy with
    | peek hr _ _ _ _ _ _ _ _ _ => exact ⟨hr, trivial⟩
    | header => cases hv
    | ccs => cases hv
    | long => cases hv
  unfold link.decide
  dsimp only
  have ho := link_offer12_spec h.random
  simp only [lift, bind_ok] at ho ⊢
  obtain ⟨o0, hn0, -⟩ := ChecksP.ok_of_spec (offer_new_groups h.random
    (Array.to_slice link.hello.SUITES_12) (Array.to_slice link.hello.GROUPS) .Link
    (by simp [Slice.length, link.hello.SUITES_12]) (by simp [Slice.length, link.hello.GROUPS]))
  rw [hn0] at ho ⊢
  simp only [bind_ok, WP.spec_ok] at ho ⊢
  have hcfg : CfgRep12 (cfg12Of auth env.config.alpn
      { o0 with server_name := true, status_request := true } h.first.val) env.config.alpn
      { o0 with server_name := true, status_request := true } :=
    ⟨rfl, rfl, rfl, rfl, ho.ok, ho.groups⟩
  step with new12_spec inst.providerProviderInst h.out h.first _ hcap as ⟨x0, hx0⟩
  subst hx0
  have hdr := fresh12_driven (P := P) (H := H) (D := D) (E := E)
    (I := inst.providerProviderInst.RecordKeyInst) (Abs := Abs) hcfg (ch := h.first) rfl
    (by have := hc.short; omega) hcap
  apply WP.spec_bind (input12_spec (law12 _ _) _ hdr (alloc.vec.Vec.deref h.inbox.rx))
  rintro ⟨r1, c1⟩ hy
  try simp only [uncurry_apply_pair]
  try simp only [WP.spec_ok]
  refine ⟨c1, o0, rfl, rfl, ho, ?_⟩
  have hdv : (alloc.vec.Vec.deref h.inbox.rx).val = h.inbox.rx.val := SessionP.deref_val _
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
  have hfull : n.val = h.inbox.rx.val.length := by
    rcases hor with h' | hne
    · exact h'
    exfalso
    rcases hd.run with ⟨hpa, -⟩ | ⟨hcnt, data, hrec, hlt, hle, hdata⟩
    · exact hne hpa
    have hsz : 0 < data.size := by
      rw [hdata, bs_size, List.length_drop, List.length_take]
      omega
    have hy : bs (W ++ r) = bs (h.inbox.rx.val.take n.val) ++ bs (h.inbox.rx.val.drop n.val) := by
      rw [← bs_append, List.take_append_drop, hrx]
    have hempty := (plain_run12 hcnt.run hpre.1 hrw _ (plainC_of hp) hy).1
    rw [hempty, ByteArray.empty_append] at hrec
    rw [← hrec] at hsz
    simp at hsz
  rw [hfull, List.take_length] at hd
  exact Or.inl ⟨c', hd⟩

end TlsClient.LinkP
