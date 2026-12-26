import TlsClient.Proofs.DualClient

/-!
# What the dual client's phases mean

Each phase that `CoreInv` relates is the dual specification's client (`Tls.Spec.Dual.Runs`) after
the server's octets, but for a partial record at their end, or one of the named alternatives.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.DualP

open TlsClient.EncodeP TlsClient.SessionP TlsClient.RecordP TlsClient.MessageP TlsClient.ScheduleP
open TlsClient.InboxP
open TlsClient.Send12P TlsClient.Drv12P TlsClient.Step12P TlsClient.Msgs12P TlsClient.Rec12P
  TlsClient.Ccs12P

variable {P V H K E D Pk : Type}

/-- Whole plaintext records whose handshake octets have no whole message have no first message. -/
theorem plain_none {W hs : List Std.U8} (hp : Plain W hs) (hpart : Tls.Spec.IsPartial (bs hs)) :
    Tls.Spec.Dual.firstMessage (bs W) = none := by
  apply first_none (hs := hs) _ hpart
  rw [bs_size, ho_bs]
  obtain ⟨m, -, he⟩ := hoL_plain hp [] W.length (by simp)
  rw [List.append_nil] at he
  rw [he]
  have : hoL m [] = [] := by cases m <;> simp [hoL]
  rw [this, List.append_nil]

theorem none_chooses {b : ByteArray} (h : Tls.Spec.Dual.firstMessage b = none) :
    Tls.Spec.Dual.chooses12 b = false := by
  unfold Tls.Spec.Dual.chooses12; rw [h]

/-- The dual specification's client refuses octets `b` that start `seen` as the error `e` says:
with its alert, or the server ended the connection with it. -/
def RefusedAt (cfg : Tls.Spec.ClientConfig Pk) (hD : Tls.Spec.Hello)
    (cfg12 : Tls.Spec.Tls12.Config12 Pk) (seen : List Std.U8) (e : error.Error) : Prop :=
  ∃ b y, bs seen = b ++ y ∧
    ((∃ a, errAlert e = some a ∧ Tls.Spec.Dual.Rejects cfg hD cfg12 b a) ∨
      ∃ d code, e = .Peer d ∧ error.AlertDescription.code d = ok code ∧
        Tls.Spec.Dual.Ends cfg hD cfg12 b code.val)

/-- Alternatives 12 and 13 at the dual hello: the TLS 1.3 client refuses octets that the dual
specification's TLS 1.3 client takes, with the alert `AltRec` names. -/
def AltAt (cfg : Tls.Spec.ClientConfig Pk) (hD : Tls.Spec.Hello) (seen : List Std.U8)
    (e : error.Error) : Prop :=
  ∃ b y a, bs seen = b ++ y ∧ errAlert e = some a ∧ Tls.Spec.Dual.chooses12 b = false ∧
    AltRun cfg hD b a

theorem hrr_esc {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello} {rcv : ByteArray}
    {s : Tls.Spec.Session} (hh : RejectsHrr cfg h rcv s) : EscRun cfg h rcv := by
  obtain ⟨b, c, r, hr, hc, ⟨x, msg, rest, c', ht, ho, hrd, hp, hm, ⟨⟨h', hs, hn⟩, hhrr⟩, -⟩, rfl⟩ := hh
  exact ⟨b, c, r, ByteArray.empty, hr, hc, ⟨x, ht, ho, c', msg, rest, h', hrd, hp, hm, hs, hn, hhrr⟩,
    by rw [ByteArray.append_empty]⟩

theorem rejects13 {cfg : Tls.Spec.ClientConfig Pk} {hD : Tls.Spec.Hello}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {b : ByteArray} {s : Tls.Spec.Session}
    {a : Tls.Spec.AlertDescription} (hch : Tls.Spec.Dual.chooses12 b = false)
    (hr : Tls.Spec.Rejects cfg hD b s a) : Tls.Spec.Dual.Rejects cfg hD cfg12 b a := by
  unfold Tls.Spec.Dual.Rejects; rw [hch]; exact ⟨s, hr⟩

theorem ends13 {cfg : Tls.Spec.ClientConfig Pk} {hD : Tls.Spec.Hello}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {b : ByteArray} {d : Nat}
    (hch : Tls.Spec.Dual.chooses12 b = false)
    (hr : Tls.Spec.Ends cfg hD b d) : Tls.Spec.Dual.Ends cfg hD cfg12 b d := by
  unfold Tls.Spec.Dual.Ends; rw [hch]; exact hr

/-- The octets that the inbox refuses choose no TLS 1.2: a `change_cipher_spec` or an alert record
after records whose handshake octets hold no whole message leaves no first message, and a
HelloRetryRequest first chooses TLS 1.3. -/
theorem refused_chooses13 {b : List Std.U8} (hw : RefusedRec b) :
    Tls.Spec.Dual.chooses12 (bs b) = false := by
  obtain ⟨W, hs0, r, rfl, hp, hpart, hr, hl, ht⟩ := hw
  rcases ht with ht | ht | ⟨ht, k, hk4, hk, hwk, hd⟩
  · have hp' := Plain.snoc hp hr (Or.inr (Or.inl ht)) hl
    rw [if_neg (by omega), List.append_nil] at hp'
    exact none_chooses (plain_none hp' hpart)
  · have hp' := Plain.snoc hp hr (Or.inr (Or.inr ht)) hl
    rw [if_neg (by omega), List.append_nil] at hp'
    exact none_chooses (plain_none hp' hpart)
  · have hfm := first_message_at (msg := []) hp hr ht hl hk hwk []
    rw [List.append_nil] at hfm
    exact Tls.Spec.Dual.retry_chooses13 hfm
      ((decide_retry _ (by rw [List.length_take]; omega)).mp hd)

/-- The inbox's own bounds before the choice, each with its condition and alert:
- EmptyRecordsBound (5): an empty handshake record after 32 in a row, `unexpected_message`;
- HandshakeMessageBound (7): a handshake message whose length is over 65535,
  `unexpected_message`;
- HelloInputBound (15): more than 66580 octets before the first message is whole,
  `unexpected_message`. -/
inductive HelloBound (cfg : Tls.Spec.ClientConfig Pk) (hD : Tls.Spec.Hello) (seen : List Std.U8) :
    error.Error → Prop where
  | empty {W r : List Std.U8} (hb : seen = W ++ r) (hW : EmptyTail W 32) (hr : WholeRec r)
      (ht : recType r = 22) (hf : r.drop 5 = []) :
      HelloBound cfg hD seen (.Bound .UnexpectedMessage .EmptyRecords)
  | header {W hs0 r : List Std.U8} (hb : seen = W ++ r) (hp : Pre cfg hD W hs0)
      (hl : Msgs12P.HeaderTooLong (bs (hs0 ++ r.drop 5))) :
      HelloBound cfg hD seen (.Bound .UnexpectedMessage .HandshakeMessage)
  | input (hb : 66580 < seen.length) :
      HelloBound cfg hD seen (.Bound .UnexpectedMessage .HandshakeMessage)

/-- The inbox's refusal is the dual specification's, or one of its own bounds. -/
theorem failwhy_refused {cfg : Tls.Spec.ClientConfig Pk} {hD : Tls.Spec.Hello}
    {cfg12 : Tls.Spec.Tls12.Config12 Pk} {seen : List Std.U8} {e : error.Error}
    (hf : FailWhy cfg hD seen e) : RefusedAt cfg hD cfg12 seen e ∨ HelloBound cfg hD seen e := by
  cases hf with
  | rejects he hr hw =>
    exact Or.inl ⟨bs seen, ByteArray.empty, by rw [ByteArray.append_empty],
      Or.inl ⟨_, he, rejects13 (refused_chooses13 hw) hr⟩⟩
  | ends hc he hw =>
    exact Or.inl ⟨bs seen, ByteArray.empty, by rw [ByteArray.append_empty],
      Or.inr ⟨_, _, rfl, hc, ends13 (refused_chooses13 hw) he⟩⟩
  | emptyBound hb hW hr ht hf => exact Or.inr (.empty hb hW hr ht hf)
  | headerBound hb hp hl => exact Or.inr (.header hb hp hl)
  | inputBound hb => exact Or.inr (.input hb)

section Hrr

open Tls.Spec

/-- The record that completes a HelloRetryRequest that the client at `h` refuses. -/
theorem hrr_rejects {cfg : ClientConfig Pk} {h : Hello} {W hs0 r : List Std.U8} {seq : Nat}
    (hrun : Run cfg h (bs W) (preConn h seq hs0)) (hr : WholeRec r) (ht : recType r = 22)
    (hl : recLen r ≤ 2 ^ 14) (hw : SessionP.Whole (hs0 ++ r.drop 5)) {a : AlertDescription}
    (hstep : ∀ fresh, clientStep cfg fresh (.waitSh h) (bs (hs0 ++ r.drop 5)) = .error a) :
    ∃ s, Tls.Spec.Rejects cfg h (bs (W ++ r)) s a := by
  have hc := check_code (ProtectP.recordOf r) .handshake (by rw [rec_type, ht]; rfl) (by decide)
    (by rw [rec_frag_size hr]; exact hl)
  have := Rejects.record (r := ProtectP.recordOf r) hrun rfl
    (Refuses.message (x := bs (r.drop 5)) (msg := bs (hs0 ++ r.drop 5)) (rest := ByteArray.empty)
      (ne_ccs (Or.inr ht)) (by rw [open_pre, hc]; rfl) (Reads.refl _)
      (by simp only [preConn]; rw [ByteArray.append_empty, ← bs_append])
      (SessionP.is_message hw) hstep)
  rw [rec_bytes hr] at this
  exact ⟨_, this⟩

end Hrr

/-- A phase that failed before a version's client ran: the inbox's bounds (`HelloBound`), the dual
specification's refusal of a HelloRetryRequest, alternatives 12 and 13 in one, or an error of the
client's own. -/
theorem failed_refused {inst : provider.Provider P H K E D} {p : P} {cfg : Tls.Spec.ClientConfig Pk}
    {hD : Tls.Spec.Hello} {cfg12 : Tls.Spec.Tls12.Config12 Pk} {seen : List Std.U8} {w : Nat}
    {e : error.Error} (hf : FailInv inst p cfg hD seen w e) :
    HelloBound cfg hD seen e ∨ RefusedAt cfg hD cfg12 seen e ∨
      (∃ a, errAlert e = some a ∧ ∃ W hs0 r, seen = W ++ r ∧
        MsgAlt cfg (.waitSh hD) (bs (hs0 ++ r.drop 5)) a) ∨
      ∃ W hs0 r, seen = W ++ r ∧ RetryWhy inst p cfg hD (bs (hs0 ++ r.drop 5)) w e := by
  rcases hf with hw | ⟨W, hs0, r, seq, hseen, hp, hrun, hr, ht, hl, hw, hhrr, hk⟩
  · rcases failwhy_refused (cfg12 := cfg12) hw with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  rcases hk with ⟨a, ha, hst | halt⟩ | hloc
  · right; left
    obtain ⟨s, hrj⟩ := hrr_rejects hrun hr ht hl hw hst
    have hfm := first_message_at (msg := []) hp hr ht hl le_rfl (by
      rw [List.take_length]; exact hw) []
    rw [List.take_length, List.append_nil] at hfm
    have hch := Tls.Spec.Dual.retry_chooses13 hfm hhrr
    refine ⟨bs (W ++ r), ByteArray.empty, by rw [hseen, ByteArray.append_empty],
      Or.inl ⟨a, ha, rejects13 hch hrj⟩⟩
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, W, hs0, r, hseen, halt⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨W, hs0, r, hseen, hloc⟩))

/-- Alternative 14, `HelloStreamBound`, under its condition: when the inbox chose TLS 1.3 by an
`AltWhy13` rule and the octets have a first message (a HelloRetryRequest, say), the handshake
octets pass
`4 + 65535` in the record `r` that completes it. An ordinary HelloRetryRequest is retried
(`Ctx13`), never refused. -/
theorem alt_hrr {W hs0 r : List Std.U8} {ix : inbox.Inbox} (hp : Plain W hs0) {m : ByteArray}
    (halt : AltWhy13 W hs0 r ix) (hfm : Tls.Spec.Dual.firstMessage (bs (W ++ r)) = some m) :
    65535 + 4 < hs0.length + (r.drop 5).length := by
  rcases halt with ⟨hr, ht, hl, rfl, -⟩ | ⟨-, -, -, hb, -⟩
  · exfalso
    have hp' := Plain.snoc hp hr (Or.inr (Or.inl ht)) hl
    rw [if_neg (by omega), List.nil_append] at hp'
    rw [plain_none hp' (Or.inl (by simp))] at hfm
    cases hfm
  · exact hb

/-- Alternatives 7, 14, 16 and 18: the inbox chose TLS 1.3 by a rule `AltWhy13` names, and the
client is the specification's TLS 1.3 client at the 1.3 view `hV` of the first hello. -/
def Alt13 (cfg : Tls.Spec.ClientConfig Pk) (hV : Tls.Spec.Hello) (seen : List Std.U8) : Prop :=
  ∃ L z W hs0 r ix, seen = L ++ z ∧ L = W ++ r ∧ Plain W hs0 ∧ Pre cfg hV W hs0 ∧ AltWhy13 W hs0 r ix

/-- The octets after the whole records: nothing, or the start of a record that isn't all there. -/
def Tail13 (x : connection.Connection P H K E D) (post : List Std.U8) (b : ByteArray) : Prop :=
  (bs post = b ++ bs x.rx.val ∧ SessionP.Started x.rx.val) ∨ b = bs post

/-- The dual client `x` is the dual specification's client `st` after the server's octets `seen`,
of which the caller has read the application data `dlv`. `st` ran on `b`, every whole record of
`seen`, and the rest is the start of a record that isn't all there (`PartLen`, `Tail13`,
`Started12`). The phase's Rust state refines `st`: the inbox's octets and `WAIT_SH` before the
choice, `DrivenG` and `ConnSim` for TLS 1.3, `Driven12` for TLS 1.2. Alternatives 7, 14, 16 and 18
(`Alt13`) are TLS 1.3's client at the 1.3 view `hV` of the first hello. -/
def ViewAt (pinst : prf.PrfProvider P H K E D) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (cfg : Tls.Spec.ClientConfig Pk) (cfg12 : Tls.Spec.Tls12.Config12 Pk) (hV hD : Tls.Spec.Hello)
    (x : versions.dual.Core P V H K E D) (seen : List Std.U8) (dlv : ByteArray) :
    Tls.Spec.Connection ⊕ Tls.Spec.Tls12.Conn12 → Prop
  | .inl c =>
    (∃ hl a seq, x.phase = .Hello hl ∧ a ≤ seen.length ∧ PartLen (seen.drop a) ∧
      c = preConn hD seq hl.inbox.hs.val ∧
      Tls.Spec.Dual.Runs cfg hD cfg12 (bs (seen.take a)) (.inl c) ∧ dlv = ByteArray.empty) ∨
    (∃ conn sn h2 k0 c13 pre post b, x.phase = .Tls13 conn ∧ client.OwnedName.get x.server = ok sn ∧
      seen = pre ++ post ∧
      DrivenG true pinst.providerProviderInst Abs (coreEnv x sn) cfg h2 k0 conn c13 (bs post) dlv ∧
      Tail13 conn post b ∧
      ((ConnSim c13 c ∧ Tls.Spec.Dual.Runs cfg hD cfg12 (bs pre ++ b) (.inl c)) ∨
        (Alt13 cfg hV seen ∧ pre = [] ∧ h2 = hV ∧ c = c13 ∧ Tls.Spec.Run cfg hV b c)))
  | .inr c => ∃ conn sn o0 l0 b, x.phase = .Tls12 conn ∧ client.OwnedName.get x.server = ok sn ∧
      Driven12 pinst.providerProviderInst.RecordKeyInst Abs x.config.alpn cfg12 o0 l0 conn c
        (bs seen) dlv ∧
      ((bs seen = b ++ bs conn.rx.val ∧ Started12 conn.read.isSome conn.rx.val) ∨ b = bs seen) ∧
      Tls.Spec.Dual.Runs cfg hD cfg12 b (.inr c)

section

variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
  {cfg12 : Tls.Spec.Tls12.Config12 Pk} {auth : Tls.Spec.Authentication Pk}
  {rel : x509_verify.signature.PublicKey → Pk → Prop} {hV hD : Tls.Spec.Hello}

/-- Before the inbox chooses, the client is the dual specification's in its first `WAIT_SH`, after
the inbox's whole records. -/
theorem hello_runs {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    {hl : versions.dual.Hello P H K E D} (hph : x.phase = .Hello hl) :
    ∃ c, ViewAt pinst Abs cfg cfg12 hV hD x seen dlv (.inl c) := by
  obtain ⟨-, sn, -, -, -, hpi⟩ := hx
  rw [hph] at hpi
  obtain ⟨-, -, -, hrx, hdl, -, a, hu⟩ := hpi
  obtain ⟨seq, hrun⟩ := hu.pre.2
  refine ⟨preConn hD seq hl.inbox.hs.val, Or.inl ⟨hl, a, seq, hph, ?_, ?_, rfl, ?_, hdl⟩⟩
  · rw [← hrx]; exact hu.le
  · rw [← hrx]; exact hu.part
  · rw [← hrx]; exact ⟨none_chooses (plain_none hu.plain hu.pre.1), hrun⟩

theorem driven_run {inst : provider.Provider P H K E D} {env : handshake.Env P V} {h : Tls.Spec.Hello}
    {k0 : Nat} {x : connection.Connection P H K E D} {c : Tls.Spec.Connection} {post : List Std.U8}
    {dlv : ByteArray} (hd : DrivenG true inst Abs env cfg h k0 x c (bs post) dlv) :
    ∃ b, Tls.Spec.Run cfg h b c ∧ Tail13 x post b := by
  rcases hd.run with ⟨-, hst, -, -, b, hr, he⟩ | ⟨hr, -⟩
  · exact ⟨b, hr.run, Or.inl ⟨he, hst⟩⟩
  · exact ⟨bs post, hr.run, Or.inr rfl⟩

theorem tail_split {x : connection.Connection P H K E D} {post : List Std.U8} {b : ByteArray}
    (ht : Tail13 x post b) : ∃ y, bs post = b ++ y := by
  rcases ht with ⟨h, -⟩ | h
  · exact ⟨_, h⟩
  · exact ⟨ByteArray.empty, by rw [h, ByteArray.append_empty]⟩

/-- The TLS 1.3 client that the inbox chose is the dual specification's, or, when a rule of
`AltWhy13` chose, the specification's TLS 1.3 client at the 1.3 view of the first hello. -/
theorem tls13_runs {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    {c : connection.Connection P H K E D} (hph : x.phase = .Tls13 c)
    (hlive : ∀ e, c.phase ≠ .Failed e) :
    ∃ st, ViewAt pinst Abs cfg cfg12 hV hD x seen dlv (.inl st) := by
  obtain ⟨hsim, sn, hsn, -, -, hpi⟩ := hx
  rw [hph] at hpi
  obtain ⟨pre, post, h2, k0, hseen, hctx, -, hcho, ⟨c', hd⟩ | ⟨e, he, -⟩⟩ := hpi
  swap
  · exact absurd he (hlive e)
  obtain ⟨b, hr, htl⟩ := driven_run hd
  obtain ⟨y, hby⟩ := tail_split htl
  rcases hctx with ⟨rfl, rfl⟩ | ⟨hD2, hrun, hsim2, hret, m, hfm, hhrr⟩
  · rw [List.nil_append] at hseen
    subst hseen
    obtain ⟨L, z, hL, hc⟩ := hcho rfl
    rcases hc with hf | ⟨W, hs0, r, ix, hW, hp, hpre, halt⟩
    · rw [hL] at hby
      obtain ⟨hne, hch⟩ := hf.prefix hby
      rcases run_sim hsim hr with ⟨c2, hr2, hs2⟩ | hesc
      · refine ⟨c2, Or.inr ⟨c, sn, _, k0, c', [], _, b, hph, hsn, rfl, hd, htl, Or.inl ⟨hs2, ?_⟩⟩⟩
        rw [bs_nil, ByteArray.empty_append]
        exact ⟨hch, hr2⟩
      · exact absurd hesc hne
    · exact ⟨c', Or.inr ⟨c, sn, _, k0, c', [], _, b, hph, hsn, rfl, hd, htl,
        Or.inr ⟨⟨L, z, W, hs0, r, ix, hL, hW, hp, hpre, halt⟩, rfl, rfl, rfl, hr⟩⟩⟩
  · have hr2 : h2.retry.isSome = true := by rw [← hsim2.retry]; exact hret
    rcases run_sim hsim2 hr with ⟨c2, hrD, hs2⟩ | hesc
    · refine ⟨c2, Or.inr ⟨c, sn, h2, k0, c', pre, post, b, hph, hsn, hseen, hd, htl, Or.inl ⟨hs2, ?_,
        run_append hrun hrD⟩⟩⟩
      exact Tls.Spec.Dual.retry_chooses13 (first_mono hfm b) hhrr
    · exact absurd hesc (no_esc hr2)

theorem whole_unstarted {R t : List Std.U8} (hw : WholeRec R) (k : Bool) : ¬ Started12 k (R ++ t) := by
  have h5 := hw.1
  have hl := hw.2
  have e3 : (R ++ t)[3]! = R[3]! := get_app (by omega)
  have e4 : (R ++ t)[4]! = R[4]! := get_app (by omega)
  have hr : recordLen (R ++ t) = 5 + recLen R := by unfold recordLen recLen; rw [e3, e4]
  unfold Started12
  rintro (h | ⟨h, -⟩)
  · simp at h; omega
  · rw [hr] at h; simp at h; omega

theorem front_whole {W2 hs2 r z : List Std.U8} (hp : PlainC W2 hs2) (hr : WholeRec r) :
    ∃ R t, WholeRec R ∧ W2 ++ r ++ z = R ++ t := by
  cases hp with
  | nil => exact ⟨r, z, hr, by simp⟩
  | @cons R z' _ hR _ _ _ => exact ⟨R, z' ++ r ++ z, hR, by simp⟩

/-- The TLS 1.2 client that the inbox chose is the dual specification's. -/
theorem tls12_runs {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    {c : tls12.connection.Connection12 P H K E D} (hph : x.phase = .Tls12 c)
    (hlive : ∀ e, c.phase ≠ .Failed e) :
    ∃ st, ViewAt pinst Abs cfg cfg12 hV hD x seen dlv (.inr st) := by
  obtain ⟨-, sn, hsn, -, -, hpi⟩ := hx
  rw [hph] at hpi
  obtain ⟨L, z, W, hs0, r, hseen, hL, hp, hpart, hr, hfix, o0, l0, ⟨c', hd⟩ | ⟨e, he, -⟩⟩ := hpi
  swap
  · exact absurd he (hlive e)
  -- the run, and what follows it: nothing, or a partial record
  obtain ⟨b, ly, hrun, hby, hpar, htl⟩ : ∃ b ly, Tls.Spec.Tls12.Run12 cfg12 b c' ∧
      bs seen = b ++ bs ly ∧
      (ly = [] ∨ (∀ R t, WholeRec R → ly ≠ R ++ t) ∧ (c'.closed = true → ly = [])) ∧
      ((bs seen = b ++ bs c.rx.val ∧ Started12 c.read.isSome c.rx.val) ∨ b = bs seen) := by
    rcases hd.run with ⟨-, hst, hcl, -, b, hcnt, he⟩ | ⟨hcnt, -⟩
    · refine ⟨b, c.rx.val, hcnt.run, he, Or.inr ⟨fun R t hR heq => ?_, hcl⟩, Or.inl ⟨he, hst⟩⟩
      have := whole_unstarted hR c.read.isSome (t := t)
      rw [← heq] at this
      exact this hst
    · exact ⟨bs seen, [], hcnt.run, by simp, Or.inl rfl, Or.inr rfl⟩
  have hl := congrArg ofBA hby
  rw [ofBA_bs, ofBA_append, ofBA_bs, hseen] at hl
  refine ⟨c', c, sn, o0, l0, b, hph, hsn, hd, htl, ?_, hrun⟩
  rcases List.append_eq_append_iff.mp hl with ⟨a', hb, -⟩ | ⟨c2, hL2, hly⟩
  · rw [← bs_ofBA b, hb]; exact hfix a'
  · by_cases hc0 : c2 = []
    · subst hc0
      rw [List.append_nil] at hL2
      rw [← bs_ofBA b, ← hL2, ← List.append_nil L]; exact hfix []
    exfalso
    have hb2 : bs (W ++ r) = b ++ bs c2 := by rw [← hL, hL2, bs_append, bs_ofBA]
    obtain ⟨-, hq⟩ := plain_run12 hrun hpart hr _ (plainC_of hp) hb2
    have hne : ly ≠ [] := by rw [hly]; simp [hc0]
    rcases hpar with h0 | ⟨hnw, hcl⟩
    · exact hne h0
    rcases hq with hq | hq | ⟨-, W2, hs2, hp2, hy2, -⟩
    · exact hne (hcl hq)
    · apply hc0
      have := congrArg ByteArray.size hq
      rw [bs_size] at this
      simpa using this
    · have e2 : c2 = W2 ++ r := bs_inj _ _ hy2
      obtain ⟨R, t, hR, hRt⟩ := front_whole (z := z) hp2 hr
      apply hnw R t hR
      rw [hly, e2, hRt]

/-- The TLS 1.3 client that the dual client `x` runs from the hello `h2` after the octets `pre`,
having taken the `k0` change_cipher_spec records of `pre` before, refused a record of the octets `post` that
follow on its own, for the reason `OwnRec` gives. -/
def Own13 (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (x : versions.dual.Core P V H K E D) (cfg : Tls.Spec.ClientConfig Pk) (hV hD : Tls.Spec.Hello)
    (seen : List Std.U8) (e : error.Error) : Prop :=
  ∃ sn pre post h2 k0 n w, client.OwnedName.get x.server = ok sn ∧ seen = pre ++ post ∧
    Ctx13 cfg hV hD pre h2 ∧ CcsCount pre k0 ∧ n ≤ post.length ∧
    OwnRec inst vinst (coreEnv x sn) cfg h2 k0 (bs (post.take n)) w e

/-- A TLS 1.3 client that failed: the dual specification's refusal, alternatives 12 and 13, a
refusal of the client's own (`Own13`), or, when a rule of `AltWhy13` chose, the specification's TLS 1.3 client
at the 1.3 view of the first hello refuses. -/
theorem tls13_refused {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    {c : connection.Connection P H K E D} (hph : x.phase = .Tls13 c) {e : error.Error}
    (he : c.phase = .Failed e) :
    RefusedAt cfg hD cfg12 seen e ∨ AltAt cfg hD seen e ∨
      Own13 pinst.providerProviderInst vinst x cfg hV hD seen e ∨
      ∃ L z W hs0 r ix, seen = L ++ z ∧ L = W ++ r ∧ Plain W hs0 ∧ Pre cfg hV W hs0 ∧
        AltWhy13 W hs0 r ix ∧ ∃ sn n out0 io, client.OwnedName.get x.server = ok sn ∧
          FailedG true pinst.providerProviderInst vinst (coreEnv x sn) cfg hV 0 (bs (seen.take n))
            out0 io e := by
  obtain ⟨hsim, sn, hsn, -, -, hpi⟩ := hx
  rw [hph] at hpi
  obtain ⟨pre, post, h2, k0, hseen, hctx, hk0, hcho, ⟨c', hd⟩ | ⟨e', he', n, hn, out0, io, hf, -⟩⟩ := hpi
  · obtain ⟨st, ws, hl, -⟩ := hd.between.live
    rw [hl] at he; cases he
  rw [he] at he'
  injection he' with he'
  subst he'
  have mk : ∀ w, OwnRec pinst.providerProviderInst vinst (coreEnv x sn) cfg h2 k0 (bs (post.take n)) w e →
      Own13 pinst.providerProviderInst vinst x cfg hV hD seen e :=
    fun w h => ⟨sn, pre, post, h2, k0, n, w, hsn, hseen, hctx, hk0, hn, h⟩
  have hsplit : bs post = bs (post.take n) ++ bs (post.drop n) := by
    rw [← bs_append, List.take_append_drop]
  have hk := hf.2
  rcases hctx with ⟨rfl, rfl⟩ | ⟨hD2, hrun, hsim2, hret, m, hfm, hhrr⟩
  · rw [List.nil_append] at hseen
    subst hseen
    obtain ⟨L, z, hL, hc⟩ := hcho rfl
    rcases hc with hfx | ⟨W, hs0, r, ix, hW, hp, hpre, halt⟩
    swap
    · exact Or.inr (Or.inr (Or.inr ⟨L, z, W, hs0, r, ix, hL, hW, hp, hpre, halt, sn, n, out0, io, hsn,
        by rw [hk0.nil_eq] at hf; exact hf⟩))
    have hpre' : bs (L ++ z) = bs (seen.take n) ++ bs (seen.drop n) := by rw [← hL]; exact hsplit
    obtain ⟨hne, hch⟩ := hfx.prefix hpre'
    rcases hk with ⟨a, s, ws, o, ha, hrj, -⟩ | ⟨d, code, hed, hcode, hends⟩ | hown
    · rcases hrj with hrj | ⟨hrj, -⟩
      · rcases rejects_sim hsim hrj with ⟨s', hr'⟩ | hesc | halt
        · exact Or.inl ⟨_, _, hsplit, Or.inl ⟨a, ha, rejects13 hch hr'⟩⟩
        · exact absurd hesc hne
        · exact Or.inr (Or.inl ⟨_, _, a, hsplit, ha, hch, halt⟩)
      · exact absurd (hrr_esc hrj) hne
    · rcases ends_sim hsim hends with hen | hesc
      · exact Or.inl ⟨_, _, hsplit, Or.inr ⟨d, code, hed, hcode, ends13 hch hen⟩⟩
      · exact absurd hesc hne
    · obtain ⟨w, -, hown⟩ := hown
      exact Or.inr (Or.inr (Or.inl (mk w hown)))
  · have hr2 : h2.retry.isSome = true := by rw [← hsim2.retry]; exact hret
    have hsp : bs seen = (bs pre ++ bs (post.take n)) ++ bs (post.drop n) := by
      rw [hseen, bs_append, hsplit, ByteArray.append_assoc]
    have hch : Tls.Spec.Dual.chooses12 (bs pre ++ bs (post.take n)) = false :=
      Tls.Spec.Dual.retry_chooses13 (first_mono hfm _) hhrr
    rcases hk with ⟨a, s, ws, o, ha, hrj, -⟩ | ⟨d, code, hed, hcode, hends⟩ | hown
    · rcases hrj with hrj | ⟨hrj, -⟩
      · rcases rejects_sim hsim2 hrj with ⟨s', hr'⟩ | hesc | halt
        · exact Or.inl ⟨_, _, hsp, Or.inl ⟨a, ha, rejects13 hch (rejects_append hrun hr')⟩⟩
        · exact absurd hesc (no_esc hr2)
        · exact Or.inr (Or.inl ⟨_, _, a, hsp, ha, hch, alt_append hrun halt⟩)
      · exact absurd (hrr_esc hrj) (no_esc hr2)
    · rcases ends_sim hsim2 hends with hen | hesc
      · exact Or.inl ⟨_, _, hsp, Or.inr ⟨d, code, hed, hcode, ends13 hch (ends_append hrun hen)⟩⟩
      · exact absurd hesc (no_esc hr2)
    · obtain ⟨w, -, hown⟩ := hown
      exact Or.inr (Or.inr (Or.inl (mk w hown)))

/-- A TLS 1.2 client that failed: the dual specification's refusal, one of the cases `Alt12`
names, or alternative 19, `Tls12RefusalBeforeServerHello`: the TLS 1.2 client refuses octets
`seen.take n` that end before the record that completes the first message, a ServerHello that
chooses TLS 1.2. The dual specification takes such octets as TLS 1.3's, since they choose no
version yet; the octets that the client holds choose TLS 1.2, and its TLS 1.2 client refuses them
as `Failing12` says. -/
theorem tls12_refused {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    {c : tls12.connection.Connection12 P H K E D} (hph : x.phase = .Tls12 c) {e : error.Error}
    (he : c.phase = .Failed e) :
    RefusedAt cfg hD cfg12 seen e ∨
      (∃ sn n l0 w0 full, client.OwnedName.get x.server = ok sn ∧ n ≤ seen.length ∧
        Alt12 (Ske12P.Why12 pinst.providerProviderInst vinst (coreEnv x sn)) cfg12 l0 w0
          (bs (seen.take n)) e full) ∨
      ∃ sn L z n, client.OwnedName.get x.server = ok sn ∧ seen = L ++ z ∧ n < L.length ∧
        (∀ y : List Std.U8, Tls.Spec.Dual.chooses12 (bs (L ++ y)) = true) ∧
        ∃ x1 : tls12.connection.Connection12 P H K E D, ∃ l0 w0,
          Failing12 (Ske12P.Why12 pinst.providerProviderInst vinst (coreEnv x sn))
            pinst.providerProviderInst.RecordKeyInst cfg12 l0 w0 (bs (seen.take n)) x1 e := by
  obtain ⟨-, sn, hsn, -, -, hpi⟩ := hx
  rw [hph] at hpi
  obtain ⟨L, z, W, hs0, r, hseen, hL, hp, hpart, hr, hfix, o0, l0, ⟨c', hd⟩ | ⟨e', he', n, hn, x1, hf⟩⟩ := hpi
  · obtain ⟨st, hl, -⟩ := hd.between.live
    rw [hl] at he; cases he
  rw [he] at he'
  injection he' with he'
  subst he'
  by_cases hnL : L.length ≤ n
  · have ht : seen.take n = L ++ z.take (n - L.length) := by
      rw [hseen, List.take_append, List.take_of_length_le hnL]
    have hch : Tls.Spec.Dual.chooses12 (bs (seen.take n)) = true := by rw [ht]; exact hfix _
    have hsplit : bs seen = bs (seen.take n) ++ bs (seen.drop n) := by
      rw [← bs_append, List.take_append_drop]
    obtain ⟨-, -, hk⟩ := hf
    rcases hk with ⟨a, s, ha, hrj⟩ | ⟨d, code, hed, hcode, hends⟩ | ⟨full, halt⟩
    · exact Or.inl ⟨_, _, hsplit, Or.inl ⟨a, ha, by
        unfold Tls.Spec.Dual.Rejects; rw [hch]; exact ⟨s, hrj⟩⟩⟩
    · exact Or.inl ⟨_, _, hsplit, Or.inr ⟨d, code, hed, hcode, by
        unfold Tls.Spec.Dual.Ends; rw [hch]; exact hends⟩⟩
    · exact Or.inr (Or.inl ⟨sn, n, l0, _, full, hsn, hn, halt⟩)
  · exact Or.inr (Or.inr ⟨sn, L, z, n, hsn, hseen, by omega, hfix, x1, l0, _, hf⟩)

end

/-- The client failed with `e` after the octets `seen`: the dual specification refuses them, or a
named alternative holds. -/
def Refused (I : provider.RecordKey K) (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (x : versions.dual.Core P V H K E D)
    (cfg : Tls.Spec.ClientConfig Pk) (hV hD : Tls.Spec.Hello) (cfg12 : Tls.Spec.Tls12.Config12 Pk)
    (seen : List Std.U8) (e : error.Error) : Prop :=
  RefusedAt cfg hD cfg12 seen e ∨ AltAt cfg hD seen e ∨ Own13 inst vinst x cfg hV hD seen e ∨
    (Alt13 cfg hV seen ∧ ∃ sn n out0 io, client.OwnedName.get x.server = ok sn ∧
      FailedG true inst vinst (coreEnv x sn) cfg hV 0 (bs (seen.take n)) out0 io e) ∨
    (∃ sn n l0 w0 full, client.OwnedName.get x.server = ok sn ∧ n ≤ seen.length ∧
      Alt12 (Ske12P.Why12 inst vinst (coreEnv x sn)) cfg12 l0 w0 (bs (seen.take n)) e full) ∨
    (∃ sn L z n, client.OwnedName.get x.server = ok sn ∧ seen = L ++ z ∧ n < L.length ∧
      (∀ y : List Std.U8, Tls.Spec.Dual.chooses12 (bs (L ++ y)) = true) ∧
      ∃ x1 : tls12.connection.Connection12 P H K E D, ∃ l0 w0,
        Failing12 (Ske12P.Why12 inst vinst (coreEnv x sn)) I cfg12 l0 w0 (bs (seen.take n)) x1 e) ∨
    HelloBound cfg hD seen e ∨
    (∃ a, errAlert e = some a ∧ ∃ W hs0 r, seen = W ++ r ∧
      MsgAlt cfg (.waitSh hD) (bs (hs0 ++ r.drop 5)) a) ∨
    (∃ W hs0 r w, seen = W ++ r ∧ RetryWhy inst x.provider cfg hD (bs (hs0 ++ r.drop 5)) w e)

section

variable {pinst : prf.PrfProvider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Tls.Spec.ClientConfig Pk}
  {cfg12 : Tls.Spec.Tls12.Config12 Pk} {auth : Tls.Spec.Authentication Pk}
  {rel : x509_verify.signature.PublicKey → Pk → Prop} {hV hD : Tls.Spec.Hello}

/-- A client that hasn't failed is the dual specification's client after the octets
(`ViewAt`). -/
theorem inv_accepted {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv)
    (hnf : ∀ e, ¬ FailsWith x.phase e) : ∃ st, ViewAt pinst Abs cfg cfg12 hV hD x seen dlv st := by
  cases hph : x.phase with
  | Hello hl => obtain ⟨c, h⟩ := hello_runs hx hph; exact ⟨_, h⟩
  | Tls13 c =>
    rw [hph] at hnf
    obtain ⟨st, h⟩ := tls13_runs hx hph hnf; exact ⟨_, h⟩
  | Tls12 c =>
    rw [hph] at hnf
    obtain ⟨st, h⟩ := tls12_runs hx hph hnf; exact ⟨_, h⟩
  | Failed e o => rw [hph] at hnf; exact absurd rfl (hnf e)
  | Closed _ =>
    obtain ⟨-, sn, -, -, -, hpi⟩ := hx
    rw [hph] at hpi; exact hpi.elim

/-- A client that failed with `e` refused the octets as `Refused` says. -/
theorem inv_refused {x : versions.dual.Core P V H K E D} {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD x seen dlv) {e : error.Error}
    (hf : FailsWith x.phase e) :
    Refused pinst.providerProviderInst.RecordKeyInst pinst.providerProviderInst vinst x cfg hV hD cfg12
      seen e := by
  cases hph : x.phase with
  | Hello hl => rw [hph] at hf; exact hf.elim
  | Closed _ => rw [hph] at hf; exact hf.elim
  | Tls13 c =>
    rw [hph] at hf
    rcases tls13_refused hx hph hf with h | h | h | ⟨L, z, W, hs0, r, ix, k1, k2, k3, k4, k5, k6⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨L, z, W, hs0, r, ix, k1, k2, k3, k4, k5⟩, k6⟩)))
  | Tls12 c =>
    rw [hph] at hf
    rcases tls12_refused hx hph hf with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  | Failed e' o =>
    rw [hph] at hf
    change e' = e at hf
    subst hf
    obtain ⟨-, sn, -, -, -, hpi⟩ := hx
    rw [hph] at hpi
    obtain ⟨w, hfi, -⟩ := hpi
    rcases failed_refused (cfg12 := cfg12) hfi with h | h | h | ⟨W, hs0, r, hs, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨W, hs0, r, w, hs, h⟩)))))))

/-- `Client::input` of the client that `with_tls12` made, on the server's octets in pieces of any
length. Outside the named alternatives, what the client takes the dual specification's client
takes, and what it refuses the dual specification refuses. -/
theorem input_collect (hguard : VersionsP.DitReturns) {d : versions.dual.Dual P V H K E D}
    {seen : List Std.U8} {dlv : ByteArray}
    (hx : CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD d.core seen dlv) (data : Slice Std.U8) :
    versions.Client.input pinst vinst ⟨.Dual d⟩ data ⦃ y => ∃ d', y.2 = ⟨.Dual d'⟩ ∧
      match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧
          CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD d'.core (seen ++ data.val.take n.val) dlv ∧
          ∃ st, ViewAt pinst Abs cfg cfg12 hV hD d'.core (seen ++ data.val.take n.val) dlv st
      | .Err e => ∃ n ≤ data.val.length,
          CoreInv pinst vinst Abs cfg cfg12 auth rel hV hD d'.core (seen ++ data.val.take n) dlv ∧
          Refused pinst.providerProviderInst.RecordKeyInst pinst.providerProviderInst vinst d'.core cfg hV hD
            cfg12 (seen ++ data.val.take n) e ⦄ := by
  apply WP.spec_mono (input_dual_spec hguard hx data)
  rintro ⟨r, y⟩ ⟨d', hd', hy⟩
  refine ⟨d', hd', ?_⟩
  cases r with
  | Ok n =>
    obtain ⟨hnf, hn, -, hinv⟩ := hy
    exact ⟨hn, hinv, inv_accepted hinv hnf⟩
  | Err e =>
    obtain ⟨hfw, n, hn, hinv⟩ := hy
    exact ⟨n, hn, hinv, inv_refused hinv hfw⟩


end

/-- A record header of a type that no plaintext record has fixes TLS 1.3, so `Fixed13` is not
vacuous. -/
example (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) :
    Fixed13 cfg h [0#u8, 3#u8, 3#u8, 0#u8, 0#u8] := by
  have := header_all (W := []) (hs0 := []) (r := [0#u8, 3#u8, 3#u8, 0#u8, 0#u8]) Plain.nil
    (Or.inl (by decide)) (by decide) (by unfold typeOk recType; decide)
  exact fixed_none (fun y => by simpa using this y)

end TlsClient.DualP
