import TlsClient.Proofs.Step12

/-!
# The TLS 1.2 client's handshake messages (RFC 5246 sections 6.2.1 and 7.4)

`Connection12::message` takes one whole message as `clientStep12` does, and
`Connection12::messages` the whole messages at the front of the handshake octets as
`Tls.Spec.Tls12.Reads12` does. The Rust stops at two bounds the specification doesn't have: 64
messages in one record, and a message whose body is over 65535 octets.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.Msgs12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P TlsClient.SessionP
  TlsClient.Ccs12P TlsClient.MessageP TlsClient.Send12P TlsClient.Hello12P TlsClient.Cert12P
  TlsClient.Ske12P TlsClient.Flight12P TlsClient.ScheduleP TlsClient.MachineP TlsClient.Offer12P
  TlsClient.SuiteP TlsClient.PrfP TlsClient.Dispatch12P TlsClient.Step12P
open Tls.Spec.Tls12 (RecordAead Session12 Sent12 Accepted Config12 clientStep12 Conn12 Reads12)

variable {P V H K E D H' K' E' D' Pk : Type} {F : error.Error → Prop}

/-- The laws of the provider, the authenticator and the machine that the client's handshake
theorems take. -/
structure Laws12 (inst : prf.PrfProvider P H K E D) (vinst : verify.Authenticator V P H' K' E' D')
    (env : handshake.Env P V) (Abs : suite.HashAlg → List Std.U8 → H → Prop) (cfg : Config12 Pk)
    (rel : x509_verify.signature.PublicKey → Pk → Prop) : Prop where
  dit : DitHolds
  hash : HashLaw inst.providerProviderInst env.p Abs
  gen : GenLaw inst.providerProviderInst env.p
  auth : AuthLaw12 inst.providerProviderInst vinst env cfg.auth rel
  prf : PrfLaw inst env.p
  key : KeyLaw12 inst.providerProviderInst env.p

/-- `c` with its phase set aside: what a message changes besides the state. -/
def unphased (c : tls12.connection.Connection12 P H K E D) : tls12.connection.Connection12 P H K E D :=
  { c with phase := .Closed }

theorem sent_frame {I : provider.RecordKey K} {s' : Session12}
    {a b : tls12.connection.Connection12 P H K E D} {sent : Sent12}
    (h : SentBy I s' a b sent) (hcap : a.out.val.length ≤ outCap) (hw : WriteRep I a) :
    b.out.val.length ≤ outCap ∧ WriteRep I b ∧
      b = { a with out := b.out, write := b.write, pending_read := b.pending_read } := by
  cases sent with
  | nothing => cases h; exact ⟨hcap, hw, rfl⟩
  | flight f =>
    cases s' <;> simp only [SentBy] at h <;> try exact h.elim
    obtain ⟨h1, h2, -, -, -, ⟨w, hw', hp⟩, -⟩ := h
    refine ⟨h1, fun w' hw2 => ?_, h2⟩
    rw [hw'] at hw2; cases hw2
    exact ⟨_, _, _, _, _, hp⟩
  | noRenegotiation =>
    obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨h1, h3, ?_⟩
    rw [h2]

/-- `b` is `a` but for the state, the output and the keys. -/
def Framed (a b : tls12.connection.Connection12 P H K E D) : Prop :=
  b = { a with phase := b.phase, out := b.out, write := b.write, pending_read := b.pending_read }

/-- What `message` gives on the whole message `msg` from the session `s`. -/
def MsgOk12 (F : error.Error → Prop) (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk)
    (self : tls12.connection.Connection12 P H K E D) (s : Session12) (msg : Slice Std.U8)
    (x : core.result.Result Unit error.Error × tls12.connection.Connection12 P H K E D) : Prop :=
  x.2.out.val.length ≤ outCap ∧ WriteRep I x.2 ∧
  Framed self x.2 ∧
  match x.1 with
  | .Ok _ => ∃ st' fresh s' sent, x.2.phase = .Live st' ∧
      clientStep12 cfg fresh s (bs msg.val) = .ok (s', sent) ∧
      StateRep12 Abs alpn cfg self.offer st' s' ∧ SentBy I s' (unphased self) (unphased x.2) sent
  | .Err e => ((∃ fresh a, clientStep12 cfg fresh s (bs msg.val) = .error a ∧ errAlert e = some a) ∧
        x.2.out = self.out ∧ x.2.write = self.write ∧ x.2.pending_read = self.pending_read) ∨
      ∃ full, MsgAlt12 cfg F s (bs msg.val) self.out.val.length e full

theorem message12_spec {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} (law : Laws12 inst vinst env Abs cfg rel)
    (self : tls12.connection.Connection12 P H K E D) {st : tls12.handshake.State12 P H K E D}
    (hph : self.phase = .Live st) {s : Session12}
    (hrep : StateRep12 Abs env.config.alpn cfg self.offer st s)
    (hout : self.out.val.length ≤ outCap) (hwr : WriteRep inst.providerProviderInst.RecordKeyInst self)
    (hcfg : CfgRep12 cfg env.config.alpn self.offer)
    (msg : Slice Std.U8) (h4 : 4 ≤ msg.length) (hmax : msg.length ≤ 4 + 65535) :
    tls12.connection.Connection12.message inst vinst self env msg ⦃ x =>
      MsgOk12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg self s msg x ⦄ := by
  unfold tls12.connection.Connection12.message
  rw [hph]
  simp only [core.mem.replace]
  change Std.bind (tls12.connection.Connection12.dispatch inst vinst (unphased self) env st msg) _ ⦃ _ ⦄
  step with dispatch_step12 law.dit law.hash law.gen law.auth law.prf law.key (unphased self) hout
    hwr hcfg st s hrep msg h4 hmax as ⟨r, c1, hx⟩
  simp only [StepOut12] at hx
  cases r with
  | Ok st' =>
    obtain ⟨fresh, s', sent, h1, h2, h3⟩ := hx
    obtain ⟨f1, f2, f3⟩ := sent_frame h3 hout hwr
    question
    refine ⟨f1, fun w hw => f2 w hw, ?_, st', fresh, s', sent, rfl, h1, h2, ?_⟩
    · rw [f3]; rfl
    · have : unphased { c1 with phase := tls12.connection.Phase12.Live st' } = c1 := by
        rw [f3]; rfl
      rw [this]; exact h3
  | Err e =>
    question
    rcases hx with ⟨rfl, h | h⟩ | ⟨h, f1, f3, f2⟩
    · exact ⟨hout, hwr, rfl, Or.inl ⟨h, rfl, rfl, rfl⟩⟩
    · exact ⟨hout, hwr, rfl, Or.inr h⟩
    · refine ⟨f1, f2 hwr, ?_, Or.inr h⟩
      rw [f3]; rfl

/-! ## The specification's steps -/

theorem step_keys {cfg : Config12 Pk} {fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey}
    {s s' : Session12} {msg : ByteArray} {sent : Sent12}
    (h : clientStep12 cfg fresh s msg = .ok (s', sent)) :
    s'.readKeys = s.readKeys ∧ (s'.waitingCcs = true → s.waitingCcs = false →
      ∃ acc f t, s' = .waitChangeCipherSpec acc f t ∧ sent = .flight f) ∧
      (s.waitingCcs = true → s' = s ∧ sent = .nothing) := by
  cases s <;> simp only [clientStep12] at h <;> split_ifs at h <;>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h <;>
    (repeat' split at h) <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> simp_all [Session12.readKeys, Session12.waitingCcs]

/-- The server's keys that the client holds for its ChangeCipherSpec in session `s`. -/
def PendingRep (I : provider.RecordKey K) (s : Session12)
    (pr : Option (tls12.record.Protection12 K)) : Prop :=
  ∀ acc f t, s = .waitChangeCipherSpec acc f t → ∃ p, pr = some p ∧
    ProtRep12 I (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
      (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).serverKey
      (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).serverIv
      (bs (List.replicate (Tls.Spec.Tls12.suiteAead acc.cipherSuite).recordIvLength 0#u8)) 0 p

/-- The flight whose client keys the client writes under in session `s`: from its flight on. -/
def keySel : Session12 → Option (Tls.Spec.Tls12.Accepted × Tls.Spec.Tls12.Flight)
  | .waitChangeCipherSpec acc f _ | .waitFinished acc f _ | .connected acc f => some (acc, f)
  | _ => none

/-- The client's write state in session `s`: none before its flight, then RFC 5246 section 6.3's
`client_write_key` and `client_write_IV` of the flight's key block (and, for AES-GCM, the octets
its explicit nonces start from), at some sequence number. -/
def WriteKeys12 (I : provider.RecordKey K) (s : Session12)
    (w : Option (tls12.record.Protection12 K)) : Prop :=
  match keySel s with
  | some (acc, f) => ∃ p seq, w = some p ∧ ProtRep12 I (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
      (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
      (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
      (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq p
  | none => w = none

theorem step_sel {cfg : Config12 Pk} {fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey}
    {s s' : Session12} {msg : ByteArray} {sent : Sent12}
    (h : clientStep12 cfg fresh s msg = .ok (s', sent)) :
    ((sent = .nothing ∨ sent = .noRenegotiation) → keySel s' = keySel s) ∧
      ∀ f, sent = .flight f → ∃ acc t, s' = .waitChangeCipherSpec acc f t := by
  cases s <;> simp only [clientStep12] at h <;> split_ifs at h <;>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h <;>
    (repeat' split at h) <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> simp_all [keySel]

/-! ## What the client sends -/

/-- The connection's output and keys. -/
abbrev Outs (K : Type) := alloc.vec.Vec Std.U8 × Option (tls12.record.Protection12 K) ×
  Option (tls12.record.Protection12 K)

def outs (c : tls12.connection.Connection12 P H K E D) : Outs K := (c.out, c.write, c.pending_read)

def withOuts (c : tls12.connection.Connection12 P H K E D) (o : Outs K) :
    tls12.connection.Connection12 P H K E D :=
  { c with out := o.1, write := o.2.1, pending_read := o.2.2 }

/-- The output and keys go from `o` to `o'` by sending `l`, in order, as the specification's
`sent` has it. -/
inductive Emits (P H E D : Type) (I : provider.RecordKey K) :
    Outs K → Outs K → List Sent12 → Prop where
  | nil (o : Outs K) : Emits P H E D I o o []
  | snoc {o o1 o2 : Outs K} {l : List Sent12} {s' : Session12} {sent : Sent12}
      (h : Emits P H E D I o o1 l)
      (hs : ∀ (c : tls12.connection.Connection12 P H K E D),
        SentBy I s' (withOuts c o1) (withOuts c o2) sent) : Emits P H E D I o o2 (l ++ [sent])
  /-- The server's ChangeCipherSpec makes the held keys current: nothing is sent. -/
  | ccs {o o1 : Outs K} {l : List Sent12} (h : Emits P H E D I o o1 l) :
      Emits P H E D I o (o1.1, o1.2.1, none) l

/-- Every step of `l` sends nothing. -/
def Quiet (l : List Sent12) : Prop := ∀ x ∈ l, x = .nothing

/-- The specification sends nothing from `a` to `b`. -/
def QuietAfter (a b : List Sent12) : Prop := ∀ l, b = a ++ l → Quiet l

/-- Steps that send nothing leave the output as it was. -/
theorem emits_quiet_out {I : provider.RecordKey K} {o o' : Outs K} {l : List Sent12}
    (h : Emits P H E D I o o' l) (hl : Quiet l) (x : tls12.connection.Connection12 P H K E D) :
    o'.1 = o.1 := by
  induction h with
  | nil => rfl
  | @snoc o1 o2 l s' sent _ hs ih =>
    have h1 : sent = Sent12.nothing := hl _ (List.mem_append_right _ (List.mem_singleton_self _))
    have h2 := hs x
    rw [h1] at h2
    have h3 : o2.1 = o1.1 := congrArg tls12.connection.Connection12.out h2
    rw [h3]; exact ih (fun y hy => hl y (List.mem_append_left _ hy))
  | ccs _ ih => exact ih hl

theorem sent_transfer {I : provider.RecordKey K} {s' : Session12}
    {a b : tls12.connection.Connection12 P H K E D} {sent : Sent12} (h : SentBy I s' a b sent)
    (c : tls12.connection.Connection12 P H K E D) :
    SentBy I s' (withOuts c (outs a)) (withOuts c (outs b)) sent := by
  cases sent with
  | nothing => cases h; rfl
  | flight f =>
    cases s' <;> simp only [SentBy] at h ⊢ <;> try exact h.elim
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, rfl, h3⟩
  | noRenegotiation =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hp : b.pending_read = a.pending_read := by rw [h2]
    refine ⟨h1, by simp only [withOuts, outs, hp], fun w hw => h3 w hw, ?_, h5⟩
    rcases h4 with h4 | ⟨r, hr, ho⟩
    · exact Or.inl h4
    · exact Or.inr ⟨r, hr, ho⟩

/-- What the Rust queues for a step keeps the write state that the step's session has. -/
theorem wkeys_sent {I : provider.RecordKey K} {s s' : Session12}
    {a b : tls12.connection.Connection12 P H K E D} {sent : Sent12}
    (hk : WriteKeys12 I s a.write) (hs : SentBy I s' a b sent)
    (hsel : ((sent = .nothing ∨ sent = .noRenegotiation) → keySel s' = keySel s) ∧
      ∀ f, sent = .flight f → ∃ acc t, s' = .waitChangeCipherSpec acc f t) :
    WriteKeys12 I s' b.write := by
  cases sent with
  | nothing =>
    have hb : b = a := hs
    subst hb
    unfold WriteKeys12 at hk ⊢
    rw [hsel.1 (Or.inl rfl)]; exact hk
  | flight f =>
    obtain ⟨acc, t, rfl⟩ := hsel.2 f rfl
    obtain ⟨-, -, _, -, -, ⟨w, hw, hp⟩, -⟩ := hs
    exact ⟨w, 1, hw, hp⟩
  | noRenegotiation =>
    obtain ⟨-, -, -, -, k1, k2⟩ := hs
    unfold WriteKeys12 at hk ⊢
    rw [hsel.1 (Or.inr rfl)]
    cases hks : keySel s with
    | none => simp only [hks] at hk; exact k2 hk
    | some af =>
      obtain ⟨acc, f⟩ := af
      simp only [hks] at hk ⊢
      obtain ⟨p, seq, hp, hr⟩ := hk
      exact k1 _ _ _ _ _ p hp hr

/-! ## The messages of a record -/

/-- Section 7.4: the 24-bit length at the front of `p` says more than the 65535 octets the client
takes in a message. -/
def HeaderTooLong (p : ByteArray) : Prop :=
  4 ≤ p.size ∧ 65535 < p[1]!.toNat * 65536 + p[2]!.toNat * 256 + p[3]!.toNat

/-- `message_len_spec`, with the condition of its error. -/
theorem message_len_exact (hs : Slice Std.U8) :
    tls12.connection.message_len hs ⦃ r => match r with
      | .Ok none => Tls.Spec.IsPartial (bs hs.val) ∧
          (4 ≤ hs.val.length → hs.val.length < 4 + 65535)
      | .Ok (some n) => 4 ≤ n.val ∧ n.val ≤ hs.val.length ∧ n.val ≤ 4 + 65535 ∧
          Whole (hs.val.take n.val)
      | .Err e => e = .Bound .UnexpectedMessage .HandshakeMessage ∧ HeaderTooLong (bs hs.val) ⦄ := by
  unfold tls12.connection.message_len
  have g : ∀ i : Std.Usize, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) hs i =
      ok (hs.val[i.val]?) := by
    intro i
    simp only [core.slice.Slice.get, core.slice.index.Usize.get]
    rw [Slice.getElem?_Usize_eq]
  have hlv : (Slice.len hs).val = hs.val.length := by rw [Slice.len_val]
  simp only [g, bind_ok]
  by_cases h4 : 4 ≤ hs.val.length
  swap
  · have h3 : hs.val[(3#usize : Std.Usize).val]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [h3]
    have post : Tls.Spec.IsPartial (bs hs.val) ∧ (4 ≤ hs.val.length → hs.val.length < 4 + 65535) :=
      ⟨Or.inl (by rw [bs_size]; omega), fun h => by omega⟩
    split <;> (try split) <;> simp only [WP.spec_ok] <;> exact post
  have pick : ∀ i : Std.Usize, i.val < hs.val.length → ∃ a, hs.val[i.val]? = some a ∧
      hs.val[i.val]! = a := fun i hi =>
    ⟨_, List.getElem?_eq_getElem hi, getElem!_pos hs.val i.val hi⟩
  obtain ⟨a1, ha1, e1⟩ := pick 1#usize (by simp; omega)
  obtain ⟨a2, ha2, e2⟩ := pick 2#usize (by simp; omega)
  obtain ⟨a3, ha3, e3⟩ := pick 3#usize (by simp; omega)
  rw [ha1, ha2, ha3]
  simp only [show (1#usize : Std.Usize).val = 1 from rfl, show (2#usize : Std.Usize).val = 2 from rfl,
    show (3#usize : Std.Usize).val = 3 from rfl] at e1 e2 e3
  dsimp only
  simp only [lift, bind_ok]
  step as ⟨i3, hi3⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step as ⟨i6, hi6⟩
  · rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have hb := be24_val a1 a2 a3 i3 i6 (by rw [hi3]; simp) (by rw [hi6]; simp)
  generalize ((i3 ||| i6) ||| core.convert.num.FromUsizeU8.from a3) = body at hb ⊢
  have hb : body.val = hs.val[1]!.val * 65536 + hs.val[2]!.val * 256 + hs.val[3]!.val := by
    rw [hb, e1, e2, e3]
  by_cases hbig : body > messages.MAX_HANDSHAKE_MESSAGE
  · rw [ite_of_pos hbig, WP.spec_ok]
    have hbig : messages.MAX_HANDSHAKE_MESSAGE.val < body.val := hbig
    rw [max_message] at hbig
    refine ⟨rfl, by rw [bs_size]; exact h4, ?_⟩
    rw [bs_get _ _ (by omega), bs_get _ _ (by omega), bs_get _ _ (by omega)]
    omega
  rw [ite_of_neg hbig]
  have hbig : ¬ messages.MAX_HANDSHAKE_MESSAGE.val < body.val := hbig
  rw [max_message] at hbig
  have hh : tls12.messages.HANDSHAKE_HEADER_LEN.val = 4 := by simp [tls12.messages.HANDSHAKE_HEADER_LEN]
  step as ⟨n, hn⟩
  rw [hh] at hn
  by_cases hshort : Slice.len hs < n
  · rw [ite_of_pos hshort, WP.spec_ok]
    have hshort : (Slice.len hs).val < n.val := hshort
    rw [hlv] at hshort
    refine ⟨Or.inr ?_, fun _ => by omega⟩
    rw [bs_get _ _ (by omega), bs_get _ _ (by omega), bs_get _ _ (by omega), bs_size]
    omega
  · rw [ite_of_neg hshort, WP.spec_ok]
    have hshort : ¬ (Slice.len hs).val < n.val := hshort
    rw [hlv] at hshort
    refine ⟨by omega, by omega, by omega, ⟨by simp; omega, ?_⟩⟩
    have g : ∀ i, i < 4 → (hs.val.take n.val)[i]! = hs.val[i]! := fun i hi => by
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega), List.getElem_take]
    rw [g 1 (by omega), g 2 (by omega), g 3 (by omega), List.length_take]
    omega

theorem from_get (s : Slice Std.U8) (a : Std.Usize) (h : a.val ≤ s.val.length) :
    ∃ t, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
      { start := a } = ok (some t) ∧ t.val = s.val.drop a.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  rw [if_pos (by scalar_tac)]
  exact ⟨_, rfl, by simp [Slice.drop]⟩

theorem to_get (s : Slice Std.U8) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ t, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
      { «end» := n } = ok (some t) ∧ t.val = s.val.take n.val := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get]
  rw [if_pos (by scalar_tac)]
  exact ⟨_, rfl, by simp [Slice.from_val, List.slice]⟩

theorem unwrap_some (t : Slice Std.U8) :
    core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault Std.U8) (some t) =
      ok t := rfl

/-- The connection in the middle of a record's messages is the specification's `c`, reached from
`c0` by the messages that sent `l`. -/
def Amid12 (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk) (c0 : Conn12)
    (x0 x : tls12.connection.Connection12 P H K E D) (c : Conn12) : Prop :=
  Reads12 cfg c0 c ∧ Framed x0 x ∧ x.out.val.length ≤ outCap ∧ WriteRep I x ∧
    PendingRep I c.session x.pending_read ∧ WriteKeys12 I c.session x.write ∧
    (∃ l, c.sent = c0.sent ++ l ∧ Emits P H E D I (outs x0) (outs x) l) ∧
    ∃ st, x.phase = .Live st ∧ StateRep12 Abs alpn cfg x0.offer st c.session

/-- Why `messages` stops: the specification refuses the next message, or the Rust does
(`MsgAlt12`), or one of the two bounds. -/
def MsgsErr12 (F : error.Error → Prop) (cfg : Config12 Pk) (c0 : Conn12) (out0 : Nat) (e : error.Error) : Prop :=
  (∃ c msg rest, Reads12 cfg c0 c ∧ c.pending = msg ++ rest ∧ Tls.Spec.IsMessage msg ∧
    ((∃ fresh a, clientStep12 cfg fresh c.session msg = .error a ∧ errAlert e = some a) ∨
      ∃ used full, MsgAlt12 cfg F c.session msg used e full ∧
        (QuietAfter c0.sent c.sent → used = out0))) ∨
  (∃ c msg rest, Reads12 cfg c0 c ∧ c.sent.length = c0.sent.length + 64 ∧
    c.pending = msg ++ rest ∧ Tls.Spec.IsMessage msg ∧
    e = .Bound .UnexpectedMessage .PostHandshakeMessages) ∨
  (∃ c, Reads12 cfg c0 c ∧ HeaderTooLong c.pending ∧ e = .Bound .UnexpectedMessage .HandshakeMessage)

/-- What `messages` gives on the handshake octets `hs`. -/
def MsgsOk12 (F : error.Error → Prop) (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk) (c0 : Conn12)
    (x0 : tls12.connection.Connection12 P H K E D) (hs : List Std.U8)
    (x : core.result.Result Std.Usize error.Error × tls12.connection.Connection12 P H K E D) : Prop :=
  match x.1 with
  | .Ok n => n.val ≤ hs.length ∧ hs.length - n.val < 4 + 65535 ∧ ∃ c,
      c.pending = bs (hs.drop n.val) ∧ Tls.Spec.IsPartial c.pending ∧
      Amid12 I Abs alpn cfg c0 x0 x.2 c
  | .Err e => Framed x0 x.2 ∧ x.2.out.val.length ≤ outCap ∧ WriteRep I x.2 ∧
      MsgsErr12 F cfg c0 x0.out.val.length e

theorem framed_trans {a b c : tls12.connection.Connection12 P H K E D} (h1 : Framed a b)
    (h2 : Framed b c) : Framed a c := by
  unfold Framed at *
  rw [h2, h1]

theorem messages12_spec {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} (law : Laws12 inst vinst env Abs cfg rel)
    (self : tls12.connection.Connection12 P H K E D) {st : tls12.handshake.State12 P H K E D}
    (hph : self.phase = .Live st) (c0 : Conn12)
    (hrep : StateRep12 Abs env.config.alpn cfg self.offer st c0.session)
    (hout : self.out.val.length ≤ outCap) (hwr : WriteRep inst.providerProviderInst.RecordKeyInst self)
    (hcfg : CfgRep12 cfg env.config.alpn self.offer)
    (hpr : PendingRep inst.providerProviderInst.RecordKeyInst c0.session self.pending_read)
    (hwk : WriteKeys12 inst.providerProviderInst.RecordKeyInst c0.session self.write)
    (hs : Slice Std.U8) (hp : c0.pending = bs hs.val) :
    tls12.connection.Connection12.messages inst
      (handshake.Env.Insts.Tls_clientTls12ConnectionOnMessage12Connection12 inst vinst) self env hs
      ⦃ x => MsgsOk12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg c0 self hs.val x ⦄ := by
  unfold tls12.connection.Connection12.messages tls12.connection.Connection12.messages_loop
  have hlv : (Slice.len hs).val = hs.val.length := by rw [Slice.len_val]
  have hmax : hs.val.length ≤ Usize.max := hs.property
  apply WP.spec_bind (Pₘ := fun x : tls12.connection.Connection12 P H K E D × Std.Usize ×
      Option error.Error =>
    match x.2.2 with
    | none => x.2.1.val ≤ hs.val.length ∧ hs.val.length - x.2.1.val < 4 + 65535 ∧ ∃ c,
      c.pending = bs (hs.val.drop x.2.1.val) ∧ Tls.Spec.IsPartial c.pending ∧
      Amid12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg c0 self x.1 c
    | some e => Framed self x.1 ∧ x.1.out.val.length ≤ outCap ∧
      WriteRep inst.providerProviderInst.RecordKeyInst x.1 ∧
        MsgsErr12 (Ske12P.Why12 inst.providerProviderInst vinst env) cfg c0 self.out.val.length e)
  · apply loop.spec_decr_nat
      (fun x : tls12.connection.Connection12 P H K E D × Std.Usize × Std.Usize × Bool ×
          Option error.Error =>
        if x.2.2.2.2.isNone && x.2.2.2.1 then hs.val.length - x.2.1.val + 1 else 0)
      (fun x => match x.2.2.2.2 with
        | none => x.2.1.val ≤ hs.val.length ∧ x.2.2.1.val ≤ 64 ∧ ∃ c,
          c.pending = bs (hs.val.drop x.2.1.val) ∧ c.sent.length = c0.sent.length + x.2.2.1.val ∧
          (x.2.2.2.1 = false → Tls.Spec.IsPartial c.pending ∧
            hs.val.length - x.2.1.val < 4 + 65535) ∧
          Amid12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg c0 self x.1 c
        | some e => Framed self x.1 ∧ x.1.out.val.length ≤ outCap ∧
          WriteRep inst.providerProviderInst.RecordKeyInst x.1 ∧
        MsgsErr12 (Ske12P.Why12 inst.providerProviderInst vinst env) cfg c0 self.out.val.length e)
    · rintro ⟨self1, at_, count, more, failed⟩ hinv
      dsimp only at hinv ⊢
      unfold tls12.connection.Connection12.messages_loop.body
      cases failed with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
          WP.spec_ok]
        exact hinv
      | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      obtain ⟨hat, hcnt, c, hpend, hcount, hmore, hamid⟩ := hinv
      obtain ⟨hreads, hfr, hcap, hwr1, hpr1, hwk1, ⟨l, hl, hem⟩, st1, hph1, hrep1⟩ := hamid
      cases more with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        obtain ⟨m1, m2⟩ := hmore rfl
        exact ⟨hat, m2, c, hpend, m1, hreads, hfr, hcap, hwr1, hpr1, hwk1, ⟨l, hl, hem⟩, st1, hph1, hrep1⟩
      | true =>
      simp only [ite_true]
      obtain ⟨s, hget, hsl⟩ := from_get hs at_ hat
      rw [hget, bind_ok, unwrap_some, bind_ok]
      step with message_len_exact s as ⟨r, hr⟩
      rw [hsl, List.length_drop] at hr
      cases r with
      | Err e =>
        obtain ⟨rfl, hlong⟩ := hr
        simp only [WP.spec_ok]
        refine ⟨⟨hfr, hcap, hwr1, Or.inr (Or.inr ⟨c, hreads, by rw [hpend]; exact hlong, rfl⟩)⟩,
          by simp⟩
      | Ok r =>
      cases r with
      | none =>
        obtain ⟨p1, p2⟩ := hr
        simp only [WP.spec_ok]
        refine ⟨⟨hat, hcnt, c, hpend, hcount, fun _ => ⟨by rw [hpend]; exact p1, by omega⟩,
          hreads, hfr, hcap, hwr1, hpr1, hwk1, ⟨l, hl, hem⟩, st1, hph1, hrep1⟩, by simp⟩
      | some n =>
      obtain ⟨n1, n2, n4, n3⟩ := hr
      dsimp only
      step as ⟨count1, hc1⟩
      obtain ⟨s1, hget1, hs1⟩ := to_get s n (by rw [hsl, List.length_drop]; omega)
      rw [hget1, bind_ok, unwrap_some, bind_ok]
      rw [hsl] at hs1
      have hpn : c.pending = bs s1.val ++ bs (hs.val.drop (at_.val + n.val)) := by
        rw [hpend, hs1, ← bs_append, ← List.drop_drop, List.take_append_drop]
      rw [← hs1] at n3
      have hsl1 : s1.length = n.val := by
        show s1.val.length = n.val
        rw [hs1, List.length_take, List.length_drop]; omega
      unfold tls12.connection.Connection12.counted
      by_cases hbig : count1 > connection.MAX_POST_HANDSHAKE_PER_RECORD
      · rw [ite_of_pos hbig]
        simp only [bind_ok, uncurry_apply_pair, WP.spec_ok]
        refine ⟨⟨hfr, hcap, hwr1, Or.inr (Or.inl ⟨c, bs s1.val, _, hreads, ?_, hpn, is_message n3,
          rfl⟩)⟩, by simp⟩
        have hbig : connection.MAX_POST_HANDSHAKE_PER_RECORD.val < count1.val := hbig
        have : connection.MAX_POST_HANDSHAKE_PER_RECORD.val = 64 := by
          simp [connection.MAX_POST_HANDSHAKE_PER_RECORD]
        omega
      rw [ite_of_neg hbig]
      have hoff : self1.offer = self.offer := by rw [hfr]
      simp only [handshake.Env.Insts.Tls_clientTls12ConnectionOnMessage12Connection12.message]
      step with message12_spec law self1 hph1 (by rw [hoff]; exact hrep1) hcap hwr1
        (by rw [hoff]; exact hcfg) s1 (by omega) (by omega) as ⟨r1, self2, hx⟩
      obtain ⟨q1, q2, q3, q4⟩ := hx
      have hfr2 : Framed self self2 := framed_trans hfr q3
      cases r1 with
      | Err e =>
        simp only [WP.spec_ok]
        refine ⟨⟨hfr2, q1, q2, Or.inl ⟨c, bs s1.val, _, hreads, hpn, is_message n3, ?_⟩⟩, by simp⟩
        rcases q4 with ⟨h, -⟩ | ⟨full, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨_, full, h, fun hs => ?_⟩
          rw [show self1.out = self.out from emits_quiet_out hem (hs l hl) self]
      | Ok u =>
        obtain ⟨st', fresh, s', sent, t1, t2, t3, t4⟩ := q4
        step as ⟨i, hi⟩
        have hbig : ¬ connection.MAX_POST_HANDSHAKE_PER_RECORD.val < count1.val := hbig
        have : connection.MAX_POST_HANDSHAKE_PER_RECORD.val = 64 := by
          simp [connection.MAX_POST_HANDSHAKE_PER_RECORD]
        refine ⟨by rw [hi]; omega, by omega,
          ⟨{ c with session := s', pending := bs (hs.val.drop i.val), sent := c.sent ++ [sent] },
          rfl, by simp; omega, by simp, .message hreads (by rw [hi]; exact hpn) (is_message n3) fresh t2,
          hfr2, q1, q2, ?_, wkeys_sent (a := unphased self1) (b := unphased self2) hwk1 t4 (step_sel t2), ⟨l ++ [sent], by simp [hl], .snoc hem fun cc => by
            have := sent_transfer t4 cc
            simpa [outs, unphased, withOuts] using this⟩, st', t1,
          by rw [← hoff]; exact t3⟩, ?_⟩
        · obtain ⟨k1, k2, k3⟩ := step_keys t2
          intro acc f t hs'
          have hs' : s' = .waitChangeCipherSpec acc f t := hs'
          cases hw : c.session.waitingCcs with
          | false =>
            obtain ⟨acc', f', t', hs2, rfl⟩ := k2 (by rw [hs']; rfl) hw
            subst hs'
            cases hs2
            obtain ⟨-, -, -, -, -, -, hp⟩ := t4
            exact hp
          | true =>
            obtain ⟨hss, rfl⟩ := k3 hw
            have t4 : unphased self2 = unphased self1 := t4
            have hpe : (unphased self2).pending_read = (unphased self1).pending_read :=
              congrArg tls12.connection.Connection12.pending_read t4
            simp only [unphased] at hpe
            rw [hpe]
            exact hpr1 acc f t (by rw [← hss]; exact hs')
        · simp; omega
    · exact ⟨by simp, by simp, c0, by simpa using hp, by simp, by simp, .refl _, rfl, hout, hwr, hpr,
        hwk, ⟨[], by simp, .nil _⟩, st, hph, hrep⟩
  · rintro ⟨self1, n, failed⟩ h
    cases failed with
    | none => simp only [uncurry_apply_pair, WP.spec_ok]; exact h
    | some e => simp only [uncurry_apply_pair, WP.spec_ok]; exact h

end TlsClient.Msgs12P
