import TlsClient.Proofs.Records

/-!
# The client's input (RFC 9846 sections 5 and 6)

`Connection::input` takes the server's octets in pieces of any length. The connection after them is
the one that `Tls.Spec.Run` gives, and a refusal carries the alert that `Tls.Spec.Rejects` gives.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D Pk : Type} {dual : Bool} {k0 : Nat}

/-! ## The connection after some octets -/

/-- `Tls.Spec.Run` with the client's counts after the octets `b`: `k` change_cipher_spec records,
`k0` of them before the run started, and `m` records in a row whose content was empty. -/
inductive Counted13 (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) (k0 : Nat) :
    ByteArray → Tls.Spec.Connection → Nat → Nat → Prop where
  | start : Counted13 cfg h k0 ByteArray.empty
      { session := .waitSh h, seq := 0, pending := ByteArray.empty,
        received := ByteArray.empty, closed := false } k0 0
  | record {b : ByteArray} {c c' : Tls.Spec.Connection} {r : Tls.Spec.Record} {k m : Nat}
      (hc : Counted13 cfg h k0 b c k m) (ho : c.closed = false) (hr : Tls.Spec.Receives cfg c r c') :
      Counted13 cfg h k0 (b ++ Tls.Spec.encodeRecord r.type r.version r.fragment) c'
        (ccsAfter r k) (emptiesAfter13 c r m)
  | update {b : ByteArray} {c : Tls.Spec.Connection} {e e' : Tls.Spec.Established} {k m : Nat}
      (hc : Counted13 cfg h k0 b c k m) (hs : c.session = .connected e)
      (hu : Tls.Spec.updateClient e = some e') :
      Counted13 cfg h k0 b { c with session := .connected e' } k m
  | ignored {b : ByteArray} {c : Tls.Spec.Connection} {k m : Nat} (hc : Counted13 cfg h k0 b c k m)
      (ho : c.closed = true) (x : ByteArray) : Counted13 cfg h k0 (b ++ x) c k m

theorem Counted13.run {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello} {k0 : Nat}
    {b : ByteArray} {c : Tls.Spec.Connection} {k m : Nat} (hc : Counted13 cfg h k0 b c k m) :
    Tls.Spec.Run cfg h b c := by
  induction hc with
  | start => exact .start
  | record _ ho hr ih => exact .record ih ho hr
  | update _ hs hu ih => exact .update ih hs hu
  | ignored _ ho x ih => exact .ignored ih ho x

/-- `x` is the specification's client `c` after the server's octets `rcv`, of which the caller has
read the application data `dlv`. Either `rx` holds the start of the next record, or it holds
application data that waits to be read. -/
structure DrivenG (dual : Bool) (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) (k0 : Nat)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) (rcv dlv : ByteArray) :
    Prop where
  between : BetweenG dual inst Abs env x c
  run : (x.plain_at = x.plain_end ∧ Started x.rx.val ∧ (c.closed = true → x.rx.val = []) ∧
      c.received = dlv ∧ ∃ b, Counted13 cfg h k0 b c x.ccs_received.val x.empty_records.val ∧
        rcv = b ++ bs x.rx.val) ∨
    (Counted13 cfg h k0 rcv c x.ccs_received.val x.empty_records.val ∧ ∃ data, c.received = dlv ++ data ∧
      x.plain_at.val < x.plain_end.val ∧ x.plain_end.val ≤ x.rx.val.length ∧
      data = bs ((x.rx.val.take x.plain_end.val).drop x.plain_at.val))

/-- `DrivenG` of the TLS 1.3 client, which has taken no change_cipher_spec record before. -/
abbrev Driven (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello)
    (x : connection.Connection P H K E D) (c : Tls.Spec.Connection) (rcv dlv : ByteArray) :
    Prop :=
  DrivenG false inst Abs env cfg h 0 x c rcv dlv

/-- The server's octets `rcv` end in a record `r` that the client refuses on its own, for the
reason `RecWhy` gives with the counts of the run before it and `w` octets in its output. -/
def OwnRec (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (env : handshake.Env P V) (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) (k0 : Nat)
    (rcv : ByteArray) (w : Nat) (e : error.Error) : Prop :=
  ∃ b c r k m, Counted13 cfg h k0 b c k m ∧ c.closed = false ∧
    rcv = b ++ Tls.Spec.encodeRecord r.type r.version r.fragment ∧
    RecWhy inst vinst env cfg c r k m w e

/-- The octets end in a record whose messages lead to a HelloRetryRequest that `RefusesHrr`
names. -/
def RejectsHrr (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) (rcv : ByteArray)
    (s : Tls.Spec.Session) : Prop :=
  ∃ b c r, Tls.Spec.Run cfg h b c ∧ c.closed = false ∧ RefusesHrr cfg c r s ∧
    rcv = b ++ Tls.Spec.encodeRecord r.type r.version r.fragment

/-- The specification refuses the octets with `a`, and for the dual client (`dual`) also
`RejectsHrr` with `unexpected_message`. -/
@[reducible] def RejectsD : Bool → Tls.Spec.ClientConfig Pk → Tls.Spec.Hello → ByteArray →
    Tls.Spec.Session → Tls.Spec.AlertDescription → Prop
  | false, cfg, h, rcv, s, a => Tls.Spec.Rejects cfg h rcv s a
  | true, cfg, h, rcv, s, a => Tls.Spec.Rejects cfg h rcv s a ∨
      RejectsHrr cfg h rcv s ∧ a = .unexpectedMessage

theorem RejectsD.of {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello} {b : ByteArray}
    {s : Tls.Spec.Session} {a : Tls.Spec.AlertDescription} (hr : Tls.Spec.Rejects cfg h b s a) :
    RejectsD dual cfg h b s a := by
  cases dual
  · exact hr
  · exact Or.inl hr

theorem RejectsD.record {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello} {b : ByteArray}
    {c : Tls.Spec.Connection} {r : Tls.Spec.Record} {s : Tls.Spec.Session}
    {a : Tls.Spec.AlertDescription} (hc : Tls.Spec.Run cfg h b c) (ho : c.closed = false)
    (hr : RefusesD dual cfg c r s a) :
    RejectsD dual cfg h (b ++ Tls.Spec.encodeRecord r.type r.version r.fragment) s a := by
  cases dual
  · exact .record hc ho hr
  · rcases hr with hr | ⟨hr, rfl⟩
    · exact Or.inl (.record hc ho hr)
    · exact Or.inr ⟨⟨b, c, r, hc, ho, hr, rfl⟩, rfl⟩

/-- `Receives` closes a connection only with `close_notify`, which leaves no octets. -/
theorem started_nil : Started [] := Or.inl (by simp)

/-- Why the octets `rcv` failed the connection: the specification refuses them and the connection
still writes under the keys of the session that refuses, the server ended the connection, or the
client refused the last record on its own for the reason `OwnRec` gives. -/
def FailingG (dual : Bool) (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) (k0 : Nat)
    (rcv out : ByteArray) (io : connection.Io P H K E D) (e : error.Error) : Prop :=
  io.out.val.length ≤ outCap ∧ Keyed inst io ∧
    ((∃ a s ws o, errAlert e = some a ∧ RejectsD dual cfg h rcv s a ∧ ws ≤ keyUpdateAfter ∧
        WriteRep inst s ws io ∧ bs io.out.val = out ++ o) ∨
      (∃ d code, e = .Peer d ∧ error.AlertDescription.code d = ok code ∧
        Tls.Spec.Ends cfg h rcv code.val) ∨ OwnRec inst vinst env cfg h k0 rcv io.out.val.length e)

/-- `FailingG` of the TLS 1.3 client. -/
abbrev Failing (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello)
    (rcv out : ByteArray) (io : connection.Io P H K E D) (e : error.Error) : Prop :=
  FailingG false inst vinst env cfg h 0 rcv out io e

theorem take_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) {h : Tls.Spec.Hello}
    (x : connection.Connection P H K E D) {c : Tls.Spec.Connection} {rcv dlv : ByteArray}
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) (hidle : x.plain_at = x.plain_end)
    (data : Slice Std.U8) (h0 : 0 < data.val.length) :
    connection.Connection.take inst vinst x env data ⦃ y => match y.1 with
      | .Ok n => 0 < n.val ∧ n.val ≤ data.val.length ∧ y.2.io.out.val.length ≤ outCap ∧
          (∃ c', DrivenG dual inst Abs env cfg h k0 y.2 c' (rcv ++ bs (data.val.take n.val)) dlv) ∧
          ∃ o, bs y.2.io.out.val = bs x.io.out.val ++ o
      | .Err e => ∃ n, n ≤ data.val.length ∧
          FailingG dual inst vinst env cfg h k0 (rcv ++ bs (data.val.take n)) (bs x.io.out.val) y.2.io e ⦄ := by
  obtain ⟨hb, hr⟩ := hx
  have hcap := hb.cap
  have hself : ∃ o, bs x.io.out.val = bs x.io.out.val ++ o := ⟨ByteArray.empty, by simp⟩
  have hlv : (Slice.len data).val = data.val.length := by rw [Slice.len_val]
  rcases hr with ⟨-, hst, hcl, hrec, b, hcnt, hrcv⟩ | ⟨-, _, -, hlt, -⟩
  have hrun := hcnt.run
  swap
  · rw [hidle] at hlt; omega
  unfold connection.Connection.take
  by_cases hc : x.peer_closed = true
  · rw [ite_of_pos hc, WP.spec_ok]
    have hcc : c.closed = true := by rw [← hb.closed]; exact hc
    have hnil := hcl hcc
    refine ⟨by rw [hlv]; exact h0, by rw [hlv], hcap, ⟨c, hb, Or.inl ⟨hidle, hst, hcl, hrec, _,
      .ignored hcnt hcc (bs data.val), ?_⟩⟩, hself⟩
    rw [hrcv, hnil, hlv, List.take_length]; simp [bs_nil]
  rw [ite_of_neg hc]
  have hopen : c.closed = false := by rw [← hb.closed]; simpa using hc
  have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := deref_val _
  dsimp only
  step with wanted_spec (alloc.vec.Vec.deref x.rx) (by rw [hd]; exact hst) as ⟨want, w1, w2, w3⟩
  rw [hd] at w3
  rw [(massert_ok _).mpr (show want > 0#usize from by show (0#usize : Std.Usize).val < want.val; simpa using w1)]
  simp only [bind_ok]
  step with shorter_spec want (Slice.len data) as ⟨n, hn⟩
  rw [hlv] at hn
  have hn1 : 0 < n.val := by omega
  have hn2 : n.val ≤ data.val.length := by omega
  simp only [alloc.vec.Vec.reserve_exact, bind_ok]
  step as ⟨s1, hs1, _⟩
  have hs1 : s1.val = data.val.take n.val := by rw [hs1]; simp [List.slice]
  have hum : 81923 ≤ Usize.max := by scalar_tac
  have hrxl : x.rx.val.length ≤ 5 + (2 ^ 14 + 256) := by rcases hst with h | ⟨h, h'⟩ <;> omega
  have hsl : s1.val.length = n.val := by rw [hs1]; simp; omega
  step with extend_max x.rx s1 (by omega) as ⟨v, hv⟩
  have hvl : v.val.length = x.rx.val.length + n.val := by rw [hv]; simp; omega
  have hdv : (alloc.vec.Vec.deref v).val = v.val := deref_val _
  step with is_whole_spec (alloc.vec.Vec.deref v) as ⟨r, hw⟩
  rw [hdv] at hw
  have hbytes : rcv ++ bs (data.val.take n.val) = b ++ bs v.val := by
    rw [hrcv, hv, hs1, bs_append, ByteArray.append_assoc]
  -- Once the header is there, its length is the record's.
  have hsame : 5 ≤ x.rx.val.length → recordLen v.val = recordLen x.rx.val := by
    intro h5
    unfold recordLen
    rw [hv, getElem!_pos _ 3 (by simp; omega), getElem!_pos _ 4 (by simp; omega),
      List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      getElem!_pos x.rx.val 3 (by omega), getElem!_pos x.rx.val 4 (by omega)]
  have hrl : 5 ≤ v.val.length → v.val.length ≤ recordLen v.val := by
    intro h5
    by_cases h5' : 5 ≤ x.rx.val.length
    · rw [hsame h5']; omega
    · have : 5 ≤ recordLen v.val := by unfold recordLen; omega
      omega
  cases r with
  | Err e =>
    obtain ⟨g1, g2, g3⟩ := hw
    question
    obtain ⟨st, ws, hph, hws, hh⟩ := hb.live
    refine ⟨n.val, hn2, hcap, holds_keyed hh, Or.inl ⟨_, c.session, ws, ByteArray.empty, g3, ?_,
      hws, holds_write hh, by simp⟩⟩
    have h5 : v.val.length = 5 := by
      by_contra hne
      have h5' : 5 ≤ x.rx.val.length := by omega
      rcases hst with h | ⟨-, h⟩
      · omega
      · rw [hsame h5'] at g2; omega
    rw [hbytes]
    have hhead : bs v.val = Tls.Spec.u8 v.val[0]!.val ++
        Tls.Spec.u16 (v.val[1]!.val * 256 + v.val[2]!.val) ++
        Tls.Spec.u16 (v.val[3]!.val * 256 + v.val[4]!.val) := by
      obtain ⟨o1, o2, o3, o4, o5, hv5⟩ : ∃ a b c d e, v.val = [a, b, c, d, e] := by
        match v.val, h5 with
        | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
      rw [hv5]
      simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, u8_octet, u16_octets]
      rw [← bs_append, ← bs_append]; rfl
    rw [hhead]
    exact RejectsD.of (.overflow hrun hopen (by unfold recordLen at g2; omega))
  | Ok w =>
  obtain ⟨g1, g2⟩ := hw
  question
  cases w with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    refine ⟨hn1, hn2, hcap, ⟨c, { hb with }, Or.inl ⟨hidle, ?_, ?_, hrec, b, hcnt, hbytes⟩⟩, hself⟩
    · show Started v.val
      by_cases h5 : 5 ≤ v.val.length
      · have : ¬ (5 ≤ v.val.length ∧ v.val.length = recordLen v.val) := fun h => by
          have := g1.mpr h; cases this
        have := hrl h5
        exact Or.inr ⟨by omega, g2 h5⟩
      · exact Or.inl (by omega)
    · rw [hopen]; intro h; cases h
  | true =>
    simp only [ite_true]
    obtain ⟨h5, hlen⟩ := g1.mp rfl
    step with record_spec law { x with rx := v } c { hb with } h5 hlen hidle as ⟨r1, y, hy⟩
    obtain ⟨k1, k2⟩ := hy
    have henc : Tls.Spec.encodeRecord (recordOf v.val).type (recordOf v.val).version
        (recordOf v.val).fragment = bs v.val :=
      record_octets v.val h5 (by unfold recordLen at hlen; omega)
    cases r1 with
    | Err e =>
      question
      obtain ⟨k2, k3⟩ := k2
      refine ⟨n.val, hn2, k1, k2, ?_⟩
      rw [hbytes, ← henc]
      rcases k3 with ⟨a, s, ws, o, m1, m2, m3, m4, m5⟩ | ⟨d, code, m1, m2, m3⟩ | k3
      · exact Or.inl ⟨a, s, ws, o, m1, RejectsD.record hrun hopen m2, m3, m4, m5⟩
      · exact Or.inr (Or.inl ⟨d, code, m1, m2, .record hrun hopen m3⟩)
      · exact Or.inr (Or.inr ⟨b, c, _, _, _, hcnt, hopen, rfl, k3⟩)
    | Ok u =>
      question
      obtain ⟨c', dat, m1, m2, m3, m4, m5, m6c, m6e⟩ := k2
      refine ⟨hn1, hn2, k1, ⟨c', m2, ?_⟩, m5⟩
      rw [hbytes, ← henc]
      have hrun' := Counted13.record hcnt hopen m1
      have m6c : y.ccs_received.val = ccsAfter (recordOf v.val) x.ccs_received.val := m6c
      have m6e : y.empty_records.val = emptiesAfter13 c (recordOf v.val) x.empty_records.val := m6e
      rw [← m6c, ← m6e] at hrun'
      rw [hrec] at m4
      rcases m3 with ⟨rfl, m6, m7⟩ | ⟨m6, m7, m8⟩
      · have m6 : y.rx.val = [] := m6
        exact Or.inl ⟨m7, by rw [m6]; exact started_nil, fun _ => m6, by rw [m4]; simp, _, hrun',
          by rw [m6]; simp [bs_nil]⟩
      · exact Or.inr ⟨hrun', dat, m4, m6, m7, m8⟩

/-- `pieces`: the octets taken, up to application data that the caller has to read first. -/
theorem pieces_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) {h : Tls.Spec.Hello}
    (x : connection.Connection P H K E D) {c : Tls.Spec.Connection} {rcv dlv : ByteArray}
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) (data : Slice Std.U8) :
    connection.Connection.pieces inst
      (handshake.Env.Insts.Tls_clientConnectionOnPieceConnection inst vinst) x env data ⦃ y =>
      match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧
          (n.val = data.val.length ∨ y.2.plain_at ≠ y.2.plain_end) ∧
          y.2.io.out.val.length ≤ outCap ∧
          (∃ c', DrivenG dual inst Abs env cfg h k0 y.2 c' (rcv ++ bs (data.val.take n.val)) dlv) ∧
          ∃ o, bs y.2.io.out.val = bs x.io.out.val ++ o
      | .Err e => ∃ n, n ≤ data.val.length ∧
          FailingG dual inst vinst env cfg h k0 (rcv ++ bs (data.val.take n)) (bs x.io.out.val) y.2.io e ⦄ := by
  unfold connection.Connection.pieces connection.Connection.pieces_loop
  have hlv : (Slice.len data).val = data.val.length := by rw [Slice.len_val]
  apply WP.spec_bind (Pₘ := fun y : connection.Connection P H K E D × Std.Usize ×
      Option error.Error => match y.2.2 with
    | none => y.2.1.val ≤ data.val.length ∧
        (y.2.1.val = data.val.length ∨ y.1.plain_at ≠ y.1.plain_end) ∧
        y.1.io.out.val.length ≤ outCap ∧
        (∃ c', DrivenG dual inst Abs env cfg h k0 y.1 c' (rcv ++ bs (data.val.take y.2.1.val)) dlv) ∧
        ∃ o, bs y.1.io.out.val = bs x.io.out.val ++ o
    | some e => ∃ n, n ≤ data.val.length ∧
        FailingG dual inst vinst env cfg h k0 (rcv ++ bs (data.val.take n)) (bs x.io.out.val) y.1.io e)
  · apply loop.spec_decr_nat
      (fun y : connection.Connection P H K E D × Std.Usize × Option error.Error =>
        if y.2.2.isNone then data.val.length - y.2.1.val + 1 else 0)
      (fun y => match y.2.2 with
        | none => y.2.1.val ≤ data.val.length ∧ y.1.io.out.val.length ≤ outCap ∧
            (∃ c', DrivenG dual inst Abs env cfg h k0 y.1 c' (rcv ++ bs (data.val.take y.2.1.val)) dlv) ∧
            ∃ o, bs y.1.io.out.val = bs x.io.out.val ++ o
        | some e => ∃ n, n ≤ data.val.length ∧
            FailingG dual inst vinst env cfg h k0 (rcv ++ bs (data.val.take n)) (bs x.io.out.val) y.1.io e)
    · rintro ⟨x1, used, failed⟩ hinv
      dsimp only at hinv ⊢
      unfold connection.Connection.pieces_loop.body
      cases failed with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
          WP.spec_ok]
        exact hinv
      | none =>
      obtain ⟨hu, hc1, ⟨c1, hd⟩, o, ho⟩ := hinv
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hlt : used < Slice.len data
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]
        have hlt : ¬ used.val < (Slice.len data).val := hlt
        exact ⟨hu, Or.inl (by dsimp only; omega), hc1, ⟨c1, hd⟩, o, ho⟩
      rw [ite_of_pos hlt]
      have hlt : used.val < (Slice.len data).val := hlt
      by_cases hidle : x1.plain_at = x1.plain_end
      swap
      · rw [ite_of_neg hidle, WP.spec_ok]
        exact ⟨hu, Or.inr hidle, hc1, ⟨c1, hd⟩, o, ho⟩
      rw [ite_of_pos hidle]
      step as ⟨s, hs, _⟩
      have hs : s.val = data.val.drop used.val := by rw [hs]
      have hsl : s.val.length = data.val.length - used.val := by rw [hs, List.length_drop]
      have hjoin : ∀ n, rcv ++ bs (data.val.take used.val) ++ bs (s.val.take n) =
          rcv ++ bs (data.val.take (used.val + n)) := by
        intro n
        rw [hs, ByteArray.append_assoc, ← bs_append, List.take_add]
      show (do
        let (r, self1) ← connection.Connection.take inst vinst x1 env s
        match r with
        | core.result.Result.Ok n =>
          let used1 ← used + n
          ok (cont (self1, used1, none))
        | core.result.Result.Err e => ok (cont (self1, used, some e))) ⦃ _ ⦄
      step with take_spec law x1 hd hidle s (by omega) as ⟨r, x2, hy⟩
      cases r with
      | Err e =>
        obtain ⟨n, hn, hf⟩ := hy
        simp only [WP.spec_ok]
        refine ⟨⟨used.val + n, by omega, ?_⟩, by simp⟩
        rw [← hjoin]
        obtain ⟨f1, f2, f3⟩ := hf
        refine ⟨f1, f2, ?_⟩
        rcases f3 with ⟨a, s, ws, o', m1, m2, m3, m4, m5⟩ | f3
        · exact Or.inl ⟨a, s, ws, o ++ o', m1, m2, m3, m4, by rw [m5, ho, ByteArray.append_assoc]⟩
        · exact Or.inr f3
      | Ok n =>
        obtain ⟨m1, m2, m3, ⟨c2, m4⟩, o', m5⟩ := hy
        dsimp only
        step as ⟨used1, hu1⟩
        rw [hjoin, ← hu1] at m4
        exact ⟨by omega, m3, ⟨c2, m4⟩, ⟨o ++ o', by rw [m5, ho, ByteArray.append_assoc]⟩,
          by simp; omega⟩
    · exact ⟨by simp, hx.between.cap, ⟨c, by simpa [bs_nil] using hx⟩, ByteArray.empty, by simp⟩
  · rintro ⟨x1, used, failed⟩ hy
    cases failed with
    | none => simp only [uncurry_apply_pair, WP.spec_ok]; exact hy
    | some e => simp only [uncurry_apply_pair, WP.spec_ok]; exact hy

/-! ## Failing -/

theorem alert_of {e : error.Error} {a : Tls.Spec.AlertDescription} (h : errAlert e = some a) :
    ∃ d, error.Error.alert e = ok (some d) ∧ specAlert d = some a := by
  cases e <;> simp only [errAlert, reduceCtorEq] at h <;>
    first | exact ⟨_, rfl, h⟩ | (cases h; exact ⟨_, rfl, rfl⟩)

theorem own_alert {e : error.Error} (h : Own e) :
    error.Error.alert e = ok none ∨ ∃ a, errAlert e = some a := by
  rcases h with ((rfl | rfl) | rfl | rfl | rfl | rfl | rfl) | ⟨b, rfl⟩ <;>
    first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

/-- What a failed connection has queued: the specification's alert under the keys of the session
that refuses, nothing after the server's own alert, or the alert of a refusal of the client's own,
for the reason `OwnRec` gives with `w` octets in the output before the alert. -/
def FailedG (dual : Bool) (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello) (k0 : Nat)
    (rcv out : ByteArray) (io : connection.Io P H K E D) (e : error.Error) : Prop :=
  io.out.val.length ≤ outCap ∧
    ((∃ a s ws o, errAlert e = some a ∧ RejectsD dual cfg h rcv s a ∧ ws ≤ keyUpdateAfter ∧
        Alerted s ws a (out ++ o) (bs io.out.val)) ∨
      (∃ d code, e = .Peer d ∧ error.AlertDescription.code d = ok code ∧
        Tls.Spec.Ends cfg h rcv code.val) ∨
      ∃ w, w ≤ io.out.val.length ∧ OwnRec inst vinst env cfg h k0 rcv w e)

/-- `FailedG` of the TLS 1.3 client. -/
abbrev Failed (inst : provider.Provider P H K E D)
    (vinst : verify.Authenticator V P H K E D) (env : handshake.Env P V)
    (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello)
    (rcv out : ByteArray) (io : connection.Io P H K E D) (e : error.Error) : Prop :=
  FailedG false inst vinst env cfg h 0 rcv out io e

theorem OwnRec.own {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V} {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello}
    {rcv : ByteArray} {w : Nat} {e : error.Error} (ho : OwnRec inst vinst env cfg h k0 rcv w e) :
    Own e := by
  obtain ⟨_, _, _, _, _, _, _, _, hw⟩ := ho
  exact hw.own

theorem fail_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V} {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello}
    {rcv out : ByteArray} (x : connection.Connection P H K E D) (e : error.Error)
    (hf : FailingG dual inst vinst env cfg h k0 rcv out x.io e) :
    connection.Connection.fail inst x e ⦃ y => y.1 = e ∧ y.2.phase = .Failed e ∧
      y.2 = { x with phase := y.2.phase, io := y.2.io } ∧
      FailedG dual inst vinst env cfg h k0 rcv out y.2.io e ⦄ := by
  obtain ⟨hcap, hkey, hf⟩ := hf
  unfold connection.Connection.fail
  rcases hf with ⟨a, s, ws, o, h1, h2, h3, h4, h5⟩ | ⟨d, code, rfl, h1, h2⟩ | ho
  · obtain ⟨d, h6, h7⟩ := alert_of h1
    rw [h6]
    simp only [bind_ok]
    step with send_alert_spec h4 hcap (update_seq h3) d a h7 as ⟨io', i1, i2⟩
    rw [h5] at i2
    exact ⟨i1, Or.inl ⟨a, s, ws, o, h1, h2, h3, i2⟩⟩
  · simp only [error.Error.alert, bind_ok, WP.spec_ok]
    exact ⟨trivial, trivial, trivial, hcap, Or.inr (Or.inl ⟨d, code, rfl, h1, h2⟩)⟩
  · rcases own_alert ho.own with h6 | ⟨a, h6⟩
    · rw [h6]
      simp only [bind_ok, WP.spec_ok]
      exact ⟨trivial, trivial, trivial, hcap, Or.inr (Or.inr ⟨_, Nat.le_refl _, ho⟩)⟩
    · obtain ⟨d, h7, h8⟩ := alert_of h6
      rw [h7]
      simp only [bind_ok]
      step with send_alert_any hkey hcap d a h8 as ⟨io', i1, i2⟩
      exact ⟨i1, Or.inr (Or.inr ⟨_, i2, ho⟩)⟩

/-- `fail` after an error of the client's own: the connection fails with it, and the output stays
within its bound. -/
theorem fail_own_spec {inst : provider.Provider P H K E D} (x : connection.Connection P H K E D)
    (e : error.Error) (ho : Own e) (hcap : x.io.out.val.length ≤ outCap) (hkey : Keyed inst x.io) :
    connection.Connection.fail inst x e ⦃ y => y.1 = e ∧ y.2.phase = .Failed e ∧
      y.2 = { x with phase := y.2.phase, io := y.2.io } ∧ y.2.io.out.val.length ≤ outCap ⦄ := by
  unfold connection.Connection.fail
  rcases own_alert ho with h6 | ⟨a, h6⟩
  · rw [h6]
    simp only [bind_ok, WP.spec_ok]
    exact ⟨trivial, trivial, trivial, hcap⟩
  · obtain ⟨d, h7, h8⟩ := alert_of h6
    rw [h7]
    simp only [bind_ok]
    step with send_alert_any hkey hcap d a h8 as ⟨io', i1, i2⟩
    exact i1

theorem live_spec (inst : provider.Provider P H K E D) (x : connection.Connection P H K E D)
    {st : handshake.State P H K E D} (h : x.phase = .Live st) :
    connection.Connection.live inst x = ok (.Ok ()) := by
  unfold connection.Connection.live; rw [h]

/-- `Connection::input`: the connection after the octets taken is the specification's, and a
refusal is the specification's with its alert. -/
theorem input_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {cfg : Tls.Spec.ClientConfig Pk}
    (law : Laws inst vinst Abs env cfg) {h : Tls.Spec.Hello}
    (x : connection.Connection P H K E D) {c : Tls.Spec.Connection} {rcv dlv : ByteArray}
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) (data : Slice Std.U8) :
    connection.Connection.input inst vinst x env data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧
          (n.val = data.val.length ∨ y.2.plain_at ≠ y.2.plain_end) ∧
          (∃ c', DrivenG dual inst Abs env cfg h k0 y.2 c' (rcv ++ bs (data.val.take n.val)) dlv) ∧
          ∃ o, bs y.2.io.out.val = bs x.io.out.val ++ o
      | .Err e => y.2.phase = .Failed e ∧ ∃ n, n ≤ data.val.length ∧
          FailedG dual inst vinst env cfg h k0 (rcv ++ bs (data.val.take n)) (bs x.io.out.val) y.2.io e ⦄ := by
  obtain ⟨st, ws, hph, -⟩ := hx.between.live
  unfold connection.Connection.input
  rw [live_spec inst x hph]
  simp only [bind_ok]
  question
  step with pieces_spec law x hx data as ⟨r, x1, hy⟩
  cases r with
  | Ok n =>
    simp only [WP.spec_ok]
    exact ⟨hy.1, hy.2.1, hy.2.2.2⟩
  | Err e =>
    obtain ⟨n, hn, hf⟩ := hy
    dsimp only
    step with fail_spec x1 e hf as ⟨e1, x2, f1, f2, f3, f4⟩
    exact ⟨by rw [f1]; exact f2, n, hn, by rw [f1]; exact f4⟩

/-- An empty vector is `Vec.new`, so dropping the empty buffers leaves the connection the model
holds unchanged: every theorem about a connection holds after `release_buffers`. -/
theorem release_buffers_spec (inst : provider.Provider P H K E D)
    (x : connection.Connection P H K E D) :
    connection.Connection.release_buffers inst x = ok x := by
  have r : ∀ v : alloc.vec.Vec Std.U8, v.val.length = 0 → alloc.vec.Vec.new Std.U8 = v := by
    intro v h
    apply alloc.vec.Vec.ext
    simp [List.length_eq_zero_iff.mp h]
  have k : ∀ v : alloc.vec.Vec Std.U8,
      (if v.val.length = 0 then ok (alloc.vec.Vec.new Std.U8) else ok v :
        Result (alloc.vec.Vec Std.U8)) = ok v := by
    intro v
    split
    · next h => rw [r v h]
    · rfl
  unfold connection.Connection.release_buffers
  simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, bind_ok, decide_eq_true_eq, k]
  split
  · next h => rw [r x.io.out h]
  · rfl

/-- A client's `release_buffers` is its connection's, so it too returns the client it was given. -/
theorem client_release_buffers_spec {V : Type} (inst : provider.Provider P H K E D)
    (ainst : verify.Authenticator V P H K E D) (x : client.Client P V H K E D) :
    client.Client.release_buffers inst ainst x = ok x := by
  simp [client.Client.release_buffers, release_buffers_spec]

end TlsClient.SessionP
