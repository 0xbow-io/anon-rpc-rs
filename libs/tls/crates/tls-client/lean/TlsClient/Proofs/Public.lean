import TlsClient.Proofs.Driver

/-!
# The client's other operations

The start, what the caller reads and writes, and the close. Each keeps `Driven`, so the connection
between any two calls is the specification's.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D Pk : Type}

theorem key_update_message :
    Tls.Spec.encodeKeyUpdate .updateNotRequested = .ok Tls.Spec.keyUpdateMessage := by
  decide +kernel

/-! ## The start -/

/-- `Connection::start`: a client in `WAIT_SH` that has queued its ClientHello. -/
theorem start_connection_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (cfg : Tls.Spec.ClientConfig Pk)
    (henv : EnvOk env) (law : GenLaw inst env.p) (cached : Option group.NamedGroup) :
    connection.Connection.start inst vinst env cached ⦃ y => match y with
      | .Ok x => ∃ h c ch, FirstHello env.config h ∧ h.messages = [ch] ∧
          Driven inst Abs env cfg h x c ByteArray.empty ByteArray.empty ∧
          PlainRecords 0x0301 ch (bs x.io.out.val)
      | .Err e => LocalErr e ⦄ := by
  unfold connection.Connection.start
  step with state_start_spec (vinst := vinst) henv Abs law
    { out := alloc.vec.Vec.new Std.U8, read := none, write := none, ccs_sent := false }
    (by simp) cached as ⟨r, io, q1, q2, q3, q4, q5⟩
  cases r with
  | Err e => question; exact q5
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

/-! ## Writing -/

section
variable {inst : provider.Provider P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
  {env : handshake.Env P V} {cfg : Tls.Spec.ClientConfig Pk}
  {h : Tls.Spec.Hello} {x : connection.Connection P H K E D} {c : Tls.Spec.Connection}
  {rcv dlv : ByteArray} {dual : Bool} {k0 : Nat}

/-- The connection with another state and other keys that hold the same client's session. -/
theorem DrivenG.rekey (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv)
    {x' : connection.Connection P H K E D}
    (he : x' = { x with phase := x'.phase, io := x'.io }) {st : handshake.State P H K E D}
    {ws : Nat} (hph : x'.phase = .Live st) (hws : ws ≤ keyUpdateAfter) {s : Tls.Spec.Session}
    (hh : HoldsG dual inst Abs env c.seq ws x'.io st s)
    (hs : s = c.session ∨ ∃ e e', c.session = .connected e ∧ Tls.Spec.updateClient e = some e' ∧
      s = .connected e') : DrivenG dual inst Abs env cfg h k0 x' { c with session := s } rcv dlv := by
  have hrun : ∀ b k m, Counted13 cfg h k0 b c k m → Counted13 cfg h k0 b { c with session := s } k m := by
    intro b k m hb
    rcases hs with rfl | ⟨e, e', h1, h2, rfl⟩
    · exact hb
    · exact .update hb h1 h2
  obtain ⟨hb, hr⟩ := hx
  refine ⟨⟨⟨st, ws, hph, hws, hh⟩, ?_, hb.part, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [he]; exact hb.pending
  · rw [he]; exact hb.short
  · rw [he]; exact hb.closed
  · rw [he]; exact hb.ccs
  · rw [he]; exact hb.empties
  · rw [he]
    rcases hr with ⟨h1, h2, h3, h4, b, h5, h6⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, h3, h4, b, hrun _ _ _ h5, h6⟩
    · exact Or.inr ⟨hrun _ _ _ h1, h2⟩

theorem Driven.rekey (hx : Driven inst Abs env cfg h x c rcv dlv)
    {x' : connection.Connection P H K E D}
    (he : x' = { x with phase := x'.phase, io := x'.io }) {st : handshake.State P H K E D}
    {ws : Nat} (hph : x'.phase = .Live st) (hws : ws ≤ keyUpdateAfter) {s : Tls.Spec.Session}
    (hh : Holds inst Abs env c.seq ws x'.io st s)
    (hs : s = c.session ∨ ∃ e e', c.session = .connected e ∧ Tls.Spec.updateClient e = some e' ∧
      s = .connected e') : Driven inst Abs env cfg h x' { c with session := s } rcv dlv :=
  DrivenG.rekey hx he hph hws hh hs

/-- The records that carry `data` from a connected client whose secrets are `e` and whose next
sequence number is `ws`. Section 5.5 limits the records under one key, so after `2^24` of them a
KeyUpdate comes first, and `e'` has the next generation's secret. -/
def SentData (e e' : Tls.Spec.Established) (ws : Nat) (data o : ByteArray) : Prop :=
  ∃ u seq k r, ((e' = e ∧ seq = ws ∧ u = ByteArray.empty) ∨
      (Tls.Spec.updateClient e = some e' ∧ seq = 0 ∧ ∃ k0,
        Tls.Spec.trafficKeys e.suite e.clientApp = some k0 ∧
        Tls.Spec.protectRecord e.suite k0.key k0.iv ws .handshake Tls.Spec.keyUpdateMessage 0 =
          some u)) ∧
    Tls.Spec.trafficKeys e'.suite e'.clientApp = some k ∧
    Tls.Spec.protectRecord e'.suite k.key k.iv seq .applicationData data 0 = some r ∧ o = u ++ r

/-- `SentData` at the sequence number `seq` of the record of application data: `ws`, or 0 under
the next generation's key after a KeyUpdate. -/
def SentAt (e e' : Tls.Spec.Established) (ws seq : Nat) (data o : ByteArray) : Prop :=
  ∃ u k r, ((e' = e ∧ seq = ws ∧ u = ByteArray.empty) ∨
      (Tls.Spec.updateClient e = some e' ∧ seq = 0 ∧ ∃ k0,
        Tls.Spec.trafficKeys e.suite e.clientApp = some k0 ∧
        Tls.Spec.protectRecord e.suite k0.key k0.iv ws .handshake Tls.Spec.keyUpdateMessage 0 =
          some u)) ∧
    Tls.Spec.trafficKeys e'.suite e'.clientApp = some k ∧
    Tls.Spec.protectRecord e'.suite k.key k.iv seq .applicationData data 0 = some r ∧ o = u ++ r

theorem SentAt.sent {e e' : Tls.Spec.Established} {ws seq : Nat} {data o : ByteArray}
    (h : SentAt e e' ws seq data o) : SentData e e' ws data o := by
  obtain ⟨u, k, r, h1, h2, h3, h4⟩ := h
  exact ⟨u, seq, k, r, h1, h2, h3, h4⟩

theorem key_update_after : connection.KEY_UPDATE_AFTER ⦃ n => n.val = keyUpdateAfter ⦄ := by
  unfold connection.KEY_UPDATE_AFTER
  step as ⟨n, hn⟩
  rw [hn]; norm_num [keyUpdateAfter, U64.size, U64.numBits, Nat.shiftLeft_eq]

theorem key_update_record : connection.KEY_UPDATE_RECORD ⦃ n => n.val = 27 ⦄ := by
  unfold connection.KEY_UPDATE_RECORD
  have h16 : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  have hkm : (Slice.len (Array.to_slice connection.KEY_UPDATE_MESSAGE)).val = 5 := by
    simp [Array.to_slice]
  have h5 := header_len
  simp only [lift, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  omega

/-- Why a write by the connected client with secrets `e` fails on its own, `ws` records sent under
its key: past the key limit with no KeyUpdate left (section 4.7.3), the provider fails, or the
record protection that the specification computes fails, for the KeyUpdate or for the data. -/
def WriteWhy (inst : provider.Provider P H K E D) (p : P) (e : Tls.Spec.Established) (ws : Nat)
    (err : error.Error) : Prop :=
  (err = .Bound .InternalError .KeyUpdates ∧ Tls.Spec.maxKeyUpdates ≤ e.keyUpdatesSent ∧ keyUpdateAfter ≤ ws) ∨
    (err = .Provider ∧ ProviderFails inst p) ∨
    (err = .Provider ∧ ∃ k, Tls.Spec.trafficKeys e.suite e.clientApp = some k ∧
      Tls.Spec.protectRecord e.suite k.key k.iv ws .handshake Tls.Spec.keyUpdateMessage 0 = none) ∨
    (err = .Provider ∧ ∃ e' ws' k data, ((e' = e ∧ ws' = ws) ∨
        (Tls.Spec.updateClient e = some e' ∧ ws' = 0)) ∧ data.size ≤ 2 ^ 14 ∧
      Tls.Spec.trafficKeys e'.suite e'.clientApp = some k ∧
      Tls.Spec.protectRecord e'.suite k.key k.iv ws' .applicationData data 0 = none)

theorem WriteWhy.own {inst : provider.Provider P H K E D} {p : P} {e : Tls.Spec.Established}
    {ws : Nat} {err : error.Error} (h : WriteWhy inst p e ws err) : Own err := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [Own, LocalErr]

theorem WriteWhy.ne {inst : provider.Provider P H K E D} {p : P} {e : Tls.Spec.Established}
    {ws : Nat} {err : error.Error} (h : WriteWhy inst p e ws err) : err ≠ .BufferFull := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-- `refresh_write_key` on a connected client: under the key limit afterwards, through a KeyUpdate
when it was reached. Without room for that, nothing changes, and with no KeyUpdate left the write
fails (sections 4.7.3 and 5.5). -/
theorem refresh_spec (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) {e : Tls.Spec.Established}
    (hs : c.session = .connected e) {ws : Nat} (hws : ws ≤ keyUpdateAfter) {cn : handshake.Connected}
    (hph : x.phase = .Live (.Connected cn)) (he : EstRep env cn e)
    (hl : Live inst e.suite x.io e.serverApp e.clientApp c.seq ws) :
    connection.Connection.refresh_write_key inst x env.p ⦃ y =>
      y.2 = { x with phase := y.2.phase, io := y.2.io } ∧ y.2.io.out.val.length ≤ outCap ∧
      match y.1 with
      | .Ok _ => ∃ cn' e' ws' u, y.2.phase = .Live (.Connected cn') ∧ EstRep env cn' e' ∧
          ws' < keyUpdateAfter ∧
          Live inst e'.suite y.2.io e'.serverApp e'.clientApp c.seq ws' ∧
          bs y.2.io.out.val = bs x.io.out.val ++ u ∧
          ((e' = e ∧ ws' = ws ∧ u = ByteArray.empty) ∨
            (Tls.Spec.updateClient e = some e' ∧ ws' = 0 ∧ ∃ k0,
              Tls.Spec.trafficKeys e.suite e.clientApp = some k0 ∧
              Tls.Spec.protectRecord e.suite k0.key k0.iv ws .handshake Tls.Spec.keyUpdateMessage 0 =
                some u))
      | .Err err => (err = .BufferFull ∧ y.2 = x) ∨
          (WriteWhy inst env.p e ws err ∧ Keyed inst y.2.io) ⦄ := by
  obtain ⟨w, hwr, k, hk, hiv, hp⟩ := hl.write
  have h24 : keyUpdateAfter = 16777216 := by unfold keyUpdateAfter; norm_num
  have hseq : w.seq.val = ws := by
    have := hp.seq
    cases hexh : w.exhausted with
    | true => rw [hexh] at this; simp at this; omega
    | false => rw [hexh] at this; simpa using this.symm
  unfold connection.Connection.refresh_write_key
  rw [hwr]
  simp only [record.Protection.sequence, bind_ok]
  apply WP.spec_bind (Pₘ := fun p : Option (record.Protection K) × Bool =>
    p = (x.io.write, decide (keyUpdateAfter ≤ ws)))
  · step with key_update_after as ⟨i, hi⟩
    rw [hwr]
    congr 1
    rw [decide_eq_decide, ← hseq, ← hi]
    exact ⟨rfl, Iff.rfl⟩
  rintro _ rfl
  simp only [uncurry_apply_pair]
  by_cases hdue : keyUpdateAfter ≤ ws
  swap
  · rw [decide_eq_false hdue]
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    refine ⟨trivial, hl.cap, cn, e, ws, ByteArray.empty, hph, he, by omega, ?_, by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩
    exact ⟨hl.cap, hl.read, hl.write⟩
  rw [decide_eq_true hdue]
  simp only [ite_true]
  step with room_spec inst x.io hl.cap as ⟨room, hroom⟩
  step with key_update_record as ⟨kr, hkr⟩
  by_cases hfull : room < kr
  · rw [ite_of_pos hfull, WP.spec_ok]
    exact ⟨rfl, hl.cap, Or.inl ⟨rfl, rfl⟩⟩
  rw [ite_of_neg hfull]
  have hfull : ¬ room.val < kr.val := hfull
  have hcap := hl.cap
  rw [hph]
  simp only [core.mem.replace]
  step with max_key_updates as ⟨m, hm⟩
  by_cases hlim : cn.key_updates_sent >= m
  · rw [ite_of_pos hlim, WP.spec_ok]
    have hlim : m.val ≤ cn.key_updates_sent.val := hlim
    exact ⟨rfl, hl.cap, Or.inr ⟨Or.inl ⟨rfl, by rw [← he.updates, ← hm]; exact hlim, hdue⟩,
      hl.keyed⟩⟩
  rw [ite_of_neg hlim]
  have hlim : e.keyUpdatesSent < Tls.Spec.maxKeyUpdates := by
    have : ¬ m.val ≤ cn.key_updates_sent.val := hlim
    rw [← he.updates, ← hm]; omega
  have hmax : Tls.Spec.maxKeyUpdates = 281474976710655 := by
    norm_num [Tls.Spec.maxKeyUpdates]
  have hu := he.updates
  step with update_write_key_spec law klaw { x with phase := connection.Phase.Closed } cn.suite
    cn.client_app he.clientW hl.cap (by rw [he.suite, he.client]; exact hl.write) (update_seq hws)
    as ⟨r, x1, u1, u2, u3, o, uo, u5⟩
  have hself : ∀ ph, { x1 with phase := ph } = ({ x with phase := ph, io := x1.io } :
      connection.Connection P H K E D) := by intro ph; rw [u1]
  cases r with
  | Err err =>
    question
    obtain ⟨u6, u7⟩ := u5
    refine ⟨by rw [u1], u2, Or.inr ⟨?_, u6⟩⟩
    rw [he.suite, he.client] at u7
    rcases u7 with ⟨rfl, hb⟩ | ⟨rfl, u7⟩ | ⟨rfl, u7⟩
    · omega
    · exact Or.inr (Or.inl ⟨rfl, u7⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, u7⟩))
  | Ok next =>
    question
    step as ⟨i3, hi3⟩
    obtain ⟨v1, v2, v3, k0, r, v4, v5, v6⟩ := u5
    rw [he.suite, he.client] at v2 v4
    rw [he.suite] at v3 v5
    refine ⟨by rw [hself], u2, _,
      { e with clientApp := sec next, keyUpdatesSent := e.keyUpdatesSent + 1 }, 0, r, rfl, ?_,
      by omega, ⟨u2, ?_, v3⟩, v6, Or.inr ⟨?_, rfl, k0, v4, v5⟩⟩
    · exact
        { he with clientW := v1, client := rfl,
                  updates := by show i3.val = e.keyUpdatesSent + 1; rw [hi3, hu] }
    · rw [show x1.io.read = x.io.read from u3]; exact hl.read
    · unfold Tls.Spec.updateClient; simp only [hlim, ite_true, v2]; rfl

/-- What a write that found no room leaves sent: nothing, under the secrets `e`, or the KeyUpdate
of section 4.6.3 protected at `ws` under `e`'s key, with `e'` the next generation's secrets. -/
def Queued (e e' : Tls.Spec.Established) (ws : Nat) (u : ByteArray) : Prop :=
  (e' = e ∧ u = ByteArray.empty) ∨
    (Tls.Spec.updateClient e = some e' ∧ ∃ k0, Tls.Spec.trafficKeys e.suite e.clientApp = some k0 ∧
      Tls.Spec.protectRecord e.suite k0.key k0.iv ws .handshake Tls.Spec.keyUpdateMessage 0 = some u)

/-- `Connection::send`: one record of application data, or nothing for want of room. The record is
at the sequence number of the client's write state, which it moves one on (section 5.3). For want
of room, the client is left with what `Queued` says. -/
theorem send_seq_spec (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) {e : Tls.Spec.Established}
    (hs : c.session = .connected e) (data : Slice Std.U8) :
    connection.Connection.send inst x env.p data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          ∃ e' ws seq o, DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            ws ≤ keyUpdateAfter ∧ SentAt e e' ws seq (bs (data.val.take n.val)) o ∧
            bs y.2.io.out.val = bs x.io.out.val ++ o ∧
            (∃ p, x.io.write = some p ∧ DirRep inst e.suite e.clientApp ws p) ∧
            ∃ p', y.2.io.write = some p' ∧ DirRep inst e'.suite e'.clientApp (seq + 1) p'
      | .Err err => (err = .BufferFull ∧ ∃ e' ws u,
            (∃ p, x.io.write = some p ∧ DirRep inst e.suite e.clientApp ws p) ∧ Queued e e' ws u ∧
            DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            bs y.2.io.out.val = bs x.io.out.val ++ u) ∨
          (∃ ws, WriteWhy inst env.p e ws err ∧ y.2.io.out.val.length ≤ outCap ∧
            Keyed inst y.2.io) ⦄ := by
  obtain ⟨st, ws, hph, hws, hh⟩ := hx.between.live
  have hh' := hh
  rw [hs] at hh'
  obtain ⟨cn, rfl, he, hl⟩ := hh'
  unfold connection.Connection.send
  step with refresh_spec law klaw hx hs hws hph he hl as ⟨r, x1, a1, a2, a3⟩
  cases r with
  | Err err =>
    question
    rcases a3 with ⟨rfl, rfl⟩ | ⟨a4, a5⟩
    · refine Or.inl ⟨rfl, e, ws, ByteArray.empty, hl.write, Or.inl ⟨rfl, rfl⟩, ?_, by simp⟩
      have : ({ c with session := .connected e } : Tls.Spec.Connection) = c := by rw [← hs]
      rw [this]; exact hx
    · exact Or.inr ⟨ws, a4, a2, a5⟩
  | Ok u =>
  question
  obtain ⟨cn', e', ws', u, b1, b2, b3, b4, b5, b6⟩ := a3
  have hq : Queued e e' ws u := by
    rcases b6 with ⟨c1, -, c3⟩ | ⟨c1, -, c3⟩
    · exact Or.inl ⟨c1, c3⟩
    · exact Or.inr ⟨c1, c3⟩
  have hstep : (Tls.Spec.Session.connected e' = c.session ∨ ∃ e₁ e₂,
      c.session = .connected e₁ ∧ Tls.Spec.updateClient e₁ = some e₂ ∧
        Tls.Spec.Session.connected e' = .connected e₂) := by
    rcases b6 with ⟨rfl, -⟩ | ⟨b6, -⟩
    · exact Or.inl hs.symm
    · exact Or.inr ⟨e, e', hs, b6, rfl⟩
  have hd1 : DrivenG dual inst Abs env cfg h k0 x1 { c with session := .connected e' } rcv dlv :=
    hx.rekey a1 b1 (by omega) ⟨cn', rfl, b2, b4⟩ hstep
  have h5 := header_len
  have h16 : suite.TAG_LEN.val = 16 := by simp [suite.TAG_LEN]
  step as ⟨i, hi⟩
  step as ⟨overhead, hov⟩
  step with room_spec inst x1.io a2 as ⟨room, hroom⟩
  simp only [lift, bind_ok]
  step with max_plaintext_spec as ⟨m, hm⟩
  set n := core.cmp.impls.OrdUsize.min
    (core.cmp.impls.OrdUsize.min (Slice.len data) m)
    (core.num.Usize.saturating_sub room overhead) with hn
  have hsat : (core.num.Usize.saturating_sub room overhead).val = room.val - overhead.val := by
    have := room.hBounds
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
      BitVec.toNat_ofNat] at this ⊢
    exact Nat.mod_eq_of_lt (by omega)
  have hnv : n.val = min (min data.val.length (2 ^ 14)) (outCap - x1.io.out.val.length - 22) := by
    rw [hn, core.cmp.impls.OrdUsize.min_val, core.cmp.impls.OrdUsize.min_val, hsat, hm, hroom,
      Slice.len_val, show overhead.val = 22 from by omega]
  apply WP.spec_bind (Pₘ := fun b : Bool => b = decide (n.val = 0 ∧ 0 < data.val.length))
  · unfold connection.is_stuck
    by_cases h0 : n = 0#usize
    · rw [ite_of_pos h0]
      simp only [core.slice.Slice.is_empty, bind_ok, WP.spec_ok]
      have h0 : n.val = 0 := by rw [h0]; rfl
      rw [h0]
      cases hd : data.val <;> simp [hd, Slice.length]
    · rw [ite_of_neg h0]
      have h0 : n.val ≠ 0 := fun h => h0 (UScalar.val_eq_imp _ _ h)
      simp [h0]
  rintro _ rfl
  by_cases hst : n.val = 0 ∧ 0 < data.val.length
  · rw [decide_eq_true hst]
    simp only [ite_true, WP.spec_ok]
    exact Or.inl ⟨trivial, e', ws, u, hl.write, hq, hd1, b5⟩
  rw [decide_eq_false hst]
  simp only [Bool.false_eq_true, ite_false]
  step as ⟨s, hsv, _⟩
  have hsv : s.val = data.val.take n.val := by rw [hsv]; simp [List.slice]
  have hsl : s.val.length = n.val := by rw [hsv, List.length_take]; omega
  obtain ⟨w, hwr, k, hk, hiv, hp⟩ := b4.write
  have h24 : keyUpdateAfter = 16777216 := by unfold keyUpdateAfter; norm_num
  step with seal_io_spec x1.io a2 hwr hp hiv (update_seq (by omega)) .ApplicationData s (by omega)
    as ⟨r1, io', q1, q2, q3, q4⟩
  cases r1 with
  | Err err =>
    question
    obtain ⟨q4, qk, ⟨rfl, q5, -⟩ | ⟨rfl, hpr⟩⟩ := q4
    · exact Or.inl ⟨rfl, e', ws, u, hl.write, hq, by rw [q5]; exact hd1, by rw [q5]; exact b5⟩
    · refine Or.inr ⟨ws, Or.inr (Or.inr (Or.inr ⟨rfl, e', ws', k, bs s.val, ?_, by rw [bs_size]; omega,
        hk, hpr⟩)), q1, qk⟩
      rcases b6 with ⟨c1, c2, -⟩ | ⟨c1, c2, -⟩
      · exact Or.inl ⟨c1, c2⟩
      · exact Or.inr ⟨c1, c2⟩
  | Ok v =>
    question
    obtain ⟨r, q4, q5, w', q6, q7⟩ := q4
    rw [hsv] at q4
    refine ⟨by omega, by omega, e', ws, ws', u ++ r, ?_, hws, ?_, by
      rw [q5, b5, ByteArray.append_assoc], hl.write, w', q6, k, hk, hiv, q7⟩
    · exact hd1.rekey (x' := { x1 with io := io' }) rfl b1 (ws := ws' + 1) (s := .connected e') (by omega)
        ⟨cn', rfl, b2, q1, by rw [q2]; exact b4.read, w', q6, k, hk, hiv, q7⟩ (Or.inl rfl)
    · refine ⟨u, k, r, ?_, hk, q4, rfl⟩
      rcases b6 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · exact Or.inl ⟨c1, c2, c3⟩
      · exact Or.inr ⟨c1, c2, c3⟩

/-- `Connection::send`: one record of application data, or nothing for want of room. -/
theorem send_spec (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) {e : Tls.Spec.Established}
    (hs : c.session = .connected e) (data : Slice Std.U8) :
    connection.Connection.send inst x env.p data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          ∃ e' ws o, DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            ws ≤ keyUpdateAfter ∧ SentData e e' ws (bs (data.val.take n.val)) o ∧
            bs y.2.io.out.val = bs x.io.out.val ++ o
      | .Err err => (err = .BufferFull ∧ ∃ e' o,
            DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            bs y.2.io.out.val = bs x.io.out.val ++ o) ∨
          (∃ ws, WriteWhy inst env.p e ws err ∧ y.2.io.out.val.length ≤ outCap ∧
            Keyed inst y.2.io) ⦄ := by
  refine WP.spec_mono (send_seq_spec law klaw hx hs data) fun y hy => ?_
  rcases y with ⟨r1, y2⟩
  cases r1 with
  | Ok n =>
    obtain ⟨k1, k2, e', ws, seq, o, k3, k4, k5, k6, -⟩ := hy
    exact ⟨k1, k2, e', ws, o, k3, k4, k5.sent, k6⟩
  | Err e =>
    rcases hy with ⟨k1, e', ws, o, -, -, k2, k3⟩ | k
    · exact Or.inl ⟨k1, e', o, k2, k3⟩
    · exact Or.inr k

/-- `Connection::write` on a connected client: section 5's records of application data under the
client's key, at the sequence number of its write state, which the record moves one on (section
5.3). `BufferFull` leaves the connection as it was, or with the KeyUpdate of `Queued` sent. -/
theorem write_seq_spec (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) (data : Slice Std.U8) :
    connection.Connection.write inst x env.p data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          ∃ e e' ws seq o, c.session = .connected e ∧
            DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            ws ≤ keyUpdateAfter ∧ SentAt e e' ws seq (bs (data.val.take n.val)) o ∧
            bs y.2.io.out.val = bs x.io.out.val ++ o ∧
            (∃ p, x.io.write = some p ∧ DirRep inst e.suite e.clientApp ws p) ∧
            ∃ p', y.2.io.write = some p' ∧ DirRep inst e'.suite e'.clientApp (seq + 1) p'
      | .Err err => (err = .Closed ∧ y.2 = x ∧ c.session.handshaking = true) ∨
          (err = .BufferFull ∧ ∃ e, c.session = .connected e ∧ ∃ e' ws u,
            (∃ p, x.io.write = some p ∧ DirRep inst e.suite e.clientApp ws p) ∧ Queued e e' ws u ∧
            DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            bs y.2.io.out.val = bs x.io.out.val ++ u) ∨
          (∃ e ws, c.session = .connected e ∧ WriteWhy inst env.p e ws err ∧
            y.2.phase = .Failed err ∧ y.2.io.out.val.length ≤ outCap) ⦄ := by
  obtain ⟨st, ws, hph, hws, hh⟩ := hx.between.live
  unfold connection.Connection.write
  rw [live_spec inst x hph]
  simp only [bind_ok]
  question
  step with is_connected_spec inst x hph as ⟨b, hb⟩
  by_cases hcon : isConnected st = true
  swap
  · rw [hb, ite_of_neg hcon, WP.spec_ok]
    exact Or.inl ⟨rfl, rfl, by rw [handshaking_spec hh]; simpa using hcon⟩
  rw [hb, ite_of_pos hcon]
  obtain ⟨e, hs⟩ : ∃ e, c.session = .connected e := by
    have := handshaking_spec hh
    rw [hcon] at this
    cases hc : c.session <;> rw [hc] at this <;>
      first | exact ⟨_, rfl⟩ | (simp [Tls.Spec.Session.handshaking] at this)
  step with send_seq_spec law klaw hx hs data as ⟨r, x1, hy⟩
  cases r with
  | Ok n =>
    obtain ⟨h1, h2, e', ws', sq, o, h3⟩ := hy
    simp only [WP.spec_ok]
    exact ⟨h1, h2, e, e', ws', sq, o, hs, h3⟩
  | Err err =>
    rcases hy with ⟨rfl, hy⟩ | ⟨ws1, hwhy, hcap, hkey⟩
    · simp only [WP.spec_ok]
      exact Or.inr (Or.inl ⟨trivial, e, hs, hy⟩)
    have hne := hwhy.ne
    have hf := fail_own_spec x1 err hwhy.own hcap hkey
    cases err <;> first
      | exact absurd rfl hne
      | (step with hf as ⟨e1, x2, f1, f2, f3, f4⟩
         exact Or.inr (Or.inr ⟨e, ws1, hs, by rw [f1]; exact hwhy, by rw [f1]; exact f2, f4⟩))

/-- `Connection::write` on a connected client: section 5's records of application data under the
client's key. `BufferFull` leaves the connection as it was, or with a KeyUpdate sent. -/
theorem write_spec (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) (data : Slice Std.U8) :
    connection.Connection.write inst x env.p data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          ∃ e e' ws o, c.session = .connected e ∧
            DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            ws ≤ keyUpdateAfter ∧ SentData e e' ws (bs (data.val.take n.val)) o ∧
            bs y.2.io.out.val = bs x.io.out.val ++ o
      | .Err err => (err = .Closed ∧ y.2 = x ∧ c.session.handshaking = true) ∨
          (err = .BufferFull ∧ ∃ e' o,
            DrivenG dual inst Abs env cfg h k0 y.2 { c with session := .connected e' } rcv dlv ∧
            bs y.2.io.out.val = bs x.io.out.val ++ o) ∨
          (∃ e ws, c.session = .connected e ∧ WriteWhy inst env.p e ws err ∧
            y.2.phase = .Failed err ∧ y.2.io.out.val.length ≤ outCap) ⦄ := by
  refine WP.spec_mono (write_seq_spec law klaw hx data) fun y hy => ?_
  rcases y with ⟨r1, y2⟩
  cases r1 with
  | Ok n =>
    obtain ⟨k1, k2, e, e', ws, seq, o, k3, k4, k5, k6, k7, -⟩ := hy
    exact ⟨k1, k2, e, e', ws, o, k3, k4, k5, k6.sent, k7⟩
  | Err e =>
    rcases hy with k | ⟨k1, -, -, e', ws, o, -, -, k2, k3⟩ | k
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k1, e', o, k2, k3⟩)
    · exact Or.inr (Or.inr k)

/-! ## Reading -/

/-- `Connection::read`: the next octets of the application data, in order. -/
theorem read_spec (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) (out : Slice Std.U8) :
    connection.Connection.read inst x out ⦃ r y out' => ∃ n : Std.Usize, r = .Ok n ∧
      n.val ≤ out.val.length ∧ out'.val.length = out.val.length ∧
      out'.val.drop n.val = out.val.drop n.val ∧
      (n.val = 0 → out.val.length = 0 ∨ x.plain_at = x.plain_end) ∧ y.io = x.io ∧
      DrivenG dual inst Abs env cfg h k0 y c rcv (dlv ++ bs (out'.val.take n.val)) ⦄ := by
  obtain ⟨st, ws, hph, hws, hh⟩ := hx.between.live
  unfold connection.Connection.read
  by_cases hidle : x.plain_at = x.plain_end
  · rw [ite_of_pos hidle, hph]
    simp only [WP.spec_ok, uncurry_apply_pair]
    exact ⟨0#usize, rfl, by simp, rfl, rfl, fun _ => Or.inr hidle, rfl, by simpa [bs_nil] using hx⟩
  rw [ite_of_neg hidle]
  obtain ⟨hb, hr⟩ := hx
  rcases hr with ⟨h1, -⟩ | ⟨hrun, data, hrec, hlt, hle, hdata⟩
  · exact absurd h1 hidle
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  set n := core.cmp.impls.OrdUsize.min (Slice.len out) i1 with hn
  have hnv : n.val = min out.val.length (x.plain_end.val - x.plain_at.val) := by
    rw [hn, core.cmp.impls.OrdUsize.min_val, hi1, Slice.len_val]
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨i2, hi2⟩
  step as ⟨s1, hs1, hs1l⟩
  have hs1 : s1.val = (x.rx.val.take i2.val).drop x.plain_at.val := by
    rw [hs1]; simp [List.slice, List.drop_take]
  have hs1l : s1.val.length = n.val := by rw [hs1]; simp only [List.length_drop, List.length_take]; omega
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1
    (by rw [hsl]; exact hs1l.symm) as ⟨s2, hs2⟩
  have hout : (back s2).val = s1.val ++ out.val.drop n.val := by
    rw [hback, hs2]
    have := setSlice_mid [] (out.val.take n.val) (out.val.drop n.val) s1.val 0 rfl
      (by rw [hs1l, List.length_take]; omega)
    simpa using this
  have htake : (back s2).val.take n.val = s1.val := by rw [hout, List.take_left' hs1l]
  have hdrop : (back s2).val.drop n.val = out.val.drop n.val := by rw [hout, List.drop_left' hs1l]
  have hlen : (back s2).val.length = out.val.length := by
    rw [hout, List.length_append, hs1l, List.length_drop]; omega
  have hsplit : data = bs s1.val ++ bs ((x.rx.val.take x.plain_end.val).drop i2.val) := by
    rw [hdata, ← bs_append, hs1]
    congr 1
    have : (x.rx.val.take i2.val) = (x.rx.val.take x.plain_end.val).take i2.val := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [this, ← List.drop_append_of_le_length (by simp; omega), List.take_append_drop]
  by_cases hend : i2 = x.plain_end
  · rw [ite_of_pos hend]
    simp only [alloc.vec.Vec.clear, bind_ok, WP.spec_ok, uncurry_apply_pair]
    refine ⟨n, rfl, by omega, hlen, hdrop, by omega, rfl, { hb with }, Or.inl ⟨rfl, Or.inl ?_, ?_,
      ?_, rcv, hrun, ?_⟩⟩
    · simp
    · intro _; rfl
    · rw [htake, hrec, hsplit, hend]
      rw [List.drop_of_length_le (by simp)]; simp [bs_nil]
    · simp [bs_nil]
  · rw [ite_of_neg hend]
    simp only [WP.spec_ok, uncurry_apply_pair]
    have hend : i2.val ≠ x.plain_end.val := fun h => hend (UScalar.val_eq_imp _ _ h)
    refine ⟨n, rfl, by omega, hlen, hdrop, by omega, rfl, { hb with }, Or.inr ⟨hrun, _, ?_, ?_,
      hle, rfl⟩⟩
    · rw [htake, hrec, hsplit, ByteArray.append_assoc]
    · show i2.val < x.plain_end.val; omega

/-! ## Closing, and the output -/

/-- `Connection::close`: the `close_notify` alert (section 6.1), and nothing after it. -/
theorem close_spec (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) :
    connection.Connection.close inst x ⦃ y => y.phase = .Closed ∧
      y.io.out.val.length ≤ outCap ∧ ∃ ws, ws ≤ keyUpdateAfter ∧
        Alerted c.session ws .closeNotify (bs x.io.out.val) (bs y.io.out.val) ⦄ := by
  obtain ⟨st, ws, hph, hws, hh⟩ := hx.between.live
  unfold connection.Connection.close
  rw [hph]
  simp only [bind_ok, uncurry_apply_pair]
  rw [ite_of_pos trivial]
  step with send_alert_spec (holds_write hh) hx.between.cap (update_seq hws) .CloseNotify
    .closeNotify rfl as ⟨io', i1, i2⟩
  exact ⟨i1, ws, hws, i2⟩

theorem holds_out {rs ws : Nat} {io : connection.Io P H K E D} {st : handshake.State P H K E D}
    {s : Tls.Spec.Session} (hh : HoldsG dual inst Abs env rs ws io st s) (v : alloc.vec.Vec Std.U8)
    (hv : v.val.length ≤ outCap) : HoldsG dual inst Abs env rs ws { io with out := v } st s := by
  cases s <;> simp only [HoldsG] at hh
  case connected =>
    obtain ⟨c, h1, h2, h3⟩ := hh
    exact ⟨c, h1, h2, hv, h3.read, h3.write⟩
  all_goals
    obtain ⟨h0, hh⟩ := hh
    cases st <;> simp only [StateRepG] at hh
    first
      | exact ⟨h0, hh.1, hv, hh.2.2⟩
      | exact ⟨h0, hh.1, hv, hh.2.read, hh.2.write⟩

/-- `Connection::consume_output` drops the octets sent. -/
theorem consume_output_spec (hx : DrivenG dual inst Abs env cfg h k0 x c rcv dlv) (n : Std.Usize)
    (hn : n.val ≤ x.io.out.val.length) :
    connection.Connection.consume_output inst x n ⦃ y =>
      DrivenG dual inst Abs env cfg h k0 y c rcv dlv ∧ y.io.out.val = x.io.out.val.drop n.val ⦄ := by
  obtain ⟨hb, hr⟩ := hx
  obtain ⟨st, ws, hph, hws, hh⟩ := hb.live
  have hcap := hb.cap
  have hlv : (alloc.vec.Vec.len x.io.out).val = x.io.out.val.length := by simp
  unfold connection.Connection.consume_output
  dsimp only
  rw [(massert_ok _).mpr (show n ≤ alloc.vec.Vec.len x.io.out from by
    show n.val ≤ (alloc.vec.Vec.len x.io.out).val; omega)]
  simp only [bind_ok]
  unfold connection.drop_front
  rw [ite_of_pos (by simpa using hn)]
  simp only [bind_ok, WP.spec_ok]
  refine ⟨⟨{ hb with live := ⟨st, ws, hph, hws, holds_out hh _ ?_⟩ }, hr⟩, ?_⟩
  · simp; omega
  · simp

end

end TlsClient.SessionP
