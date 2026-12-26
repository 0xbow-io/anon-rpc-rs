import TlsClient.Proofs.Msgs12

/-!
# The TLS 1.2 client's records (RFC 5246 sections 6.2 and 7.1)

`Connection12::record` takes the record in its receive buffer as `Tls.Spec.Tls12.Receives12`,
`Refuses12` and `Ended12` have it, or refuses it in one of the cases `RecAlt12` names.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.Rec12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P TlsClient.SessionP
  TlsClient.Ccs12P TlsClient.MessageP TlsClient.Send12P TlsClient.Hello12P TlsClient.Cert12P
  TlsClient.Ske12P TlsClient.Flight12P TlsClient.ScheduleP TlsClient.MachineP TlsClient.Offer12P
  TlsClient.SuiteP TlsClient.PrfP TlsClient.Dispatch12P TlsClient.Step12P TlsClient.Msgs12P
open Tls.Spec.Tls12 (RecordAead Session12 Sent12 Accepted Config12 clientStep12 Conn12 Reads12
  Receives12 Refuses12 Ended12)

variable {P V H K E D H' K' E' D' Pk : Type} {F : error.Error → Prop}

/-! ## The specification's steps -/

/-- Messages change only the session, the pending octets and what is sent. -/
theorem reads_keeps {cfg : Config12 Pk} {c c' : Conn12} (h : Reads12 cfg c c') :
    c'.seq = c.seq ∧ c'.alerts = c.alerts ∧ c'.received = c.received ∧ c'.closed = c.closed ∧
      c'.session.readKeys = c.session.readKeys := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | message _ _ _ _ hs ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    exact ⟨a, b, c, d, by rw [(step_keys hs).1, e]⟩

theorem keys_next (c : Conn12) : { c with seq := c.nextSeq }.keys = nextKeys c.keys := by
  unfold Conn12.keys Conn12.nextSeq nextKeys
  cases c.session.readKeys <;> rfl

/-! ## The connection between records -/

/-- The connection at a record boundary is the specification's client `c`. The client takes alerts
only whole, so `c.alerts` stays empty. -/
structure Between12 (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk)
    (x : tls12.connection.Connection12 P H K E D) (c : Conn12) : Prop where
  live : ∃ st, x.phase = .Live st ∧ StateRep12 Abs alpn cfg x.offer st c.session
  config : CfgRep12 cfg alpn x.offer
  cap : x.out.val.length ≤ outCap
  write : WriteRep I x
  keys : KeysRep I x.read c.keys
  pend : PendingRep I c.session x.pending_read
  wkeys : WriteKeys12 I c.session x.write
  pending : c.pending = bs x.hs.val
  part : Tls.Spec.IsPartial c.pending
  short : x.hs.val.length < 4 + 65535
  alerts : c.alerts = ByteArray.empty
  closed : x.peer_closed = c.closed
  empties : x.empty_records.val ≤ 32

/-- What a record leaves in the receive buffer: nothing, or application data that waits to be
read. -/
def Waiting12 (x : tls12.connection.Connection12 P H K E D) (data : ByteArray) : Prop :=
  (data = ByteArray.empty ∧ x.rx.val = [] ∧ x.plain_at = x.plain_end) ∨
    (x.plain_at.val < x.plain_end.val ∧ x.plain_end.val ≤ x.rx.val.length ∧
      data = bs ((x.rx.val.take x.plain_end.val).drop x.plain_at.val))

/-- The Rust's count of empty application data records in a row, after the record `r`. -/
def emptiesAfter (c : Conn12) (r : Tls.Spec.Record) (n : Nat) : Nat :=
  match Tls.Spec.Tls12.openRecord12 c.keys r with
  | .ok (.applicationData, x) => if x.size = 0 then n + 1 else 0
  | _ => n

/-- The records the specification takes and the Rust refuses, each with its condition and alert,
`n` being the Rust's count of empty application data records before `r`. -/
inductive RecAlt12 (F : error.Error → Prop) (cfg : Config12 Pk) (c : Conn12) (r : Tls.Spec.Record) (n out0 : Nat) :
    error.Error → Bool → Prop where
  /-- A message of the record that `MsgAlt12` names. -/
  | message {x msg rest : ByteArray} {c' : Conn12} {e : error.Error}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.handshake, x)) (hx : x.size ≠ 0)
      (h : Reads12 cfg { c with seq := c.nextSeq, pending := c.pending ++ x } c')
      (hp : c'.pending = msg ++ rest) (hm : Tls.Spec.IsMessage msg) {used : Nat} {full : Bool}
      (ha : MsgAlt12 cfg F c'.session msg used e full) (hu : QuietAfter c.sent c'.sent → used = out0) :
      RecAlt12 F cfg c r n out0 e full
  /-- PostHandshakeBound: a 65th whole message in one record, `unexpected_message`. -/
  | postHandshake {x msg rest : ByteArray} {c' : Conn12}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.handshake, x)) (hx : x.size ≠ 0)
      (h : Reads12 cfg { c with seq := c.nextSeq, pending := c.pending ++ x } c')
      (hc : c'.sent.length = c.sent.length + 64) (hp : c'.pending = msg ++ rest)
      (hm : Tls.Spec.IsMessage msg) :
      RecAlt12 F cfg c r n out0 (.Bound .UnexpectedMessage .PostHandshakeMessages) false
  /-- HandshakeMessageBound: a message whose length is over 65535, `unexpected_message`. -/
  | messageBound {x : ByteArray} {c' : Conn12}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.handshake, x)) (hx : x.size ≠ 0)
      (h : Reads12 cfg { c with seq := c.nextSeq, pending := c.pending ++ x } c')
      (hl : HeaderTooLong c'.pending) :
      RecAlt12 F cfg c r n out0 (.Bound .UnexpectedMessage .HandshakeMessage) false
  /-- HandshakeAtCcs: a handshake record while the client waits for the ChangeCipherSpec,
  `unexpected_message`. -/
  | atCcs {x : ByteArray} {e : error.Error}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.handshake, x)) (hx : x.size ≠ 0)
      (hw : c.session.waitingCcs = true) (he : errAlert e = some .unexpectedMessage) :
      RecAlt12 F cfg c r n out0 e false
  /-- InterleavedAlert: an alert record inside a handshake message, `unexpected_message`. -/
  | interleavedAlert {x : ByteArray} {e : error.Error}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.alert, x)) (hx : x.size ≠ 0)
      (hp : c.pending ≠ ByteArray.empty) (he : errAlert e = some .unexpectedMessage) :
      RecAlt12 F cfg c r n out0 e false
  /-- AlertNotWhole: an alert record of other than one whole alert, `decode_error`. -/
  | alertNotWhole {x : ByteArray} {e : error.Error}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.alert, x)) (hx : x.size ≠ 0)
      (h2 : x.size ≠ 2) (hp : c.pending = ByteArray.empty) (he : errAlert e = some .decodeError) :
      RecAlt12 F cfg c r n out0 e false
  /-- InterleavedApplicationData: application data inside a handshake message,
  `unexpected_message`. -/
  | interleavedData {x : ByteArray} {e : error.Error}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.applicationData, x))
      (hs : c.session.negotiating = false) (hp : c.pending ≠ ByteArray.empty)
      (he : errAlert e = some .unexpectedMessage) : RecAlt12 F cfg c r n out0 e false
  /-- EmptyRecordsBound: a 33rd empty application data record in a row, `unexpected_message`. -/
  | emptyBound {x : ByteArray}
      (ho : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (.applicationData, x)) (hx : x.size = 0)
      (hs : c.session.negotiating = false) (hp : c.pending = ByteArray.empty) (hn : n = 32) :
      RecAlt12 F cfg c r n out0 (.Bound .UnexpectedMessage .EmptyRecords) false

/-- What `record` gives on the record `r` from the connection `x0`, the specification's `c`. -/
def RecordOk12 (F : error.Error → Prop) (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk) (c : Conn12) (r : Tls.Spec.Record)
    (x0 : tls12.connection.Connection12 P H K E D)
    (y : core.result.Result Unit error.Error × tls12.connection.Connection12 P H K E D) : Prop :=
  y.2.out.val.length ≤ outCap ∧ WriteRep I y.2 ∧ match y.1 with
  | .Ok _ => ∃ c' data, Receives12 cfg c r c' ∧ Between12 I Abs alpn cfg y.2 c' ∧ Waiting12 y.2 data ∧
      c'.received = c.received ++ data ∧
      (∃ l, c'.sent = c.sent ++ l ∧ Emits P H E D I (outs x0) (outs y.2) l) ∧
      y.2.empty_records.val = emptiesAfter c r x0.empty_records.val
  | .Err e => (∃ a s, errAlert e = some a ∧ Refuses12 cfg c r s a) ∨
      (∃ d code, e = .Peer d ∧ error.AlertDescription.code d = ok code ∧ Ended12 c r code.val) ∨
      ∃ full, RecAlt12 F cfg c r x0.empty_records.val x0.out.val.length e full

/-- The connection past the record's opening, the record's content at `start`. -/
structure Opened12 (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk)
    (x0 x : tls12.connection.Connection12 P H K E D) (c : Conn12) (r : Tls.Spec.Record)
    (t : Tls.Spec.ContentType) (start n : Nat) : Prop where
  next : Between12 I Abs alpn cfg x { c with seq := c.nextSeq }
  frame : x = { x0 with read := x.read, rx := x.rx }
  content : Tls.Spec.Tls12.openRecord12 c.keys r = .ok (t, bs ((x.rx.val.drop start).take n))
  fits : start + n ≤ x.rx.val.length
  size : n ≤ 2 ^ 14
  idle : x.plain_at = x.plain_end
  nonempty : t ≠ .applicationData → n ≠ 0

theorem outs_frame {x0 x : tls12.connection.Connection12 P H K E D}
    (h : x = { x0 with read := x.read, rx := x.rx }) : outs x = outs x0 := by
  rw [h]; rfl

theorem emits_frame {I : provider.RecordKey K} {x0 y : tls12.connection.Connection12 P H K E D}
    (h : outs y = outs x0) : Emits P H E D I (outs x0) (outs y) [] := by
  rw [h]; exact .nil _

theorem rx_size {x : tls12.connection.Connection12 P H K E D} {start n : Nat}
    (h : start + n ≤ x.rx.val.length) : (bs ((x.rx.val.drop start).take n)).size = n := by
  simp; omega

/-! ## Opening -/

/-- `open_spec12c`, with the bound on the content. -/
theorem open12_spec {inst : prf.PrfProvider P H K E D} (hdit : DitHolds)
    (c : tls12.connection.Connection12 P H K E D)
    (keys : Option (RecordAead × ByteArray × ByteArray × Nat))
    (hk : KeysRep inst.providerProviderInst.RecordKeyInst c.read keys)
    (h5 : 5 ≤ c.rx.val.length)
    (hl : (c.rx.val[3]!).val * 256 + (c.rx.val[4]!).val = c.rx.val.length - 5)
    (hmax : c.rx.val.length - 5 ≤ rustLimit c.read.isSome) :
    tls12.connection.Connection12.open inst c ⦃ y =>
      y.2 = { c with read := y.2.read, rx := y.2.rx } ∧ y.2.rx.val.length = c.rx.val.length ∧
      (∃ keys', KeysRep inst.providerProviderInst.RecordKeyInst y.2.read keys') ∧
      match y.1 with
      | .Ok tl => ∃ data, Tls.Spec.Tls12.openRecord12 keys (recordOf c.rx.val) =
            .ok (specCT tl.1, data) ∧
          bs ((y.2.rx.val.drop tl.2.1.val).take tl.2.2.val) = data ∧
          tl.2.1.val + tl.2.2.val ≤ c.rx.val.length ∧ tl.2.2.val ≤ 2 ^ 14 ∧
          KeysRep inst.providerProviderInst.RecordKeyInst y.2.read (nextKeys keys)
      | .Err e => ∃ a, Tls.Spec.Tls12.openRecord12 keys (recordOf c.rx.val) = .error a ∧
          errAlert e = some a ⦄ := by
  have hd : (alloc.vec.Vec.deref c.rx).val = c.rx.val := TlsClient.SessionP.deref_val _
  have hfs : (recordOf c.rx.val).fragment.size = c.rx.val.length - 5 := by simp [recordOf]
  unfold tls12.connection.Connection12.open
  rw [hdit, bind_ok]
  simp only [massert, if_true, bind_ok]
  step with header_read_spec (alloc.vec.Vec.deref c.rx) (by rw [Slice.length, hd]; exact h5) as
    ⟨h, ht, hv, hlen⟩
  rw [hd] at ht hv hlen
  have htv : (recordOf c.rx.val).type = h.content_type.val := by rw [ht]; rfl
  have hlv : (core.convert.num.FromUsizeU16.from h.len).val = c.rx.val.length - 5 := by
    simp only [← hl, ← hlen]; simp
  cases hr : c.read with
  | none =>
    rw [hr] at hk
    cases keys with
    | some _ => exact hk.elim
    | none =>
    have hsmall : (recordOf c.rx.val).fragment.size ≤ 2 ^ 14 := by
      rw [hfs]; simpa [rustLimit, hr] using hmax
    simp only [Tls.Spec.Tls12.openRecord12]
    rw [plain_eq _ hsmall, htv]
    step with RecordP.from_code_spec h.content_type as ⟨o, ho⟩
    rw [← ho]
    cases o with
    | none =>
      simp only [tls12.connection.unexpected_record, bind_ok, WP.spec_ok, Option.map_none]
      exact ⟨trivial, trivial, ⟨none, by rw [hr]; trivial⟩, _, rfl, rfl⟩
    | some t =>
      simp only [lift, bind_ok, WP.spec_ok, Option.map_some]
      refine ⟨trivial, trivial, ⟨none, by rw [hr]; trivial⟩, _, rfl, ?_, ?_, ?_, by rw [hr]; trivial⟩
      · rw [show record.HEADER_LEN.val = 5 by simp [record.HEADER_LEN], hlv,
          List.take_of_length_le (by rw [List.length_drop])]
        rfl
      · rw [show record.HEADER_LEN.val = 5 by simp [record.HEADER_LEN], hlv]; omega
      · rw [hlv]; simpa [rustLimit, hr] using hmax
  | some r =>
    rw [hr] at hk
    cases keys with
    | none => exact hk.elim
    | some kk =>
    obtain ⟨a, key, iv, seq⟩ := kk
    obtain ⟨base, hp⟩ := hk
    simp only [Tls.Spec.Tls12.openRecord12]
    simp only [lift, bind_ok, alloc.vec.Vec.deref_mut]
    have hsv : c.rx.slice.val = c.rx.val := rfl
    step with open_spec12 hp c.rx.slice (by simp only [Slice.length, hsv]; exact h5)
      (by simp only [Slice.length, hsv]; exact hl)
      (by simp only [Slice.length, hsv]; simpa [rustLimit, hr] using hmax) as
      ⟨res, p', s1, seq', hp', hs', q2, q3⟩
    rw [hsv] at q3
    have hlr : s1.val.length = c.rx.val.length := q2
    refine ⟨hlr, ⟨some (a, key, iv, seq'), base, hp'⟩, ?_⟩
    cases hdp : Tls.Spec.Tls12.deprotectRecord12 a key iv seq (recordOf c.rx.val) with
    | error al =>
      rw [hdp] at q3
      cases res with
      | Ok t => exact q3.elim
      | Err e => exact ⟨al, rfl, q3⟩
    | ok tc =>
      obtain ⟨t', data⟩ := tc
      rw [hdp] at q3
      cases res with
      | Err e => exact q3.elim
      | Ok tl =>
        obtain ⟨t1, t2, t3, t4, t5⟩ := q3
        rw [hs' _ rfl] at hp'
        refine ⟨data, by rw [t1], t3, by simp only [Slice.length, hsv] at t5; omega, t4, ?_⟩
        exact ⟨base, hp'⟩

/-! ## Alerts -/

def isConn12 : tls12.handshake.State12 P H K E D → Bool
  | .Connected _ => true
  | _ => false

theorem neg_of_rep {Abs : suite.HashAlg → List Std.U8 → H → Prop} {alpn : Slice (Slice Std.U8)}
    {cfg : Config12 Pk} {o : tls12.handshake.Offer12} {st : tls12.handshake.State12 P H K E D}
    {s : Session12} (h : StateRep12 Abs alpn cfg o st s) : s.negotiating = !isConn12 st := by
  cases st <;> cases s <;> simp only [StateRep12] at h <;> first | exact h.elim | rfl

theorem byte_at (s : Slice Std.U8) (i : Std.Usize) (h : i.val < s.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) s i =
      ok (some s.val[i.val]!) := by
  simp only [core.slice.Slice.get, core.slice.index.Usize.get]
  rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h, getElem!_pos s.val i.val h]

theorem copied_some (a : Std.U8) :
    core.option.OptionShared0T.copied core.marker.CopyU8 (some a) = ok (some a) := rfl

theorem unwrap_u8 (a : Std.U8) :
    core.option.Option.unwrap_or_default core.default.DefaultU8 (some a) = ok a := rfl

theorem alerts_two (x : ByteArray) (h : x.size = 2) :
    Tls.Spec.Tls12.alertsOf (ByteArray.empty ++ x) = ([(x[0]!.toNat, x[1]!.toNat)], ByteArray.empty) := by
  have he : ByteArray.empty ++ x = x := by simp
  rw [he]
  unfold Tls.Spec.Tls12.alertsOf
  rw [h]
  simp only [Nat.reduceDiv, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero,
    Nat.zero_add, Nat.reduceMul, Prod.mk.injEq, true_and]
  apply ByteArray.ext
  simp [ByteArray.extract, ByteArray.copySlice, h]

theorem outcome_one (neg : Bool) (l d : Nat) : Tls.Spec.Tls12.alertOutcome neg [(l, d)] =
    if d = 0 then (if neg then .ended d else .closed) else if l = 1 then .continues else .ended d := by
  simp [Tls.Spec.Tls12.alertOutcome, Tls.Spec.AlertDescription.closeNotify,
    Tls.Spec.AlertDescription.code]
  rfl

theorem alert_record12_spec {inst : prf.PrfProvider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {alpn : Slice (Slice Std.U8)} {cfg : Config12 Pk}
    (x0 x : tls12.connection.Connection12 P H K E D) (c : Conn12) (r : Tls.Spec.Record)
    (start n : Std.Usize)
    (h : Opened12 inst.providerProviderInst.RecordKeyInst Abs alpn cfg x0 x c r .alert start.val n.val) :
    tls12.connection.Connection12.alert_record inst x start n ⦃ y =>
      RecordOk12 F inst.providerProviderInst.RecordKeyInst Abs alpn cfg c r x0 y ⦄ := by
  have hb := h.next
  have hpend : c.pending = bs x.hs.val := hb.pending
  have hsize := rx_size h.fits
  have hn0 : n.val ≠ 0 := h.nonempty (by decide)
  have hout : outs x = outs x0 := outs_frame h.frame
  unfold tls12.connection.Connection12.alert_record
  step with vec_empty x.hs as ⟨b, hbe⟩
  by_cases hbt : b = true
  swap
  · rw [ite_of_neg hbt]
    simp only [tls12.connection.unexpected_record, bind_ok, WP.spec_ok]
    refine ⟨hb.cap, hb.write, Or.inr (Or.inr ⟨_, .interleavedAlert h.content (by rw [hsize]; exact hn0)
      ?_ rfl⟩)⟩
    rw [hpend]
    exact bs_ne_empty (List.length_pos_iff.mpr (fun hn => hbt (hbe.mpr hn)))
  rw [ite_of_pos hbt]
  have hpe : c.pending = ByteArray.empty := by rw [hpend, hbe.mp hbt]; rfl
  by_cases h2 : n = 2#usize
  swap
  · rw [ite_of_pos (by simpa using h2)]
    simp only [error.Error.decode, bind_ok, WP.spec_ok]
    refine ⟨hb.cap, hb.write, Or.inr (Or.inr ⟨_, .alertNotWhole h.content (by rw [hsize]; exact hn0)
      ?_ hpe rfl⟩)⟩
    rw [hsize]
    exact fun hn => h2 (UScalar.val_eq_imp _ _ (by simpa using hn))
  rw [ite_of_neg (by simp [h2])]
  have hn2 : n.val = 2 := by rw [h2]; simp
  have hfits := h.fits
  have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := deref_val _
  rw [byte_at _ _ (by rw [hd]; omega)]
  simp only [bind_ok, copied_some, unwrap_u8]
  step as ⟨i, hi⟩
  rw [byte_at _ _ (by rw [hd]; omega)]
  simp only [bind_ok, copied_some, unwrap_u8]
  rw [hd]
  generalize hlev : x.rx.val[start.val]! = level
  generalize hcd : x.rx.val[i.val]! = i1
  have hsz2 : (bs ((x.rx.val.drop start.val).take n.val)).size = 2 := by rw [hsize, hn2]
  have hx0 : (bs ((x.rx.val.drop start.val).take n.val))[0]!.toNat = level.val := by
    rw [bs_get _ _ (by simp; omega), ← hlev, getElem!_pos _ _ (by simp; omega),
      getElem!_pos _ _ (by omega)]
    simp
  have hx1 : (bs ((x.rx.val.drop start.val).take n.val))[1]!.toNat = i1.val := by
    rw [bs_get _ _ (by simp; omega), ← hcd, getElem!_pos _ _ (by simp; omega),
      getElem!_pos _ _ (by omega)]
    simp [hi]
  have hal := alerts_two _ hsz2
  rw [hx0, hx1] at hal
  have hca : c.alerts = ByteArray.empty := hb.alerts
  have hal2 : Tls.Spec.Tls12.alertsOf (c.alerts ++ bs ((x.rx.val.drop start.val).take n.val)) =
      ([(level.val, i1.val)], ByteArray.empty) := by rw [hca]; exact hal
  have hemp : x.empty_records = x0.empty_records := by rw [h.frame]
  have hea : emptiesAfter c r x0.empty_records.val = x0.empty_records.val := by
    unfold emptiesAfter; rw [h.content]
  step with SessionP.from_code_spec i1 as ⟨d, hd1, hd2, hd3⟩
  simp only [alloc.vec.Vec.clear, bind_ok]
  obtain ⟨st, hph, hrep⟩ := hb.live
  have hneg : ({ c with seq := c.nextSeq } : Conn12).session.negotiating = !isConn12 st :=
    neg_of_rep hrep
  have hneg : c.session.negotiating = !isConn12 st := hneg
  have hw1 : tls12.connection.WARNING.val = 1 := by simp [tls12.connection.WARNING]
  have ne_cn : core.cmp.PartialEq.ne.trait_default
      error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription d .CloseNotify =
      ok (!decide (i1.val = 0)) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, hd2]
  have hoff : ∀ q : tls12.connection.Phase12 P H K E D,
      outs { x with phase := q, rx := alloc.vec.Vec.new Std.U8 } = outs x0 := fun q => hout
  have hoff2 : outs { x with rx := alloc.vec.Vec.new Std.U8, peer_closed := true } = outs x0 :=
    hout
  have hcap := hb.cap
  have hwr := hb.write
  have ended : (i1.val = 0 → c.session.negotiating = true) → (i1.val = 0 ∨ level.val ≠ 1) →
      RecordOk12 F inst.providerProviderInst.RecordKeyInst Abs alpn cfg c r x0
        (.Err (.Peer d), { x with phase := .Failed (.Peer d), rx := alloc.vec.Vec.new Std.U8 }) := by
    intro hz hl
    refine ⟨hcap, hwr, Or.inr (Or.inl ⟨d, i1, rfl, hd1, .alert h.content (by rw [hsize]; exact hn0) ?_⟩)⟩
    rw [hal2, outcome_one]
    by_cases h0 : i1.val = 0
    · rw [if_pos h0, if_pos (hz h0)]
    · rw [if_neg h0, if_neg (by omega)]
  have cont : level.val = 1 → i1.val ≠ 0 → RecordOk12 F inst.providerProviderInst.RecordKeyInst Abs alpn
      cfg c r x0 (.Ok (), { x with phase := x.phase, rx := alloc.vec.Vec.new Std.U8 }) := by
    intro hl hz
    refine ⟨hcap, hwr, _, ByteArray.empty,
      .alert h.content (by rw [hsize]; exact hn0) (by rw [hal2, outcome_one, if_neg hz, if_pos hl]),
      { hb with live := ⟨st, hph, hrep⟩, alerts := ?_ }, Or.inl ⟨rfl, rfl, h.idle⟩,
      by simp, ⟨[], by simp, by rw [hoff]; exact .nil _⟩, ?_⟩
    · show (Tls.Spec.Tls12.alertsOf _).2 = _
      rw [hal2]
    · rw [hea]; exact congrArg UScalar.val hemp
  have closed : i1.val = 0 → c.session.negotiating = false → RecordOk12
      F inst.providerProviderInst.RecordKeyInst Abs alpn cfg c r x0
      (.Ok (), { x with phase := x.phase, rx := alloc.vec.Vec.new Std.U8, peer_closed := true }) := by
    intro hz hn
    refine ⟨hcap, hwr, _, ByteArray.empty,
      .closeNotify h.content (by rw [hsize]; exact hn0) (by rw [hal2, outcome_one, if_pos hz, hn]; rfl),
      { hb with live := ⟨st, hph, hrep⟩, alerts := rfl, closed := rfl }, Or.inl ⟨rfl, rfl, h.idle⟩,
      by simp, ⟨[], by simp, by rw [hoff2]; exact .nil _⟩, ?_⟩
    rw [hea]; exact congrArg UScalar.val hemp
  have tail : ∀ conn : Bool, c.session.negotiating = !conn →
      (do
        let b1 ← error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription.eq d
          error.AlertDescription.CloseNotify
        if b1 = true then
          if conn = true then
            ok (core.result.Result.Ok (),
              { x with phase := x.phase, rx := alloc.vec.Vec.new Std.U8, peer_closed := true })
          else if level = tls12.connection.WARNING then do
            let b2 ← core.cmp.PartialEq.ne.trait_default
              error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription d
              error.AlertDescription.CloseNotify
            if b2 = true then
              ok (core.result.Result.Ok (), { x with phase := x.phase, rx := alloc.vec.Vec.new Std.U8 })
            else
              ok (core.result.Result.Err (error.Error.Peer d),
                { x with phase := .Failed (error.Error.Peer d), rx := alloc.vec.Vec.new Std.U8 })
          else
            ok (core.result.Result.Err (error.Error.Peer d),
              { x with phase := .Failed (error.Error.Peer d), rx := alloc.vec.Vec.new Std.U8 })
        else if level = tls12.connection.WARNING then do
          let b2 ← core.cmp.PartialEq.ne.trait_default
            error.AlertDescription.Insts.CoreCmpPartialEqAlertDescription d
            error.AlertDescription.CloseNotify
          if b2 = true then
            ok (core.result.Result.Ok (), { x with phase := x.phase, rx := alloc.vec.Vec.new Std.U8 })
          else
            ok (core.result.Result.Err (error.Error.Peer d),
              { x with phase := .Failed (error.Error.Peer d), rx := alloc.vec.Vec.new Std.U8 })
        else
          ok (core.result.Result.Err (error.Error.Peer d),
            { x with phase := .Failed (error.Error.Peer d), rx := alloc.vec.Vec.new Std.U8 }))
        ⦃ y => RecordOk12 F inst.providerProviderInst.RecordKeyInst Abs alpn cfg c r x0 y ⦄ := by
    intro conn hconn
    have hlw : ∀ q : Bool, (level = tls12.connection.WARNING) = (level.val = 1) := fun _ => by
      rw [← hw1]; exact propext ⟨fun h => by rw [h], fun h => UScalar.val_eq_imp _ _ h⟩
    rw [hd2, bind_ok]
    by_cases hz : i1.val = 0
    · simp only [hz, decide_true, ite_true]
      cases conn with
      | true => rw [if_pos rfl, WP.spec_ok]; exact closed hz (by rw [hconn]; rfl)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        split
        · rw [ne_cn, bind_ok]
          simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, WP.spec_ok]
          exact ended (fun _ => by rw [hconn]; rfl) (Or.inl hz)
        · rw [WP.spec_ok]; exact ended (fun _ => by rw [hconn]; rfl) (Or.inl hz)
    · simp only [hz, decide_false, Bool.false_eq_true, ite_false]
      split
      · rename_i hl
        have hl : level.val = 1 := by rw [← hw1, hl]
        rw [ne_cn, bind_ok]
        simp only [hz, decide_false, Bool.not_false, ite_true, WP.spec_ok]
        exact cont hl hz
      · rename_i hl
        have hl : level.val ≠ 1 := fun h' => hl (UScalar.val_eq_imp _ _ (by rw [h', hw1]))
        rw [WP.spec_ok]; exact ended (fun h0 => absurd h0 hz) (Or.inr hl)
  rw [hph] at tail
  rw [hph]
  cases st <;> (simp only [bind_ok]; exact tail _ (by rw [hneg]; try rfl))

/-! ## Application data -/

theorem application_record12_spec {inst : prf.PrfProvider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {alpn : Slice (Slice Std.U8)} {cfg : Config12 Pk}
    (x0 x : tls12.connection.Connection12 P H K E D) (c : Conn12) (r : Tls.Spec.Record)
    (start n : Std.Usize)
    (h : Opened12 inst.providerProviderInst.RecordKeyInst Abs alpn cfg x0 x c r .applicationData
      start.val n.val) :
    tls12.connection.Connection12.application_record inst x start n ⦃ y =>
      RecordOk12 F inst.providerProviderInst.RecordKeyInst Abs alpn cfg c r x0 y ⦄ := by
  have hb := h.next
  have hpend : c.pending = bs x.hs.val := hb.pending
  have hsize := rx_size h.fits
  have hout : outs x = outs x0 := outs_frame h.frame
  have hemp : x.empty_records = x0.empty_records := by rw [h.frame]
  have hfits := h.fits
  have hcap := hb.cap
  have hwr := hb.write
  obtain ⟨st, hph, hrep⟩ := hb.live
  have hneg : c.session.negotiating = !isConn12 st := neg_of_rep hrep
  have hm : connection.MAX_EMPTY_RECORDS.val = 32 := by simp [connection.MAX_EMPTY_RECORDS]
  have refuse : ∀ (q : tls12.connection.Phase12 P H K E D), c.session.negotiating = true →
      RecordOk12 F inst.providerProviderInst.RecordKeyInst Abs alpn cfg c r x0
        (.Err (.Local .UnexpectedMessage .UnexpectedRecord), { x with phase := q }) := fun q hn =>
    ⟨hcap, hwr, Or.inl ⟨_, _, rfl, .applicationData h.content hn⟩⟩
  have tail : ∀ conn : Bool, c.session.negotiating = !conn →
      (if conn = true then do
        let b ← alloc.vec.Vec.is_empty x.hs
        if b = true then
          if n = 0#usize then do
            let v ← alloc.vec.Vec.clear alloc.alloc.Global x.rx
            let i ← x.empty_records + 1#usize
            if i > connection.MAX_EMPTY_RECORDS then
              ok (core.result.Result.Err (error.Error.Bound error.AlertDescription.UnexpectedMessage
                error.Bound.EmptyRecords), { x with phase := x.phase, rx := v, empty_records := i })
            else ok (core.result.Result.Ok (), { x with phase := x.phase, rx := v, empty_records := i })
          else do
            let i ← start + n
            ok (core.result.Result.Ok (),
              { x with phase := x.phase, plain_at := start, plain_end := i, empty_records := 0#usize })
        else do
          let e ← tls12.connection.unexpected_record
          ok (core.result.Result.Err e, { x with phase := x.phase })
      else do
        let e ← tls12.connection.unexpected_record
        ok (core.result.Result.Err e, { x with phase := x.phase }))
        ⦃ y => RecordOk12 F inst.providerProviderInst.RecordKeyInst Abs alpn cfg c r x0 y ⦄ := by
    intro conn hconn
    cases conn with
    | false =>
      simp only [Bool.false_eq_true, ite_false, tls12.connection.unexpected_record, bind_ok,
        WP.spec_ok]
      exact refuse _ (by rw [hconn]; rfl)
    | true =>
    have hn : c.session.negotiating = false := by rw [hconn]; rfl
    rw [if_pos rfl]
    step with vec_empty x.hs as ⟨b, hbe⟩
    by_cases hbt : b = true
    swap
    · rw [if_neg hbt]
      simp only [tls12.connection.unexpected_record, bind_ok, WP.spec_ok]
      refine ⟨hcap, hwr, Or.inr (Or.inr ⟨_, .interleavedData h.content hn ?_ rfl⟩)⟩
      rw [hpend]
      exact bs_ne_empty (List.length_pos_iff.mpr (fun hn => hbt (hbe.mpr hn)))
    rw [if_pos hbt]
    have hpe : c.pending = ByteArray.empty := by rw [hpend, hbe.mp hbt]; rfl
    have hrec := Receives12.applicationData (cfg := cfg) h.content hn
    by_cases hz : n = 0#usize
    · rw [if_pos hz]
      have hz' : n.val = 0 := by rw [hz]; simp
      have hx0 : bs ((x.rx.val.drop start.val).take n.val) = ByteArray.empty := by
        rw [hz', List.take_zero]; rfl
      have hea : emptiesAfter c r x0.empty_records.val = x0.empty_records.val + 1 := by
        unfold emptiesAfter; rw [h.content, hx0]; rfl
      simp only [alloc.vec.Vec.clear, bind_ok]
      have he := hb.empties
      step as ⟨i, hi⟩
      by_cases hbig : i > connection.MAX_EMPTY_RECORDS
      · rw [if_pos hbig, WP.spec_ok]
        have hbig : connection.MAX_EMPTY_RECORDS.val < i.val := hbig
        refine ⟨hcap, hwr, Or.inr (Or.inr ⟨_, .emptyBound h.content (by rw [hx0]; rfl) hn hpe ?_⟩)⟩
        rw [← hemp]; omega
      · rw [if_neg hbig, WP.spec_ok]
        have hbig : ¬ connection.MAX_EMPTY_RECORDS.val < i.val := hbig
        rw [hx0] at hrec
        refine ⟨hcap, hwr, _, ByteArray.empty, hrec,
          { hb with live := ⟨st, hph, hrep⟩, empties := by dsimp only; omega },
          Or.inl ⟨rfl, rfl, h.idle⟩, by simp, ⟨[], by simp, emits_frame hout⟩, ?_⟩
        rw [hea]; dsimp only; rw [hi, hemp]
    · rw [if_neg hz]
      have hz' : n.val ≠ 0 := fun h0 => hz (UScalar.val_eq_imp _ _ (by simpa using h0))
      have hea : emptiesAfter c r x0.empty_records.val = 0 := by
        unfold emptiesAfter; rw [h.content]; dsimp only; rw [if_neg (by rw [hsize]; exact hz')]
      have hum : (2 : Nat) ^ 14 + 2 ^ 15 ≤ Usize.max := by scalar_tac
      have := h.size
      step as ⟨i, hi⟩
      refine ⟨hcap, hwr, _, _, hrec, { hb with live := ⟨st, hph, hrep⟩, empties := by simp },
        Or.inr ⟨?_, ?_, ?_⟩, rfl, ⟨[], by simp, emits_frame hout⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; rw [hi, List.drop_take]; simp
      · rw [hea]; rfl
  unfold tls12.connection.Connection12.application_record
  rcases x with ⟨phase, offer, out, read, write, pending_read, rx, plain_at, plain_end, hs, empty_records,
    peer_closed⟩
  dsimp only at hph
  subst hph
  cases st <;> (simp only [bind_ok]; exact tail _ (by rw [hneg]; try rfl))

/-! ## Handshake records -/

theorem range_get (s : Slice Std.U8) (a b : Std.Usize) (h : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    ∃ t, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := a, «end» := b } = ok (some t) ∧ t.val = (s.val.drop a.val).take (b.val - a.val) := by
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [if_pos ⟨by scalar_tac, by scalar_tac⟩]
  refine ⟨_, rfl, ?_⟩
  simp [Slice.from_val, List.slice]

/-- The client fed the octets `x` of a handshake record. -/
def fed (c : Conn12) (x : ByteArray) : Conn12 := { c with seq := c.nextSeq, pending := c.pending ++ x }

theorem waiting_of_rep {Abs : suite.HashAlg → List Std.U8 → H → Prop} {alpn : Slice (Slice Std.U8)}
    {cfg : Config12 Pk} {o : tls12.handshake.Offer12} {st : tls12.handshake.State12 P H K E D}
    {s : Session12} (h : StateRep12 Abs alpn cfg o st s) :
    s.waitingCcs = match st with | .WaitChangeCipherSpec _ => true | _ => false := by
  cases st <;> cases s <;> simp only [StateRep12] at h <;> first | exact h.elim | rfl

theorem handshake_record12_spec {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} (law : Laws12 inst vinst env Abs cfg rel)
    (x0 x : tls12.connection.Connection12 P H K E D) (c : Conn12) (r : Tls.Spec.Record)
    (start n : Std.Usize)
    (h : Opened12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg x0 x c r .handshake
      start.val n.val) :
    tls12.connection.Connection12.handshake_record inst vinst x env start n ⦃ y =>
      RecordOk12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg c r x0 y ⦄ := by
  have hb := h.next
  have hsize := rx_size h.fits
  have hn0 : n.val ≠ 0 := h.nonempty (by decide)
  have hx0 : (bs ((x.rx.val.drop start.val).take n.val)).size ≠ 0 := by rw [hsize]; exact hn0
  have hout : outs x = outs x0 := outs_frame h.frame
  have hemp : x.empty_records = x0.empty_records := by rw [h.frame]
  have hfits := h.fits
  have hsz := h.size
  have hshort := hb.short
  have hcap := hb.cap
  have hwr := hb.write
  obtain ⟨st, hph, hrep⟩ := hb.live
  have hw := waiting_of_rep hrep
  have hea : emptiesAfter c r x0.empty_records.val = x0.empty_records.val := by
    unfold emptiesAfter; rw [h.content]
  set c0 : Conn12 := fed c (bs ((x.rx.val.drop start.val).take n.val)) with hc0
  have body : (st matches .WaitChangeCipherSpec _) = false → (do
      let i1 ← alloc.vec.Vec.len x.hs + n
      let i2 ← messages.MAX_HANDSHAKE_MESSAGE + tls12.messages.HANDSHAKE_HEADER_LEN
      let i3 ← record.MAX_PLAINTEXT
      let i4 ← i2 + i3
      if i1 > i4 then
        ok (core.result.Result.Err (error.Error.Bound error.AlertDescription.UnexpectedMessage
          error.Bound.HandshakeMessage), x)
      else do
        let i5 ← start + n
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          (alloc.vec.Vec.deref x.rx) { start, «end» := i5 }
        let fragment ← core.option.Option.unwrap_or_default
          (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o
        let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 x.hs fragment
        let v1 ← alloc.vec.Vec.clear alloc.alloc.Global x.rx
        let (hs, v2) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v
        let (result, self1) ← tls12.connection.Connection12.messages inst
          (handshake.Env.Insts.Tls_clientTls12ConnectionOnMessage12Connection12 inst vinst)
          { x with rx := v1, hs := v2 } env (alloc.vec.Vec.deref hs)
        match result with
        | core.result.Result.Ok done1 => do
          let hs1 ← connection.drop_front hs done1
          ok (core.result.Result.Ok (), { self1 with hs := hs1 })
        | core.result.Result.Err e => ok (core.result.Result.Err e, { self1 with hs := hs }))
      ⦃ y => RecordOk12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg c r x0 y ⦄ := by
    intro hnw
    have hlv : (alloc.vec.Vec.len x.hs).val = x.hs.val.length := by simp
    have hmm := max_message
    have hhl : tls12.messages.HANDSHAKE_HEADER_LEN.val = 4 := by
      simp [tls12.messages.HANDSHAKE_HEADER_LEN]
    have hum : 2 ^ 17 ≤ Usize.max := by scalar_tac
    have hrxm : x.rx.val.length ≤ Usize.max := x.rx.property
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with max_plaintext_spec as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    rw [if_neg (show ¬ i1 > i4 from by
      show ¬ i4.val < i1.val
      rw [hi1, hlv, hi4, hi2, hi3, hmm, hhl]; omega)]
    step as ⟨i5, hi5⟩
    have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := deref_val _
    obtain ⟨fr, hget, hfr⟩ := range_get (alloc.vec.Vec.deref x.rx) start i5 (by omega)
      (by rw [hd]; omega)
    rw [hget, bind_ok, unwrap_some, bind_ok]
    rw [hd, hi5, Nat.add_sub_cancel_left] at hfr
    step with extend_max x.hs fr (by rw [hfr]; simp; omega) as ⟨v, hv⟩
    simp only [alloc.vec.Vec.clear, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok]
    have hvd : (alloc.vec.Vec.deref v).val = v.val := deref_val v
    have hpr : PendingRep inst.providerProviderInst.RecordKeyInst c0.session x.pending_read := hb.pend
    have hwk : WriteKeys12 inst.providerProviderInst.RecordKeyInst c0.session x.write := hb.wkeys
    step with messages12_spec law { x with rx := alloc.vec.Vec.new Std.U8, hs := alloc.vec.Vec.new Std.U8 }
      hph c0 hrep hcap hwr hb.config hpr hwk (alloc.vec.Vec.deref v)
      (by rw [hvd, hv, hfr, bs_append, ← hb.pending]; rfl) as ⟨res, x1, hx1⟩
    cases res with
    | Err e =>
      simp only [MsgsOk12] at hx1
      obtain ⟨p1, p2, p3, p4⟩ := hx1
      dsimp only
      rw [WP.spec_ok]
      refine ⟨p2, p3, ?_⟩
      rcases p4 with ⟨c1, msg, rest, g1, g2, g3, ⟨fresh, a, g4, g5⟩ | g4⟩ |
          ⟨c1, msg, rest, g1, g2, g3, g4, rfl⟩ | ⟨c1, g1, g2, rfl⟩
      · exact Or.inl ⟨a, c1.session, g5, .message h.content hx0 g1 g2 g3 fresh g4⟩
      · obtain ⟨used, full, g5, g6⟩ := g4
        exact Or.inr (Or.inr ⟨full, .message h.content hx0 g1 g2 g3 g5 (fun hs => by
          rw [g6 hs]; exact congrArg (fun o => o.1.val.length) hout)⟩)
      · exact Or.inr (Or.inr ⟨_, .postHandshake h.content hx0 g1 g2 g3 g4⟩)
      · exact Or.inr (Or.inr ⟨_, .messageBound h.content hx0 g1 g2⟩)
    | Ok done =>
      simp only [MsgsOk12] at hx1
      obtain ⟨g1, g2, c1, g3, g4, g5, g6, g7, g8, g9, g10, ⟨l, hl, hem⟩, st1, hph1, hrep1⟩ := hx1
      rw [hvd] at g1 g2 g3
      dsimp only
      unfold connection.drop_front
      rw [if_pos g1]
      simp only [bind_ok, WP.spec_ok]
      obtain ⟨k1, k2, k3, k4, k5⟩ := reads_keeps g5
      have f1 : x1.read = x.read := by rw [g6]
      have f2 : x1.offer = x.offer := by rw [g6]
      have f3 : x1.peer_closed = x.peer_closed := by rw [g6]
      have f4 : x1.empty_records = x.empty_records := by rw [g6]
      have f5 : x1.rx = alloc.vec.Vec.new Std.U8 := by rw [g6]
      have f6 : x1.plain_at = x1.plain_end := by rw [g6]; exact h.idle
      have f7 : outs x1 = outs x1 := rfl
      have hkeys : c1.keys = c0.keys := by
        unfold Conn12.keys; rw [k5, k1]
      refine ⟨g7, g8, c1, ByteArray.empty, .handshake h.content hx0 g5 g4,
        ⟨⟨st1, hph1, by rw [f2]; exact hrep1⟩, by rw [f2]; exact hb.config, g7, g8,
          by rw [hkeys, f1]; exact hb.keys, g9, g10, ?_, g4, ?_, by rw [k2]; exact hb.alerts,
          by rw [k4, f3]; exact hb.closed, by rw [f4]; exact hb.empties⟩,
        Or.inl ⟨rfl, by show x1.rx.val = []; rw [f5]; rfl, f6⟩, by rw [k3]; simp [fed],
        ⟨l, by rw [hl]; rfl, ?_⟩, ?_⟩
      · rw [g3]; simp
      · simpa using g2
      · have : outs { x with rx := alloc.vec.Vec.new Std.U8, hs := alloc.vec.Vec.new Std.U8 } = outs x0 :=
          hout
        rw [this] at hem
        exact hem
      · rw [hea]; dsimp only; rw [f4, hemp]
  unfold tls12.connection.Connection12.handshake_record
  rcases x with ⟨phase, offer, out, read, write, pending_read, rx, plain_at, plain_end, hs, empty_records,
    peer_closed⟩
  dsimp only at hph
  subst hph
  cases st
  case WaitChangeCipherSpec w =>
    simp only [tls12.connection.unexpected_record, bind_ok, WP.spec_ok]
    exact ⟨hcap, hwr, Or.inr (Or.inr ⟨_, .atCcs h.content hx0 hw rfl⟩)⟩
  all_goals exact body rfl

/-! ## A record -/

theorem ct_ne (t : record.ContentType) :
    core.cmp.PartialEq.ne.trait_default record.ContentType.Insts.CoreCmpPartialEqContentType t
      .ApplicationData = ok (match t with | .ApplicationData => false | _ => true) := by
  cases t <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    record.ContentType.Insts.CoreCmpPartialEqContentType.eq, record.ContentType.read_discriminant]

theorem bs_isEmpty (l : List Std.U8) : (bs l).isEmpty = l.isEmpty := by
  unfold ByteArray.isEmpty; rw [bs_size]; cases l <;> rfl

/-- `Connection12::record`: the record in `rx` is the next one of the specification's client `c`. -/
theorem record12_spec {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} (law : Laws12 inst vinst env Abs cfg rel)
    (x : tls12.connection.Connection12 P H K E D) (c : Conn12)
    (hb : Between12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg x c)
    (h5 : 5 ≤ x.rx.val.length)
    (hl : (x.rx.val[3]!).val * 256 + (x.rx.val[4]!).val = x.rx.val.length - 5)
    (hmax : x.rx.val.length - 5 ≤ rustLimit x.read.isSome) (hpl : x.plain_at = x.plain_end) :
    tls12.connection.Connection12.record inst vinst x env ⦃ y =>
      RecordOk12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg c (recordOf x.rx.val)
        x y ⦄ := by
  unfold tls12.connection.Connection12.record
  step with open12_spec law.dit x c.keys hb.keys h5 hl hmax as ⟨res, y, o1, o2, k', o3, o4⟩
  have o1 : y = { x with read := y.read, rx := y.rx } := o1
  have hcap : y.out.val.length ≤ outCap := by rw [o1]; exact hb.cap
  have hwr : WriteRep inst.providerProviderInst.RecordKeyInst y := by
    rw [o1]; exact hb.write
  cases res with
  | Err e =>
    obtain ⟨a, ho, ha⟩ := o4
    question
    exact ⟨hcap, hwr, Or.inl ⟨a, c.session, ha, .record ho⟩⟩
  | Ok tl =>
  obtain ⟨t, start, len⟩ := tl
  obtain ⟨data, ho, hdata, hfit0, hsz, hk⟩ := o4
  have hfit : start.val + len.val ≤ y.rx.val.length := by rw [o2]; exact hfit0
  question
  obtain ⟨st, hph, hrep⟩ := hb.live
  have e1 : y.phase = x.phase := by rw [o1]
  have e2 : y.offer = x.offer := by rw [o1]
  have e3 : y.pending_read = x.pending_read := by rw [o1]
  have e4 : y.hs = x.hs := by rw [o1]
  have e5 : y.peer_closed = x.peer_closed := by rw [o1]
  have e6 : y.empty_records = x.empty_records := by rw [o1]
  have e7 : y.plain_at = y.plain_end := by rw [o1]; exact hpl
  have e8 : y.write = x.write := by rw [o1]
  have hnext : Between12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg y
      { c with seq := c.nextSeq } :=
    { live := ⟨st, by rw [e1]; exact hph, by rw [e2]; exact hrep⟩
      config := by rw [e2]; exact hb.config
      cap := hcap
      write := hwr
      keys := by rw [keys_next]; exact hk
      pend := by rw [e3]; exact hb.pend
      wkeys := by rw [e8]; exact hb.wkeys
      pending := by rw [e4]; exact hb.pending
      part := hb.part
      short := by rw [e4]; exact hb.short
      alerts := hb.alerts
      closed := by rw [e5]; exact hb.closed
      empties := by rw [e6]; exact hb.empties }
  have hop : ∀ tt, specCT t = tt → (tt ≠ .applicationData → len.val ≠ 0) →
      Opened12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg x y c
        (recordOf x.rx.val) tt start.val len.val := fun tt htt hne =>
    { next := hnext, frame := o1, content := by rw [ho, ← hdata, htt], fits := hfit, size := hsz,
      idle := e7, nonempty := hne }
  have hfs : (bs ((y.rx.val.drop start.val).take len.val)).size = len.val := rx_size hfit
  have hwait : waitingCcs y = c.session.waitingCcs := by
    rw [waiting_of_rep hrep]; unfold waitingCcs; rw [e1, hph]; cases st <;> rfl
  have hpe : (!y.hs.val.isEmpty) = (!c.pending.isEmpty) := by
    rw [e4, hb.pending, bs_isEmpty]
  have dispatch : (specCT t ≠ .applicationData → len.val ≠ 0) →
      (match t with
        | record.ContentType.ChangeCipherSpec =>
          tls12.connection.Connection12.change_cipher_spec inst y start len
        | record.ContentType.Alert => tls12.connection.Connection12.alert_record inst y start len
        | record.ContentType.Handshake =>
          tls12.connection.Connection12.handshake_record inst vinst y env start len
        | record.ContentType.ApplicationData =>
          tls12.connection.Connection12.application_record inst y start len) ⦃ z =>
        RecordOk12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg c
          (recordOf x.rx.val) x z ⦄ := by
    intro hne
    cases t with
    | Alert => exact alert_record12_spec x y c _ start len (hop _ rfl hne)
    | Handshake => exact handshake_record12_spec law x y c _ start len (hop _ rfl hne)
    | ApplicationData => exact application_record12_spec x y c _ start len (hop _ rfl hne)
    | ChangeCipherSpec =>
      have hn0 : len.val ≠ 0 := hne (by decide)
      apply WP.spec_mono (change_cipher_spec_spec12 y start len hfit (by
        intro hw
        rw [hwait] at hw
        obtain ⟨acc, f, tt, hs⟩ : ∃ acc f tt, c.session = .waitChangeCipherSpec acc f tt := by
          cases hs : c.session <;> rw [hs] at hw <;> first | exact ⟨_, _, _, rfl⟩ | cases hw
        obtain ⟨p, hp, -⟩ := hb.pend acc f tt hs
        rw [e3, hp]; rfl))
      rintro ⟨r1, z⟩ hz
      cases r1 with
      | Err e =>
        obtain ⟨hzy, ha, hon⟩ := hz
        subst hzy
        refine ⟨hcap, hwr, Or.inl ⟨_, c.session, ha, .changeCipherSpec (by rw [ho]; rfl)
          (by rw [← hdata, hfs]; exact hn0) ?_⟩⟩
        rw [← hwait, ← hpe, ← hdata]; exact hon
      | Ok u =>
        obtain ⟨w, hw, hz2, hrx, hon⟩ := hz
        generalize z.rx = rx at hz2 hrx
        subst hz2
        rw [e1, hph] at hw
        cases hw
        obtain ⟨acc, f, tt, hs⟩ : ∃ acc f tt, c.session = .waitChangeCipherSpec acc f tt := by
          have : c.session.waitingCcs = true := waiting_of_rep hrep
          cases hs : c.session <;> rw [hs] at this <;> first | exact ⟨_, _, _, rfl⟩ | cases this
        rw [hs] at hrep
        obtain ⟨p, hp, hpr⟩ := hb.pend acc f tt hs
        have hon' : Tls.Spec.Tls12.onChangeCipherSpec c.session.waitingCcs (!c.pending.isEmpty)
            data = .ok () := by
          rw [← hwait, ← hpe, ← hdata]; rw [hwait, hs]; exact hon
        have hout : outs (afterCcs y w rx) = ((outs x).1, (outs x).2.1, none) := by
          simp only [outs, afterCcs]; rw [o1]
        refine ⟨hcap, hwr, { c with session := .waitFinished acc f tt, seq := 0 }, ByteArray.empty,
          .changeCipherSpec (by rw [ho]; rfl) hon' hs,
          { live := ⟨.WaitFinished w, rfl, by show StateRep12 _ _ _ y.offer _ _; rw [e2]; exact hrep⟩
            config := by show CfgRep12 _ _ y.offer; rw [e2]; exact hb.config
            cap := hcap
            write := hwr
            keys := by show KeysRep _ y.pending_read _; rw [e3, hp]; exact ⟨_, hpr⟩
            pend := fun _ _ _ h' => by cases h'
            wkeys := by
              have hk := hb.wkeys
              rw [hs] at hk
              have e9 : (afterCcs y w rx).write = x.write := by simp only [afterCcs]; rw [e8]
              simp only [WriteKeys12, keySel] at hk ⊢
              rw [e9]; exact hk
            pending := by show c.pending = bs y.hs.val; rw [e4]; exact hb.pending
            part := hb.part
            short := by show y.hs.val.length < _; rw [e4]; exact hb.short
            alerts := hb.alerts
            closed := by show y.peer_closed = c.closed; rw [e5]; exact hb.closed
            empties := by show y.empty_records.val ≤ 32; rw [e6]; exact hb.empties },
          Or.inl ⟨rfl, hrx, e7⟩, by simp, ⟨[], by simp, by rw [hout]; exact .ccs (.nil _)⟩, ?_⟩
        show y.empty_records.val = _
        unfold emptiesAfter; rw [ho, e6]; rfl
  by_cases hz : len = 0#usize
  · rw [if_pos hz, ct_ne, bind_ok]
    have hz' : len.val = 0 := by rw [hz]; rfl
    have hx : data.size = 0 := by rw [← hdata, hfs, hz']
    cases t
    case ApplicationData =>
      rw [if_neg (by decide)]
      exact dispatch (fun h => (h rfl).elim)
    all_goals
      rw [if_pos rfl, WP.spec_ok]
      exact ⟨hcap, hwr, Or.inl ⟨_, c.session, rfl, .empty ho hx rfl⟩⟩
  · rw [if_neg hz]
    have hz' : len.val ≠ 0 := fun h => hz (by
      apply UScalar.eq_of_val_eq; rw [h]; rfl)
    exact dispatch (fun _ => hz')

end TlsClient.Rec12P
