import TlsClient.Proofs.Rec12
import Tls.Spec.Stream12

/-!
# The TLS 1.2 client's input (RFC 5246 section 6.2)

`Connection12::input` takes the server's octets in pieces of any length. The connection after them
is the one that `Tls.Spec.Tls12.Run12` gives, and a refusal carries the alert that `Rejects12`
gives, or is one of the cases `Alt12` names.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.Drv12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P TlsClient.SessionP
  TlsClient.Ccs12P TlsClient.MessageP TlsClient.Send12P TlsClient.Step12P TlsClient.Msgs12P
  TlsClient.Rec12P
open Tls.Spec.Tls12 (RecordAead Session12 Sent12 Config12 Conn12 Receives12 Refuses12 Ended12
  Run12 Rejects12 Ends12 Reads12)

variable {P V H K E D H' K' E' D' Pk : Type} {F : error.Error → Prop}

/-! ## Headers -/

theorem from_code12 (c : Std.U8) : ∃ o, record.ContentType.from_code c = ok o ∧
    o.isSome = (Tls.Spec.Tls12.contentType? c.val).isSome := by
  unfold record.ContentType.from_code
  split
  all_goals first
    | exact ⟨_, rfl, rfl⟩
    | skip
  rename_i h20 h21 h22 h23
  refine ⟨_, rfl, ?_⟩
  have a20 : c.val ≠ 20 := fun h => h20 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  have a21 : c.val ≠ 21 := fun h => h21 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  have a22 : c.val ≠ 22 := fun h => h22 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  have a23 : c.val ≠ 23 := fun h => h23 (UScalar.eq_of_val_eq (by rw [h]; rfl))
  simp [Tls.Spec.Tls12.contentType?, List.find?, Tls.Spec.ContentType.code, a20, a21, a22, a23]

theorem type_refused (keys : Option (RecordAead × ByteArray × ByteArray × Nat)) (r : Tls.Spec.Record)
    (h : Tls.Spec.Tls12.contentType? r.type = none) :
    Tls.Spec.Tls12.openRecord12 keys r = .error .unexpectedMessage := by
  rcases keys with _ | ⟨a, key, iv, seq⟩
  · simp only [Tls.Spec.Tls12.openRecord12, Tls.Spec.Tls12.plainRecord12, h]; rfl
  · simp only [Tls.Spec.Tls12.openRecord12, Tls.Spec.Tls12.deprotectRecord12, h]; rfl

theorem length_refused {I : provider.RecordKey K} {read : Option (tls12.record.Protection12 K)}
    {keys : Option (RecordAead × ByteArray × ByteArray × Nat)} (hk : KeysRep I read keys)
    (r : Tls.Spec.Record) (ht : (Tls.Spec.Tls12.contentType? r.type).isSome)
    (hl : rustLimit read.isSome < r.fragment.size) :
    Tls.Spec.Tls12.openRecord12 keys r = .error .recordOverflow := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ht
  rcases read with _ | p <;> rcases keys with _ | ⟨a, key, iv, seq⟩ <;>
    simp only [KeysRep] at hk
  · simp only [rustLimit, Option.isSome_none, Bool.false_eq_true, ite_false] at hl
    simp only [Tls.Spec.Tls12.openRecord12, Tls.Spec.Tls12.plainRecord12, ht]
    rw [if_pos (by simp only [Tls.Spec.maxPlaintextLength]; omega)]; rfl
  · simp only [rustLimit, Option.isSome_some, ite_true] at hl
    have h1 := tag_len a
    have h2 := record_iv a
    simp only [Tls.Spec.Tls12.openRecord12, Tls.Spec.Tls12.deprotectRecord12, ht]
    rw [if_neg (by omega)]
    rw [if_pos (by simp only [Tls.Spec.maxPlaintextLength]; omega)]; rfl

/-! ## The octets so far -/

/-- The octets `b` lead to the specification's client `c`, after which the Rust counts `n` empty
application data records in a row. -/
inductive Counted12 (cfg : Config12 Pk) : ByteArray → Conn12 → Nat → Prop where
  | start : Counted12 cfg ByteArray.empty Conn12.start 0
  | record {b : ByteArray} {c c' : Conn12} {r : Tls.Spec.Record} {n : Nat}
      (hc : Counted12 cfg b c n) (ho : c.closed = false) (hr : Receives12 cfg c r c') :
      Counted12 cfg (b ++ Tls.Spec.encodeRecord r.type r.version r.fragment) c' (emptiesAfter c r n)
  | ignored {b : ByteArray} {c : Conn12} {n : Nat} (hc : Counted12 cfg b c n)
      (ho : c.closed = true) (x : ByteArray) : Counted12 cfg (b ++ x) c n

theorem Counted12.run {cfg : Config12 Pk} {b : ByteArray} {c : Conn12} {n : Nat}
    (h : Counted12 cfg b c n) : Run12 cfg b c := by
  induction h with
  | start => exact .start
  | record _ ho hr ih => exact .record ih ho hr
  | ignored _ ho x ih => exact .ignored ih ho x

/-- The records the specification takes and the Rust refuses, each with its condition and alert:
`RecAlt12` at the end of the octets. `l0` is what the specification had sent and `w0` the octets
in the output when the input started; `out0` those in the output when the record came. -/
inductive Alt12 (F : error.Error → Prop) (cfg : Config12 Pk) (l0 : List Sent12) (w0 : Nat) :
    ByteArray → error.Error → Bool → Prop where
  | record {b : ByteArray} {c : Conn12} {r : Tls.Spec.Record} {n out0 : Nat} {e : error.Error}
      {full : Bool} (hc : Counted12 cfg b c n) (ho : c.closed = false)
      (hl0 : ∃ l, c.sent = l0 ++ l) (h0 : QuietAfter l0 c.sent → out0 = w0)
      (ha : RecAlt12 F cfg c r n out0 e full) :
      Alt12 F cfg l0 w0 (b ++ Tls.Spec.encodeRecord r.type r.version r.fragment) e full

/-- `rx` starts a record that isn't all there, with a header that `take` has let through. -/
def Started12 (keyed : Bool) (rx : List Std.U8) : Prop :=
  rx.length < 5 ∨ rx.length < recordLen rx ∧ (Tls.Spec.Tls12.contentType? rx[0]!.val).isSome ∧
    recordLen rx ≤ 5 + rustLimit keyed

theorem started_of {k : Bool} {rx : List Std.U8} (h : Started12 k rx) : Started rx := by
  rcases h with h | ⟨h1, -, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, ?_⟩
    unfold rustLimit at h3; split at h3 <;> omega

theorem emits_trans {I : provider.RecordKey K} {o0 o1 o2 : Outs K} {l1 l2 : List Sent12}
    (h1 : Emits P H E D I o0 o1 l1) (h2 : Emits P H E D I o1 o2 l2) :
    Emits P H E D I o0 o2 (l1 ++ l2) := by
  induction h2 with
  | nil => simpa using h1
  | snoc _ hs ih => rw [← List.append_assoc]; exact .snoc ih hs
  | ccs _ ih => exact .ccs ih

/-- `x` is the specification's client `c` after the server's octets `rcv`, of which the caller has
read the application data `dlv`; from the output `o0` it has sent what `c.sent` says after `l0`. -/
structure Driven12 (I : provider.RecordKey K) (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (alpn : Slice (Slice Std.U8)) (cfg : Config12 Pk) (o0 : Outs K) (l0 : List Sent12)
    (x : tls12.connection.Connection12 P H K E D) (c : Conn12) (rcv dlv : ByteArray) : Prop where
  between : Between12 I Abs alpn cfg x c
  sent : ∃ l, c.sent = l0 ++ l ∧ Emits P H E D I o0 (outs x) l
  run : (x.plain_at = x.plain_end ∧ Started12 x.read.isSome x.rx.val ∧
      (c.closed = true → x.rx.val = []) ∧ c.received = dlv ∧
      ∃ b, Counted12 cfg b c x.empty_records.val ∧ rcv = b ++ bs x.rx.val) ∨
    (Counted12 cfg rcv c x.empty_records.val ∧ ∃ data, c.received = dlv ++ data ∧
      x.plain_at.val < x.plain_end.val ∧ x.plain_end.val ≤ x.rx.val.length ∧
      data = bs ((x.rx.val.take x.plain_end.val).drop x.plain_at.val))

/-- Why the octets `rcv` failed the connection `y`: the specification refuses them, the server
ended the connection, or one of the cases `Alt12` names. -/
def Failing12 (F : error.Error → Prop) (I : provider.RecordKey K) (cfg : Config12 Pk) (l0 : List Sent12) (w0 : Nat)
    (rcv : ByteArray)
    (y : tls12.connection.Connection12 P H K E D) (e : error.Error) : Prop :=
  y.out.val.length ≤ outCap ∧ WriteRep I y ∧
    ((∃ a s, errAlert e = some a ∧ Rejects12 cfg rcv s a) ∨
      (∃ d code, e = .Peer d ∧ error.AlertDescription.code d = ok code ∧ Ends12 cfg rcv code.val) ∨
      ∃ full, Alt12 F cfg l0 w0 rcv e full)

theorem header_wanted_spec (rx : Slice Std.U8) (h : Started rx.val) :
    tls12.connection.header_wanted rx ⦃ n => 0 < n.val ∧ n.val ≤ 5 + (2 ^ 14 + 256) ∧
      (rx.val.length < 5 ∧ rx.val.length + n.val = 5 ∨
        5 ≤ rx.val.length ∧ rx.val.length + n.val = recordLen rx.val) ⦄ :=
  wanted_spec rx h

theorem five_octets (v : List Std.U8) (h5 : v.length = 5) :
    bs v = Tls.Spec.u8 v[0]!.val ++ Tls.Spec.u16 (v[1]!.val * 256 + v[2]!.val) ++
      Tls.Spec.u16 (v[3]!.val * 256 + v[4]!.val) := by
  obtain ⟨o1, o2, o3, o4, o5, hv5⟩ : ∃ a b c d e, v = [a, b, c, d, e] := by
    match v, h5 with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  rw [hv5]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, u8_octet, u16_octets]
  rw [← bs_append, ← bs_append]; rfl

theorem u8_lt (a : Std.U8) : a.val < 2 ^ 8 := by scalar_tac

theorem u16_lt (a b : Std.U8) : a.val * 256 + b.val < 2 ^ 16 := by
  have := u8_lt a; have := u8_lt b; omega

/-! ## A piece of the server's octets -/

theorem take12_spec {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} (law : Laws12 inst vinst env Abs cfg rel)
    {o0 : Outs K} {l0 : List Sent12} (x : tls12.connection.Connection12 P H K E D) {c : Conn12} {rcv dlv : ByteArray}
    (hx : Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 x c rcv dlv)
    (hidle : x.plain_at = x.plain_end) (data : Slice Std.U8) (h0 : 0 < data.val.length) :
    tls12.connection.Connection12.take inst vinst x env data ⦃ y => match y.1 with
      | .Ok n => 0 < n.val ∧ n.val ≤ data.val.length ∧
          ∃ c', Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 y.2 c'
            (rcv ++ bs (data.val.take n.val)) dlv
      | .Err e => ∃ n, n ≤ data.val.length ∧
          Failing12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst cfg l0 o0.1.val.length (rcv ++ bs (data.val.take n)) y.2 e ⦄ := by
  obtain ⟨hb, hsent, hr⟩ := hx
  have hcap := hb.cap
  have hlv : (Slice.len data).val = data.val.length := by rw [Slice.len_val]
  rcases hr with ⟨-, hst, hcl, hrec, b, hcnt, hrcv⟩ | ⟨-, _, -, hlt, -⟩
  swap
  · rw [hidle] at hlt; omega
  unfold tls12.connection.Connection12.take
  by_cases hc : x.peer_closed = true
  · rw [if_pos hc, WP.spec_ok]
    have hcc : c.closed = true := by rw [← hb.closed]; exact hc
    have hnil := hcl hcc
    refine ⟨by rw [hlv]; exact h0, by rw [hlv], c, hb, hsent, Or.inl ⟨hidle, hst, hcl, hrec, _,
      .ignored hcnt hcc (bs data.val), ?_⟩⟩
    rw [hrcv, hnil, hlv, List.take_length]; simp [bs_nil]
  rw [if_neg hc]
  have hopen : c.closed = false := by rw [← hb.closed]; simpa using hc
  have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := deref_val _
  step with header_wanted_spec (alloc.vec.Vec.deref x.rx) (by rw [hd]; exact started_of hst)
    as ⟨want, w1, w2, w3⟩
  rw [hd] at w3
  rw [(massert_ok _).mpr (show want > 0#usize from by
    show (0#usize : Std.Usize).val < want.val; simpa using w1)]
  simp only [bind_ok, lift, alloc.vec.Vec.reserve_exact]
  generalize hnd : core.cmp.impls.OrdUsize.min want (Slice.len data) = n
  have hn : n.val = min want.val data.val.length := by
    rw [← hnd, core.cmp.impls.OrdUsize.min_val, hlv]
  have hn1 : 0 < n.val := by omega
  have hn2 : n.val ≤ data.val.length := by omega
  obtain ⟨s1, hget, hs1⟩ := to_get data n hn2
  rw [hget, bind_ok, unwrap_some, bind_ok]
  have hum : 81923 ≤ Usize.max := by scalar_tac
  have hrxl : x.rx.val.length ≤ 5 + (2 ^ 14 + 256) := by
    rcases started_of hst with h | ⟨h, h'⟩ <;> omega
  have hsl : s1.val.length = n.val := by rw [hs1]; simp; omega
  step with extend_max x.rx s1 (by omega) as ⟨v, hv⟩
  have hvl : v.val.length = x.rx.val.length + n.val := by rw [hv]; simp; omega
  have hbytes : rcv ++ bs (data.val.take n.val) = b ++ bs v.val := by
    rw [hrcv, hv, hs1, bs_append, ByteArray.append_assoc]
  have hsame : 5 ≤ x.rx.val.length → recordLen v.val = recordLen x.rx.val := by
    intro h5
    unfold recordLen
    rw [hv, getElem!_pos _ 3 (by simp; omega), getElem!_pos _ 4 (by simp; omega),
      List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      getElem!_pos x.rx.val 3 (by omega), getElem!_pos x.rx.val 4 (by omega)]
  have hsame0 : 5 ≤ x.rx.val.length → v.val[0]! = x.rx.val[0]! := by
    intro h5
    rw [hv, getElem!_pos _ 0 (by simp; omega), List.getElem_append_left (by omega),
      getElem!_pos x.rx.val 0 (by omega)]
  have hlenv : (alloc.vec.Vec.len v).val = v.val.length := by simp
  by_cases h5 : alloc.vec.Vec.len v ≥ record.HEADER_LEN
  swap
  · rw [if_neg h5, WP.spec_ok]
    have h5 : ¬ record.HEADER_LEN.val ≤ (alloc.vec.Vec.len v).val := h5
    rw [header_len, hlenv] at h5
    refine ⟨hn1, hn2, c, { hb with }, hsent, Or.inl ⟨hidle, Or.inl (by show v.val.length < 5; omega), ?_, hrec, b, hcnt,
      hbytes⟩⟩
    rw [hopen]; intro h; cases h
  rw [if_pos h5]
  have h5 : record.HEADER_LEN.val ≤ (alloc.vec.Vec.len v).val := h5
  rw [header_len, hlenv] at h5
  have hdv : (alloc.vec.Vec.deref v).val = v.val := deref_val _
  step with header_read_spec (alloc.vec.Vec.deref v) (by simp only [Slice.length, hdv]; omega)
    as ⟨hd, ht, hver, hlen⟩
  rw [hdv] at ht hver hlen
  have hold : 5 ≤ x.rx.val.length → (Tls.Spec.Tls12.contentType? v.val[0]!.val).isSome ∧
      recordLen v.val ≤ 5 + rustLimit x.read.isSome ∧ x.rx.val.length < recordLen v.val := by
    intro h
    rcases hst with h' | ⟨a1, a2, a3⟩
    · omega
    rw [hsame0 h, hsame h]; exact ⟨a2, a3, a1⟩
  have hnew : ¬ 5 ≤ x.rx.val.length → v.val.length = 5 := by intro h; omega
  have hhead : ¬ 5 ≤ x.rx.val.length → rcv ++ bs (data.val.take n.val) =
      b ++ (Tls.Spec.u8 v.val[0]!.val ++ Tls.Spec.u16 (v.val[1]!.val * 256 + v.val[2]!.val) ++
        Tls.Spec.u16 (v.val[3]!.val * 256 + v.val[4]!.val)) := by
    intro h; rw [hbytes, five_octets v.val (hnew h)]
  obtain ⟨o, ho, hos⟩ := from_code12 hd.content_type
  rw [ho, bind_ok]
  rw [ht] at hos
  cases o with
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ite_true,
      tls12.connection.unexpected_record, bind_ok, WP.spec_ok]
    have hnone : Tls.Spec.Tls12.contentType? v.val[0]!.val = none := by
      cases hc' : Tls.Spec.Tls12.contentType? v.val[0]!.val
      · rfl
      · rw [hc'] at hos; cases hos
    have hx5 : ¬ 5 ≤ x.rx.val.length := fun h => by
      have := (hold h).1; rw [hnone] at this; cases this
    refine ⟨n.val, hn2, hcap, hb.write, Or.inl ⟨.unexpectedMessage, c.session, rfl, ?_⟩⟩
    rw [hhead hx5]
    exact .header hcnt.run hopen (u8_lt _) (u16_lt _ _) (u16_lt _ _)
      (fun f _ => .record (type_refused _ _ hnone))
  | some t =>
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
    lift, bind_ok]
  have hsome : (Tls.Spec.Tls12.contentType? v.val[0]!.val).isSome := by rw [← hos]; rfl
  generalize hL : core.convert.num.FromUsizeU16.from hd.len = L
  have hLv : L.val = v.val[3]!.val * 256 + v.val[4]!.val := by rw [← hL, ← hlen]; simp
  have hrl : recordLen v.val = 5 + L.val := by unfold recordLen; rw [hLv]
  have body : ∀ lim : Std.Usize, lim.val = rustLimit x.read.isSome →
      (if L > lim then
        ok (core.result.Result.Err (error.Error.Local error.AlertDescription.RecordOverflow
          error.Reason.RecordOverflow), { x with rx := v })
      else do
        let i2 := alloc.vec.Vec.len v
        let i3 ← record.HEADER_LEN + L
        if i2 = i3 then do
          let (r, self1) ← tls12.connection.Connection12.record inst vinst { x with rx := v } env
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok n, self1)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.Usize (core.convert.FromSame error.Error) residual
            ok (r1, self1)
        else ok (core.result.Result.Ok n, { x with rx := v })) ⦃ y => match y.1 with
      | .Ok n => 0 < n.val ∧ n.val ≤ data.val.length ∧
          ∃ c', Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 y.2 c'
            (rcv ++ bs (data.val.take n.val)) dlv
      | .Err e => ∃ n, n ≤ data.val.length ∧
          Failing12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst cfg l0 o0.1.val.length (rcv ++ bs (data.val.take n)) y.2
            e ⦄ := by
    intro lim hlim
    by_cases hover : L > lim
    · rw [if_pos hover, WP.spec_ok]
      have hover : lim.val < L.val := hover
      have hx5 : ¬ 5 ≤ x.rx.val.length := fun h => by have := (hold h).2.1; omega
      refine ⟨n.val, hn2, hcap, hb.write, Or.inl ⟨.recordOverflow, c.session, rfl, ?_⟩⟩
      rw [hhead hx5]
      exact .header hcnt.run hopen (u8_lt _) (u16_lt _ _) (u16_lt _ _)
        (fun f hf => .record (length_refused hb.keys _ hsome (by rw [hf, ← hLv, ← hlim]; exact hover)))
    rw [if_neg hover]
    have hover : ¬ lim.val < L.val := hover
    step as ⟨i3, hi3⟩
    rw [header_len] at hi3
    by_cases hwhole : alloc.vec.Vec.len v = i3
    swap
    · rw [if_neg hwhole, WP.spec_ok]
      have hne : v.val.length ≠ 5 + L.val := fun h =>
        hwhole (UScalar.eq_of_val_eq (by rw [hlenv, h, hi3]))
      have hle : v.val.length ≤ recordLen v.val := by
        by_cases h : 5 ≤ x.rx.val.length
        · rw [hsame h]; omega
        · rw [hnew h, hrl]; omega
      refine ⟨hn1, hn2, c, { hb with }, hsent, Or.inl ⟨hidle,
        Or.inr ⟨by show v.val.length < recordLen v.val; rw [hrl] at hle ⊢; omega, hsome,
          by show recordLen v.val ≤ 5 + rustLimit x.read.isSome; rw [hrl, ← hlim]; omega⟩, ?_, hrec, b,
        hcnt, hbytes⟩⟩
      rw [hopen]; intro h; cases h
    rw [if_pos hwhole]
    have hlen5 : v.val.length = 5 + L.val := by rw [← hlenv, hwhole, hi3]
    have hl5 : (v.val[3]!).val * 256 + (v.val[4]!).val = v.val.length - 5 := by omega
    step with record12_spec law { x with rx := v } c { hb with } h5 hl5
      (by show v.val.length - 5 ≤ rustLimit x.read.isSome; omega) hidle as ⟨r1, y, hy⟩
    have henc : Tls.Spec.encodeRecord (recordOf v.val).type (recordOf v.val).version
        (recordOf v.val).fragment = bs v.val := record_octets v.val h5 hl5
    obtain ⟨k1, k2, k3⟩ := hy
    cases r1 with
    | Err e =>
      question
      refine ⟨n.val, hn2, k1, k2, ?_⟩
      rw [hbytes, ← henc]
      rcases k3 with ⟨a, s, m1, m2⟩ | ⟨d, code, m1, m2, m3⟩ | m
      · exact Or.inl ⟨a, s, m1, .record hcnt.run hopen m2⟩
      · exact Or.inr (Or.inl ⟨d, code, m1, m2, .record hcnt.run hopen m3⟩)
      · obtain ⟨full, m⟩ := m
        obtain ⟨l, hl, hem⟩ := hsent
        refine Or.inr (Or.inr ⟨full, .record hcnt hopen ⟨l, hl⟩ (fun h => ?_) m⟩)
        have := emits_quiet_out hem (h l hl) x
        show x.out.val.length = o0.1.val.length
        rw [← this]; rfl
    | Ok u =>
      question
      obtain ⟨c', dat, m1, m2, m3, m4, ⟨l, hl, hem⟩, m6⟩ := k3
      obtain ⟨l1, hl1, hem1⟩ := hsent
      refine ⟨hn1, hn2, c', m2, ⟨l1 ++ l, by rw [hl, hl1, List.append_assoc],
        emits_trans hem1 hem⟩, ?_⟩
      rw [hbytes, ← henc]
      have hcnt' := Counted12.record hcnt hopen m1
      have m6 : y.empty_records.val = emptiesAfter c (recordOf v.val) x.empty_records.val := m6
      rw [← m6] at hcnt'
      rw [hrec] at m4
      rcases m3 with ⟨rfl, m7, m8⟩ | ⟨m7, m8, m9⟩
      · exact Or.inl ⟨m8, by rw [m7]; exact Or.inl (by simp), fun _ => m7, by rw [m4]; simp, _,
          hcnt', by rw [m7]; simp [bs_nil]⟩
      · exact Or.inr ⟨hcnt', dat, m4, m7, m8, m9⟩
  try simp only [core.option.Option.is_some]
  by_cases hk : x.read.isSome = true
  · rw [if_pos hk]
    step with max_ciphertext_spec as ⟨lim, hlim⟩
    exact body lim (by rw [hlim, hk]; rfl)
  · rw [if_neg hk]
    step with max_plaintext_spec as ⟨lim, hlim⟩
    exact body lim (by rw [hlim, eq_false_of_ne_true hk]; rfl)

/-- `pieces`: the octets taken, up to application data that the caller has to read first. -/
theorem pieces12_spec {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} (law : Laws12 inst vinst env Abs cfg rel)
    {o0 : Outs K} {l0 : List Sent12} (x : tls12.connection.Connection12 P H K E D) {c : Conn12} {rcv dlv : ByteArray}
    (hx : Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 x c rcv dlv)
    (data : Slice Std.U8) :
    tls12.connection.Connection12.pieces inst
      (handshake.Env.Insts.Tls_clientConnectionOnPieceConnection12 inst vinst) x env data ⦃ y =>
      match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧
          (n.val = data.val.length ∨ y.2.plain_at ≠ y.2.plain_end) ∧
          ∃ c', Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 y.2 c'
            (rcv ++ bs (data.val.take n.val)) dlv
      | .Err e => ∃ n, n ≤ data.val.length ∧
          Failing12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst cfg l0 o0.1.val.length (rcv ++ bs (data.val.take n)) y.2
            e ⦄ := by
  unfold tls12.connection.Connection12.pieces tls12.connection.Connection12.pieces_loop
  have hlv : (Slice.len data).val = data.val.length := by rw [Slice.len_val]
  apply WP.spec_bind (Pₘ := fun y : tls12.connection.Connection12 P H K E D × Std.Usize ×
      Option error.Error => match y.2.2 with
    | none => y.2.1.val ≤ data.val.length ∧
        (y.2.1.val = data.val.length ∨ y.1.plain_at ≠ y.1.plain_end) ∧
        ∃ c', Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 y.1 c'
          (rcv ++ bs (data.val.take y.2.1.val)) dlv
    | some e => ∃ n, n ≤ data.val.length ∧
        Failing12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst cfg l0 o0.1.val.length (rcv ++ bs (data.val.take n)) y.1 e)
  · apply loop.spec_decr_nat
      (fun y : tls12.connection.Connection12 P H K E D × Std.Usize × Option error.Error =>
        if y.2.2.isNone then data.val.length - y.2.1.val + 1 else 0)
      (fun y => match y.2.2 with
        | none => y.2.1.val ≤ data.val.length ∧
            ∃ c', Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 y.1 c'
              (rcv ++ bs (data.val.take y.2.1.val)) dlv
        | some e => ∃ n, n ≤ data.val.length ∧
            Failing12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst cfg l0 o0.1.val.length (rcv ++ bs (data.val.take n)) y.1 e)
    · rintro ⟨x1, used, failed⟩ hinv
      dsimp only at hinv ⊢
      unfold tls12.connection.Connection12.pieces_loop.body
      cases failed with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false,
          WP.spec_ok]
        exact hinv
      | none =>
      obtain ⟨hu, ⟨c1, hd⟩⟩ := hinv
      simp only [core.option.Option.is_none, Option.isNone_none, ite_true]
      by_cases hlt : used < Slice.len data
      swap
      · rw [if_neg hlt, WP.spec_ok]
        have hlt : ¬ used.val < (Slice.len data).val := hlt
        exact ⟨hu, Or.inl (by dsimp only; omega), ⟨c1, hd⟩⟩
      rw [if_pos hlt]
      have hlt : used.val < (Slice.len data).val := hlt
      by_cases hidle : x1.plain_at = x1.plain_end
      swap
      · rw [if_neg hidle, WP.spec_ok]
        exact ⟨hu, Or.inr hidle, ⟨c1, hd⟩⟩
      rw [if_pos hidle]
      obtain ⟨s, hget, hs⟩ := from_get data used (by omega)
      rw [hget, bind_ok, unwrap_some, bind_ok]
      have hsl : s.val.length = data.val.length - used.val := by rw [hs, List.length_drop]
      have hjoin : ∀ n, rcv ++ bs (data.val.take used.val) ++ bs (s.val.take n) =
          rcv ++ bs (data.val.take (used.val + n)) := by
        intro n
        rw [hs, ByteArray.append_assoc, ← bs_append, List.take_add]
      show (do
        let (r, self1) ← tls12.connection.Connection12.take inst vinst x1 env s
        match r with
        | core.result.Result.Ok n =>
          let used1 ← used + n
          ok (cont (self1, used1, none))
        | core.result.Result.Err e => ok (cont (self1, used, some e))) ⦃ _ ⦄
      step with take12_spec law x1 hd hidle s (by omega) as ⟨r, x2, hy⟩
      cases r with
      | Err e =>
        obtain ⟨n, hn, hf⟩ := hy
        simp only [WP.spec_ok]
        refine ⟨⟨used.val + n, by omega, ?_⟩, by simp⟩
        rw [← hjoin]
        exact hf
      | Ok n =>
        obtain ⟨m1, m2, ⟨c2, m4⟩⟩ := hy
        dsimp only
        step as ⟨used1, hu1⟩
        rw [hjoin, ← hu1] at m4
        exact ⟨by omega, ⟨c2, m4⟩, by simp; omega⟩
    · exact ⟨by simp, ⟨c, by simpa [bs_nil] using hx⟩⟩
  · rintro ⟨x1, used, failed⟩ hy
    cases failed with
    | none => simp only [uncurry_apply_pair, WP.spec_ok]; exact hy
    | some e => simp only [uncurry_apply_pair, WP.spec_ok]; exact hy

/-! ## Failing -/

/-- `fail`: the connection fails with `e`, queueing the alert of `e` if it has one. -/
theorem fail12_spec {inst : provider.Provider P H K E D} (hdit : DitHolds)
    (x : tls12.connection.Connection12 P H K E D) (e : error.Error)
    (hcap : x.out.val.length ≤ outCap) (hw : WriteRep inst.RecordKeyInst x) :
    tls12.connection.Connection12.fail inst x e ⦃ y => y.1 = e ∧ y.2.phase = .Failed e ∧
      y.2.out.val.length ≤ outCap ∧
      (error.Error.alert e = ok none → y.2 = { x with phase := .Failed e }) ∧
      (∀ d, error.Error.alert e = ok (some d) → ∃ code, error.AlertDescription.code d = ok code ∧
        AlertQueued inst.RecordKeyInst x { y.2 with phase := x.phase } tls12.connection.FATAL code) ⦄ := by
  unfold tls12.connection.Connection12.fail
  obtain ⟨o, ho⟩ : ∃ o, error.Error.alert e = ok o := by cases e <;> exact ⟨_, rfl⟩
  rw [ho, bind_ok]
  cases o with
  | none =>
    rw [WP.spec_ok]
    exact ⟨rfl, rfl, hcap, fun _ => rfl, fun d h => by simp at h⟩
  | some d =>
    dsimp only
    apply WP.spec_bind (send_alert12_spec hdit x hcap hw tls12.connection.FATAL d)
    rintro x1 ⟨code, hcode, hq⟩
    rw [WP.spec_ok]
    have hq' := hq
    obtain ⟨q1, q2, -, -⟩ := hq
    refine ⟨rfl, rfl, q1, fun h => by simp at h, fun d' h => ?_⟩
    simp only [ok.injEq, Option.some.injEq] at h
    subst h
    refine ⟨code, hcode, ?_⟩
    have hx1 : x1.phase = x.phase := by rw [q2]
    have heq : ({ x1 with phase := x.phase } : tls12.connection.Connection12 P H K E D) = x1 := by
      rw [← hx1]
    show AlertQueued _ x { x1 with phase := x.phase } _ _
    rw [heq]
    exact hq'

theorem live12_spec (inst : provider.Provider P H K E D) (x : tls12.connection.Connection12 P H K E D)
    {st : tls12.handshake.State12 P H K E D} (h : x.phase = .Live st) :
    tls12.connection.Connection12.live inst x = ok (.Ok ()) := by
  unfold tls12.connection.Connection12.live; rw [h]

/-- `Connection12::input`: the connection after the octets taken is the specification's, and a
refusal is the specification's with its alert, or one of the cases `Alt12` names; the connection
fails with it and queues its alert. -/
theorem input12_spec {inst : prf.PrfProvider P H K E D}
    {vinst : verify.Authenticator V P H' K' E' D'} {env : handshake.Env P V}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {cfg : Config12 Pk}
    {rel : x509_verify.signature.PublicKey → Pk → Prop} (law : Laws12 inst vinst env Abs cfg rel)
    {o0 : Outs K} {l0 : List Sent12} (x : tls12.connection.Connection12 P H K E D) {c : Conn12} {rcv dlv : ByteArray}
    (hx : Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 x c rcv dlv)
    (data : Slice Std.U8) :
    tls12.connection.Connection12.input inst vinst x env data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧
          (n.val = data.val.length ∨ y.2.plain_at ≠ y.2.plain_end) ∧
          ∃ c', Driven12 inst.providerProviderInst.RecordKeyInst Abs env.config.alpn cfg o0 l0 y.2 c'
            (rcv ++ bs (data.val.take n.val)) dlv
      | .Err e => y.2.phase = .Failed e ∧
          ∃ n, ∃ x1 : tls12.connection.Connection12 P H K E D, n ≤ data.val.length ∧
          Failing12 (Ske12P.Why12 inst.providerProviderInst vinst env) inst.providerProviderInst.RecordKeyInst cfg l0 o0.1.val.length (rcv ++ bs (data.val.take n)) x1 e ∧
          (error.Error.alert e = ok none → y.2 = { x1 with phase := .Failed e }) ∧
          (∀ d, error.Error.alert e = ok (some d) → ∃ code, error.AlertDescription.code d = ok code ∧
            AlertQueued inst.providerProviderInst.RecordKeyInst x1 { y.2 with phase := x1.phase }
              tls12.connection.FATAL code) ⦄ := by
  obtain ⟨st, hph, -⟩ := hx.between.live
  unfold tls12.connection.Connection12.input
  rw [live12_spec inst.providerProviderInst x hph]
  simp only [bind_ok]
  question
  step with pieces12_spec law x hx data as ⟨r, x1, hy⟩
  cases r with
  | Ok n =>
    simp only [WP.spec_ok]
    exact hy
  | Err e =>
    obtain ⟨n, hn, hf⟩ := hy
    dsimp only
    step with fail12_spec law.dit x1 e hf.1 hf.2.1 as ⟨e1, x2, f1, f2, f3, f4, f5⟩
    exact ⟨by rw [f1]; exact f2, n, x1, hn, by rw [f1]; exact hf, by rw [f1]; exact f4,
      by rw [f1]; exact f5⟩

/-! ## A caller that takes the output -/

/-- The sessions before the client's flight. -/
def preFlight : Session12 → Bool
  | .waitServerHello | .waitCertificate _ _ | .waitKeyExchange _ _ _ _ | .waitDoneOrRequest _ _ _ _
  | .waitDone _ _ _ _ => true
  | _ => false

theorem step_pre {cfg : Config12 Pk} {fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey}
    {s s' : Session12} {msg : ByteArray} {out : Sent12}
    (h : Tls.Spec.Tls12.clientStep12 cfg fresh s msg = .ok (s', out)) (hp : preFlight s' = true) :
    preFlight s = true ∧ out = .nothing := by
  cases s <;>
    simp only [Tls.Spec.Tls12.clientStep12, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Tls.Spec.ensure, throw, throwThe, MonadExceptOf.throw] at h <;>
    (repeat' split at h) <;> (try obtain ⟨rfl, rfl⟩ := h) <;> simp_all [preFlight]

theorem flight_pre {cfg : Config12 Pk} {fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey}
    {s s' : Session12} {msg : ByteArray} {f : Tls.Spec.Tls12.Flight}
    (h : Tls.Spec.Tls12.clientStep12 cfg fresh s msg = .ok (s', .flight f)) : preFlight s = true := by
  cases s <;>
    simp only [Tls.Spec.Tls12.clientStep12, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Tls.Spec.ensure, throw, throwThe, MonadExceptOf.throw] at h <;>
    (repeat' split at h) <;> (try obtain ⟨rfl, rfl⟩ := h) <;> simp_all [preFlight]

theorem reads_pre {cfg : Config12 Pk} {c0 c : Conn12} (h : Reads12 cfg c0 c) :
    preFlight c.session = true →
      preFlight c0.session = true ∧ ∃ l, c.sent = c0.sent ++ l ∧ Quiet l := by
  induction h with
  | refl => exact fun hp => ⟨hp, [], by simp, fun _ h => by cases h⟩
  | message _ _ _ fresh hs ih =>
    intro hp
    obtain ⟨h1, h2⟩ := step_pre hs hp
    obtain ⟨h3, l, h4, h5⟩ := ih h1
    refine ⟨h3, l ++ [.nothing], ?_, ?_⟩
    · show _ ++ [_] = _
      rw [h4, h2, List.append_assoc]
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact h5 y hy
      · exact List.mem_singleton.mp hy

/-- Before its flight the client has sent nothing. -/
theorem counted_pre {cfg : Config12 Pk} {b : ByteArray} {c : Conn12} {n : Nat}
    (h : Counted12 cfg b c n) : preFlight c.session = true → Quiet c.sent := by
  induction h with
  | start => intro _ y hy; cases hy
  | record _ _ hr ih =>
    intro hp
    cases hr with
    | changeCipherSpec _ _ _ => simp [preFlight] at hp
    | handshake _ _ hrd _ =>
      obtain ⟨h1, l, h2, h3⟩ := reads_pre hrd hp
      have hq := ih h1
      rw [h2]
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hq y hy
      · exact h3 y hy
    | alert _ _ _ => exact ih hp
    | closeNotify _ _ _ => exact ih hp
    | applicationData _ _ => exact ih hp
  | ignored _ _ _ ih => exact ih

/-- **OutputFull can't happen to a caller that takes the output.** With the output empty when
`input` starts (`w0 = 0`), no refusal is OutputFull: the flight comes before the client sends
anything else, and it fits in the empty buffer. -/
theorem drained_no_output_full {cfg : Config12 Pk} {l0 : List Sent12} {rcv : ByteArray}
    {e : error.Error} {full : Bool} (h : Alt12 F cfg l0 0 rcv e full) : full = false := by
  cases h with
  | record hc _ hl0 h0 ha =>
  cases ha with
  | message _ _ hr _ _ ha hu =>
    cases ha with
    | outputFull hs hfull hsmall =>
      exfalso
      have hpre := flight_pre (hs noKey)
      obtain ⟨h1, lq, h2, h3⟩ := reads_pre hr hpre
      have hq := counted_pre hc h1
      have hu' := hu (fun l' hl' => by
        rw [h2] at hl'
        have := List.append_cancel_left hl'
        subst this; exact h3)
      have h0' := h0 (fun l' hl' y hy => hq y (by rw [hl']; exact List.mem_append_right _ hy))
      unfold outCap at hfull; omega
    | _ => rfl
  | _ => rfl

end TlsClient.Drv12P
