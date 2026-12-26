import TlsClient.Proofs.Driver12

/-!
# The TLS 1.2 client's other operations

What the caller reads and writes, the output it takes, and the buffers it releases. Each keeps
`Driven12`, so the connection between any two calls is the specification's, and a write goes out
as RFC 5246 section 6.2.3.3's record under the client's keys of the flight's key block.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.Drv12P

open TlsClient.CodecP TlsClient.RecordP TlsClient.ProtectP TlsClient.Protect12P TlsClient.SessionP
  TlsClient.Ccs12P TlsClient.MessageP TlsClient.Send12P TlsClient.Step12P TlsClient.Msgs12P
  TlsClient.Rec12P
open Tls.Spec.Tls12 (RecordAead Session12 Sent12 Config12 Conn12)

variable {P V H K E D Pk : Type}

section
variable {I : provider.RecordKey K} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
  {alpn : Slice (Slice Std.U8)} {cfg : Config12 Pk} {o0 : Outs K} {l0 : List Sent12}
  {x : tls12.connection.Connection12 P H K E D} {c : Conn12} {rcv dlv : ByteArray}

/-- The connection with another output and write state that keep the client's keys: `Driven12`
from that output on. -/
theorem Driven12.reframe (hx : Driven12 I Abs alpn cfg o0 l0 x c rcv dlv)
    {y : tls12.connection.Connection12 P H K E D}
    (hy : y = { x with out := y.out, write := y.write }) (hcap : y.out.val.length ≤ outCap)
    (hw : WriteRep I y) (hk : WriteKeys12 I c.session y.write) :
    Driven12 I Abs alpn cfg (outs y) c.sent y c rcv dlv := by
  obtain ⟨o, w, rfl⟩ : ∃ o w, y = { x with out := o, write := w } := ⟨_, _, hy⟩
  obtain ⟨hb, -, hr⟩ := hx
  exact ⟨{ hb with cap := hcap, write := hw, wkeys := hk }, ⟨[], by simp, .nil _⟩, hr⟩

/-- `Connection12::read`: the next octets of the application data, in order. -/
theorem read12_spec (inst : provider.Provider P H K E D)
    (hx : Driven12 I Abs alpn cfg o0 l0 x c rcv dlv) (out : Slice Std.U8) :
    tls12.connection.Connection12.impl.read inst x out ⦃ r y out' => ∃ n : Std.Usize, r = .Ok n ∧
      n.val ≤ out.val.length ∧ out'.val.length = out.val.length ∧
      out'.val.drop n.val = out.val.drop n.val ∧
      (n.val = 0 → out.val.length = 0 ∨ x.plain_at = x.plain_end) ∧
      y = { x with rx := y.rx, plain_at := y.plain_at, plain_end := y.plain_end } ∧
      Driven12 I Abs alpn cfg o0 l0 y c rcv (dlv ++ bs (out'.val.take n.val)) ⦄ := by
  obtain ⟨st, hph, -⟩ := hx.between.live
  unfold tls12.connection.Connection12.impl.read
  by_cases hidle : x.plain_at = x.plain_end
  · rw [ite_of_pos hidle]
    split
    · simp only [WP.spec_ok, uncurry_apply_pair]
      exact ⟨0#usize, rfl, by simp, rfl, rfl, fun _ => Or.inr hidle, rfl, by simpa [bs_nil] using hx⟩
    all_goals (next h => rw [hph] at h; cases h)
  rw [ite_of_neg hidle]
  obtain ⟨hb, hs, hr⟩ := hx
  rcases hr with ⟨h1, -⟩ | ⟨hrun, data, hrec, hlt, hle, hdata⟩
  · exact absurd h1 hidle
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  set n := core.cmp.impls.OrdUsize.min (Slice.len out) i1 with hn
  have hnv : n.val = min out.val.length (x.plain_end.val - x.plain_at.val) := by
    rw [hn, core.cmp.impls.OrdUsize.min_val, hi1, Slice.len_val]
  step as ⟨i2, hi2⟩
  have hd : (alloc.vec.Vec.deref x.rx).val = x.rx.val := deref_val _
  obtain ⟨s1, hg, hs1⟩ := Rec12P.range_get (alloc.vec.Vec.deref x.rx) x.plain_at i2 (by omega)
    (by rw [hd]; omega)
  rw [hg]
  simp only [core.option.Option.unwrap_or_default, bind_ok]
  have hs1 : s1.val = (x.rx.val.take i2.val).drop x.plain_at.val := by
    rw [hs1, List.drop_take, hd]
  have hs1l : s1.val.length = n.val := by
    rw [hs1]; simp only [List.length_drop, List.length_take]; omega
  step with core.slice.Slice.split_at_mut.spec out n (by show n.val ≤ out.val.length; omega) as
    ⟨dst, rest, back, g1, g2, g3, g4, g5⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dst s1
    (by rw [g1]; exact hs1l.symm) as ⟨s2, hs2⟩
  have hout : (back (s2, rest)).val = s1.val ++ out.val.drop n.val := by
    obtain ⟨h, -⟩ := g5 s2 rest (by simp only [Slice.length] at g1 ⊢; rw [hs2, hs1l]) g2
    rw [h, hs2, g4]
  have htake : (back (s2, rest)).val.take n.val = s1.val := by
    rw [hout, List.take_left' hs1l]
  have hdrop : (back (s2, rest)).val.drop n.val = out.val.drop n.val := by
    rw [hout, List.drop_left' hs1l]
  have hlen : (back (s2, rest)).val.length = out.val.length := by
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
    refine ⟨n, rfl, by omega, hlen, hdrop, by omega, rfl, { hb with }, hs, Or.inl ⟨rfl, Or.inl ?_,
      ?_, ?_, rcv, hrun, ?_⟩⟩
    · simp
    · intro _; rfl
    · rw [htake, hrec, hsplit, hend]
      rw [List.drop_of_length_le (by simp)]; simp [bs_nil]
    · simp [bs_nil]
  · rw [ite_of_neg hend]
    simp only [WP.spec_ok, uncurry_apply_pair]
    have hend : i2.val ≠ x.plain_end.val := fun h => hend (UScalar.val_eq_imp _ _ h)
    refine ⟨n, rfl, by omega, hlen, hdrop, by omega, rfl, { hb with }, hs, Or.inr ⟨hrun, _, ?_, ?_,
      hle, rfl⟩⟩
    · rw [htake, hrec, hsplit, ByteArray.append_assoc]
    · show i2.val < x.plain_end.val; omega

/-- `Connection12::consume_output` drops the octets sent. -/
theorem consume12_spec (inst : provider.Provider P H K E D)
    (hx : Driven12 I Abs alpn cfg o0 l0 x c rcv dlv) (n : Std.Usize)
    (hn : n.val ≤ x.out.val.length) :
    tls12.connection.Connection12.consume_output inst x n ⦃ y =>
      Driven12 I Abs alpn cfg (outs y) c.sent y c rcv dlv ∧ y.out.val = x.out.val.drop n.val ∧
        y = { x with out := y.out } ⦄ := by
  have hcap := hx.between.cap
  unfold tls12.connection.Connection12.consume_output
  dsimp only
  rw [(massert_ok _).mpr (show n ≤ alloc.vec.Vec.len x.out from by
    show n.val ≤ (alloc.vec.Vec.len x.out).val; simpa using hn)]
  simp only [bind_ok]
  unfold connection.drop_front
  rw [ite_of_pos (by simpa using hn)]
  simp only [bind_ok, WP.spec_ok]
  refine ⟨hx.reframe rfl (by simp; omega) hx.between.write hx.between.wkeys, by simp, by simp⟩

/-- `Connection12::release_buffers` returns the connection the model holds: an empty vector is
`Vec.new`. -/
theorem release12_spec (inst : provider.Provider P H K E D)
    (y : tls12.connection.Connection12 P H K E D) :
    tls12.connection.Connection12.release_buffers inst y = ok y := by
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
  unfold tls12.connection.Connection12.release_buffers
  simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, bind_ok, decide_eq_true_eq, k]
  split
  · next h => rw [r y.out h]
  · rfl

/-- `Connection12::write` on a client whose handshake has finished: RFC 5246 section 6.2.3.3's
record of the application data under the client's keys of the flight's key block, at the sequence
number of the client's write state, which the record moves one on (section 6.1: "sequence numbers
... incremented after each record"). Before the handshake finishes, `Closed` and nothing changes;
`BufferFull` leaves the client's keys; any other error fails the connection, and is `Provider`, or
`Bound InternalError Sequence` for a sequence number past section 6.1's `2^64 - 1`. -/
theorem write12_seq_spec {inst : provider.Provider P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {alpn : Slice (Slice Std.U8)} {cfg : Config12 Pk} {o0 : Outs K} {l0 : List Sent12}
    {x : tls12.connection.Connection12 P H K E D} {c : Conn12} {rcv dlv : ByteArray}
    (hdit : DitHolds) (hx : Driven12 inst.RecordKeyInst Abs alpn cfg o0 l0 x c rcv dlv)
    (data : Slice Std.U8) :
    tls12.connection.Connection12.impl.write inst x data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          Driven12 inst.RecordKeyInst Abs alpn cfg (outs y.2) c.sent y.2 c rcv dlv ∧
          ∃ acc f seq r, c.session = .connected acc f ∧
            Tls.Spec.Tls12.protectRecord12 (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv seq
              (Tls.Spec.Tls12.explicitNonce (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq)
              .applicationData (bs (data.val.take n.val)) = some r ∧
            bs y.2.out.val = bs x.out.val ++ r ∧
            (∃ p, x.write = some p ∧ ProtRep12 inst.RecordKeyInst (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq p) ∧
            ∃ p', y.2.write = some p' ∧ ProtRep12 inst.RecordKeyInst
              (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase (seq + 1) p'
      | .Err e => (e = .Closed ∧ y.2 = x ∧ c.session.negotiating = true) ∨
          (e = .BufferFull ∧ Driven12 inst.RecordKeyInst Abs alpn cfg (outs y.2) c.sent y.2 c rcv dlv) ∨
          (y.2.phase = .Failed e ∧ ∃ acc f seq p, c.session = .connected acc f ∧ x.write = some p ∧
            ProtRep12 inst.RecordKeyInst (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq p ∧
            ((Tls.Spec.Tls12.maxSequenceNumber12 < seq ∧ e = .Bound .InternalError .Sequence) ∨
              e = .Provider)) ⦄ := by
  obtain ⟨st, hph, hrep⟩ := hx.between.live
  have hcap := hx.between.cap
  have hwk := hx.between.wkeys
  unfold tls12.connection.Connection12.impl.write
  rw [live12_spec inst x hph]
  question
  -- the handshake has not finished: no write state, or a state before `Connected`
  have hneg : ∀ (hs : ∀ acc f, c.session ≠ .connected acc f), c.session.negotiating = true := by
    intro hs
    cases h : c.session with
    | connected acc f => exact absurd h (hs acc f)
    | _ => rfl
  cases hw : x.write with
  | none =>
    question
    refine Or.inl ⟨by simp, by simp, hneg fun acc f h => ?_⟩
    rw [h] at hwk
    simp only [WriteKeys12, keySel] at hwk
    obtain ⟨p, -, hp, -⟩ := hwk
    rw [hw] at hp; cases hp
  | some w =>
  simp only
  unfold tls12.connection.Connection12.connected
  rw [hph]
  cases st
  case Connected cc =>
    simp only [bind_ok, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false]
    obtain ⟨acc, f, hs⟩ : ∃ acc f, c.session = .connected acc f := by
      cases h : c.session <;> rw [h] at hrep <;> first | exact ⟨_, _, rfl⟩ | exact hrep.elim
    rw [hs] at hwk
    simp only [WriteKeys12, keySel] at hwk
    obtain ⟨p, seq, hp1, hp⟩ := hwk
    rw [hw] at hp1
    cases hp1
    have h5 : record.HEADER_LEN.val = 5 := by simp [record.HEADER_LEN]
    have hex8 : (Tls.Spec.Tls12.suiteAead acc.cipherSuite).recordIvLength ≤ 8 := by
      rcases record_iv (Tls.Spec.Tls12.suiteAead acc.cipherSuite) with e | e <;> omega
    step with room12_spec inst x hcap as ⟨room, hroom⟩
    step with overhead12_spec hp as ⟨ov, hov⟩
    step as ⟨i2, hi2⟩
    simp only [lift, bind_ok]
    step with max_plaintext_spec as ⟨m, hm⟩
    set n := core.cmp.impls.OrdUsize.min (core.cmp.impls.OrdUsize.min (Slice.len data) m)
      (core.num.Usize.saturating_sub room i2) with hn
    have hsat : (core.num.Usize.saturating_sub room i2).val = room.val - i2.val := by
      have := room.hBounds
      simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
        BitVec.toNat_ofNat] at this ⊢
      exact Nat.mod_eq_of_lt (by omega)
    have hnv : n.val = min (min data.val.length (2 ^ 14)) (room.val - i2.val) := by
      rw [hn, core.cmp.impls.OrdUsize.min_val, core.cmp.impls.OrdUsize.min_val, hsat, hm,
        Slice.len_val]
    have hnl : n.val ≤ data.val.length := by omega
    have hn14 : n.val ≤ 2 ^ 14 := by omega
    have hseal : ∀ (hpos : 0 < data.val.length → 0 < n.val),
        (do
          let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) data
            { «end» := n }
          let s ← core.option.Option.unwrap_or_default
            (Shared0Slice.Insts.CoreDefaultDefault Std.U8) o1
          let (r1, self1) ← tls12.connection.Connection12.seal inst x
            record.ContentType.ApplicationData s
          match r1 with
          | core.result.Result.Ok _ => ok (core.result.Result.Ok n, self1)
          | core.result.Result.Err e =>
            match e with
            | error.Error.Local _ _ => do
              let (e1, self2) ← tls12.connection.Connection12.fail inst self1 e
              ok (core.result.Result.Err e1, self2)
            | error.Error.Peer _ => do
              let (e1, self2) ← tls12.connection.Connection12.fail inst self1 e
              ok (core.result.Result.Err e1, self2)
            | error.Error.Certificate _ _ => do
              let (e1, self2) ← tls12.connection.Connection12.fail inst self1 e
              ok (core.result.Result.Err e1, self2)
            | error.Error.Bound _ _ => do
              let (e1, self2) ← tls12.connection.Connection12.fail inst self1 e
              ok (core.result.Result.Err e1, self2)
            | error.Error.Provider => do
              let (e1, self2) ← tls12.connection.Connection12.fail inst self1 error.Error.Provider
              ok (core.result.Result.Err e1, self2)
            | error.Error.BufferFull => ok (core.result.Result.Err error.Error.BufferFull, self1)
            | error.Error.Closed => do
              let (e1, self2) ← tls12.connection.Connection12.fail inst self1 error.Error.Closed
              ok (core.result.Result.Err e1, self2)
            | error.Error.Config => do
              let (e1, self2) ← tls12.connection.Connection12.fail inst self1 error.Error.Config
              ok (core.result.Result.Err e1, self2)) ⦃ y => match y.1 with
          | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
              Driven12 inst.RecordKeyInst Abs alpn cfg (outs y.2) c.sent y.2 c rcv dlv ∧
              ∃ acc f seq r, c.session = .connected acc f ∧
                Tls.Spec.Tls12.protectRecord12 (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
                  (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
                  (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv seq
                  (Tls.Spec.Tls12.explicitNonce (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase
                    seq)
                  .applicationData (bs (data.val.take n.val)) = some r ∧
                bs y.2.out.val = bs x.out.val ++ r ∧
            (∃ p, x.write = some p ∧ ProtRep12 inst.RecordKeyInst (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq p) ∧
            ∃ p', y.2.write = some p' ∧ ProtRep12 inst.RecordKeyInst
              (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase (seq + 1) p'
          | .Err e => (e = .Closed ∧ y.2 = x ∧ c.session.negotiating = true) ∨
              (e = .BufferFull ∧
                Driven12 inst.RecordKeyInst Abs alpn cfg (outs y.2) c.sent y.2 c rcv dlv) ∨
              (y.2.phase = .Failed e ∧ ∃ acc f seq p, c.session = .connected acc f ∧ x.write = some p ∧
            ProtRep12 inst.RecordKeyInst (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq p ∧
            ((Tls.Spec.Tls12.maxSequenceNumber12 < seq ∧ e = .Bound .InternalError .Sequence) ∨
              e = .Provider)) ⦄ := by
      intro hpos
      step with PrfP.get_range_to_spec data n hnl as ⟨o1, t, ho1, ht, htl⟩
      subst ho1
      simp only [core.option.Option.unwrap_or_default, bind_ok]
      apply WP.spec_bind (seal12_seq_spec hdit x hcap hw hp .ApplicationData t
        (by rw [ht, List.length_take]; exact le_trans (Nat.min_le_left _ _) hn14))
      rintro ⟨r1, y1⟩ ⟨q1, q2, q3⟩
      have hkeep : ∀ w' seq', y1.write = some w' →
          ProtRep12 inst.RecordKeyInst (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
            (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
            (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv
            (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq' w' →
          Driven12 inst.RecordKeyInst Abs alpn cfg (outs y1) c.sent y1 c rcv dlv := by
        intro w' seq' hw' hp'
        refine hx.reframe q2 q1 (fun w2 h2 => ?_) ?_
        · rw [hw'] at h2; cases h2; exact ⟨_, _, _, _, _, hp'⟩
        · rw [hs]; exact ⟨w', seq', hw', hp'⟩
      cases r1 with
      | Ok u =>
        obtain ⟨r, hr, hout, w', hw', hp'⟩ := q3
        question
        refine ⟨hnl, hpos, hkeep w' _ hw' hp', acc, f, seq, r, hs, ?_, hout, ⟨w, hw, hp⟩, w', hw', hp'⟩
        rw [← ht]; exact hr
      | Err e =>
        obtain ⟨hout, ⟨w', seq', hw', hp'⟩, hwhy⟩ := q3
        have hcap1 : y1.out.val.length ≤ outCap := q1
        have hwr1 : WriteRep inst.RecordKeyInst y1 := fun w2 h2 => by
          rw [hw'] at h2; cases h2; exact ⟨_, _, _, _, _, hp'⟩
        cases e
        case BufferFull =>
          question
          exact Or.inr (Or.inl ⟨by simp, hkeep w' seq' hw' hp'⟩)
        all_goals
          try simp only
          apply WP.spec_bind (fail12_spec hdit y1 _ hcap1 hwr1)
          rintro ⟨e1, y2⟩ ⟨k1, k2, -⟩
          question
          subst k1
          refine Or.inr (Or.inr ⟨k2, acc, f, seq, w, hs, hw, hp, ?_⟩)
          rcases hwhy with ⟨hb, -⟩ | ⟨-, hm⟩
          · cases hb
          · exact hm
    by_cases h0 : n = 0#usize
    · rw [ite_of_pos h0]
      have h0 : n.val = 0 := by rw [h0]; rfl
      rw [EncodeP.is_empty_ok, bind_ok]
      by_cases he : data.val = []
      · rw [decide_eq_true he, if_pos rfl]
        have k := hseal (fun h => by rw [he] at h; simp at h)
        rw [hw] at k; exact k
      · rw [decide_eq_false he, if_neg (by simp), WP.spec_ok]
        exact Or.inr (Or.inl ⟨rfl, hx.reframe rfl hcap hx.between.write (by rw [hs]; exact ⟨w, seq, hw, hp⟩)⟩)
    · rw [ite_of_neg h0]
      have h0 : n.val ≠ 0 := fun h => h0 (UScalar.val_eq_imp _ _ h)
      have k := hseal (fun _ => by omega)
      rw [hw] at k; exact k
  all_goals
    simp only [bind_ok, core.option.Option.is_none, Option.isNone_none, ite_true, WP.spec_ok]
    refine Or.inl ⟨by simp, by simp, hneg fun acc f h => ?_⟩
    rw [h] at hrep
    exact hrep.elim

/-- `Connection12::write` on a client whose handshake has finished: RFC 5246 section 6.2.3.3's
record of the application data under the client's keys of the flight's key block. Before the
handshake finishes, `Closed` and nothing changes; `BufferFull` leaves the client's keys; any other
error fails the connection. -/
theorem write12_spec {inst : provider.Provider P H K E D} {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    {alpn : Slice (Slice Std.U8)} {cfg : Config12 Pk} {o0 : Outs K} {l0 : List Sent12}
    {x : tls12.connection.Connection12 P H K E D} {c : Conn12} {rcv dlv : ByteArray}
    (hdit : DitHolds) (hx : Driven12 inst.RecordKeyInst Abs alpn cfg o0 l0 x c rcv dlv)
    (data : Slice Std.U8) :
    tls12.connection.Connection12.impl.write inst x data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          Driven12 inst.RecordKeyInst Abs alpn cfg (outs y.2) c.sent y.2 c rcv dlv ∧
          ∃ acc f seq r, c.session = .connected acc f ∧
            Tls.Spec.Tls12.protectRecord12 (Tls.Spec.Tls12.suiteAead acc.cipherSuite)
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientKey
              (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).clientIv seq
              (Tls.Spec.Tls12.explicitNonce (Tls.Spec.Tls12.flightKeys acc.cipherSuite f).nonceBase seq)
              .applicationData (bs (data.val.take n.val)) = some r ∧
            bs y.2.out.val = bs x.out.val ++ r
      | .Err e => (e = .Closed ∧ y.2 = x ∧ c.session.negotiating = true) ∨
          (e = .BufferFull ∧ Driven12 inst.RecordKeyInst Abs alpn cfg (outs y.2) c.sent y.2 c rcv dlv) ∨
          y.2.phase = .Failed e ⦄ := by
  refine WP.spec_mono (write12_seq_spec hdit hx data) fun y hy => ?_
  rcases y with ⟨r1, y2⟩
  cases r1 with
  | Ok n =>
    obtain ⟨k1, k2, k3, acc, f, seq, r, k4, k5, k6, -⟩ := hy
    exact ⟨k1, k2, k3, acc, f, seq, r, k4, k5, k6⟩
  | Err e =>
    rcases hy with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.1)

end

end TlsClient.Drv12P
