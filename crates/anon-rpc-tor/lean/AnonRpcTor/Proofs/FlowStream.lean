/-
`congestion::flow::StreamFlow`'s window side against `Spec.FlowWindow` and `Spec.FlowStream`
(tor-spec `flow-control.md`, "Legacy Stream-level flow control", and `congestion-control.md`):
under stream windows, sending takes a cell of the package window and a stream SENDME puts an
increment back; under XON/XOFF there is no stream window and a stream SENDME is refused.
-/
import AnonRpcTor.Spec.FlowStream
import AnonRpcTor.Proofs.FlowWindow
import AnonRpcTor.Proofs.FlowXon
import AnonRpcTor.Proofs.Relay
import AnonRpcTor.Proofs.OnionInnerParse

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowStream

set_option linter.unusedSimpArgs false

open AnonRpcTor.Spec AnonRpcTor.Spec.FlowWindow AnonRpcTor.Spec.FlowStream AnonRpcTor.Proofs
open AnonRpcTor.Proofs.FlowWindow (sendOf recvOf)
open AnonRpcTor.Proofs.OnionCertified (of_spec)
open AnonRpcTor.Proofs.OnionInnerParse (bind_eq_ok_iff')

/-- The stream uses XON/XOFF exactly when it has no stream window. -/
theorem uses_xon_xoff_spec (sf : congestion.flow.StreamFlow) :
    congestion.flow.StreamFlow.uses_xon_xoff sf =
      ok (match sf.mode with | .Window _ _ => false | .XonXoff _ => true) := by
  obtain ⟨mode, _, _⟩ := sf
  cases mode <;> rfl

/-- The package window, when there is one. -/
theorem send_window_cells_spec (sf : congestion.flow.StreamFlow) :
    congestion.flow.StreamFlow.send_window_cells sf ⦃ o =>
      o.map (·.val) = match sf.mode with
        | .Window s _ => some (sendOf s).cells
        | .XonXoff _ => none ⦄ := by
  unfold congestion.flow.StreamFlow.send_window_cells
  split <;> simp [congestion.fixed.SendWindow.impl.cells, sendOf, WP.spec_ok, *]

/-- A drain rate is wanted only under XON/XOFF, once an XOFF has gone out. -/
theorem drain_rate_wanted_spec (sf : congestion.flow.StreamFlow) :
    congestion.flow.StreamFlow.drain_rate_wanted sf =
      ok (match sf.mode with | .Window _ _ => false | .XonXoff st => st.drain_rate_wanted) := by
  obtain ⟨mode, _, _⟩ := sf
  cases mode with
  | Window => rfl
  | XonXoff st =>
    unfold congestion.flow.StreamFlow.drain_rate_wanted
    dsimp only
    cases st.drain_rate_wanted <;> rfl

/-- Data may be sent when the package window has a cell (`Send.take` succeeds), and always under
XON/XOFF, where the token bucket paces instead. -/
theorem can_send_data_spec (sf : congestion.flow.StreamFlow) :
    congestion.flow.StreamFlow.can_send_data sf =
      ok (match sf.mode with
        | .Window s _ => (sendOf s).take.isSome
        | .XonXoff _ => true) := by
  obtain ⟨mode, _, _⟩ := sf
  cases mode with
  | XonXoff => rfl
  | Window s rw =>
    simp only [congestion.flow.StreamFlow.can_send_data, congestion.fixed.SendWindow.impl.cells,
      bind_ok, ok.injEq, Send.take, sendOf]
    by_cases h : s.cells.val = 0
    · simp only [h, ↓reduceIte, Option.isSome_none, decide_eq_false_iff_not, gt_iff_lt, not_lt]
      scalar_tac
    · simp only [h, ↓reduceIte, Option.isSome_some, decide_eq_true_eq, gt_iff_lt]
      scalar_tac

/-- Sending a data cell: under stream windows it is `Send.take` (tor-spec §7.4), refused with
`SendWindowEmpty` and the stream unchanged when the window is empty; under XON/XOFF it adds the
payload to the bytes sent, saturating. -/
theorem data_sent_spec (sf : congestion.flow.StreamFlow) (payload : Std.U16) :
    congestion.flow.StreamFlow.data_sent sf payload ⦃ r sf' =>
      sf'.bucket = sf.bucket ∧ sf'.pending_rate_bytes_per_s = sf.pending_rate_bytes_per_s ∧
      match sf.mode with
      | .Window s rw =>
        match (sendOf s).take with
        | none => r = .Err .SendWindowEmpty ∧ sf' = sf
        | some t => r = .Ok () ∧ ∃ s', sf'.mode = .Window s' rw ∧ sendOf s' = t
      | .XonXoff st => r = .Ok () ∧ ∃ m', sf'.mode = .XonXoff { st with mitigation := m' } ∧
          m' = { st.mitigation with sent_bytes := m'.sent_bytes } ∧
          m'.sent_bytes.val = min U64.max (st.mitigation.sent_bytes.val + payload.val) ⦄ := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases mode with
  | Window s rw =>
    unfold congestion.flow.StreamFlow.data_sent
    simp only []
    step with FlowWindow.take_spec as ⟨r, s', hs⟩
    revert hs
    cases ht : (sendOf s).take with
    | none =>
      rintro ⟨rfl, rfl⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        congestion.flow.FlowError.Insts.CoreConvertFromWindowError.from, WP.spec_ok]
    | some t =>
      rintro ⟨rfl, hs'⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, hs']
  | XonXoff st =>
    unfold congestion.flow.StreamFlow.data_sent
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨rfl, rfl, rfl, _, rfl, rfl, ?_⟩
    simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
    have e : UScalar.max UScalarTy.U64 = U64.max := by simp [U64.max]
    rw [e]
    have hc : (core.convert.num.FromU64U16.from payload).bv.toNat = payload.val :=
      core.convert.num.FromU64U16.from_val_eq payload
    rw [hc]
    apply Nat.mod_eq_of_lt
    have h2 : U64.max < 2 ^ UScalarTy.U64.numBits := by rw [U64.max_eq]; simp
    have := Nat.min_le_left U64.max (st.mitigation.sent_bytes.bv.toNat + payload.val)
    omega

/-- Receiving a data cell: under stream windows it is `Recv.received` (tor-spec §7.4), for a
window with a cell still to count; under XON/XOFF nothing is counted and no SENDME is due. -/
theorem data_received_spec (sf : congestion.flow.StreamFlow)
    (h : ∀ s rw, sf.mode = .Window s rw → 0 < rw.cells_until_sendme.val) :
    congestion.flow.StreamFlow.data_received sf ⦃ b sf' =>
      sf'.bucket = sf.bucket ∧ sf'.pending_rate_bytes_per_s = sf.pending_rate_bytes_per_s ∧
      match sf.mode with
      | .Window s rw => ∃ rw', sf'.mode = .Window s rw' ∧ (b, recvOf rw') = (recvOf rw).received
      | .XonXoff _ => b = false ∧ sf' = sf ⦄ := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases mode with
  | Window s rw =>
    unfold congestion.flow.StreamFlow.data_received
    simp only []
    step with FlowWindow.recv_data_received_spec rw (h s rw rfl) as ⟨b, rw', hb⟩
    simp [WP.spec_ok, hb]
  | XonXoff st => simp [congestion.flow.StreamFlow.data_received, WP.spec_ok]

theorem tag_lens_contains (d : Slice Std.U8) :
    core.slice.Slice.contains core.cmp.PartialEqUsize
      (Std.Array.to_slice congestion.flow.SENDME_TAG_LENS) (Slice.len d) =
      ok (tagLens.contains d.val.length) := by
  unfold core.slice.Slice.contains congestion.flow.SENDME_TAG_LENS
  simp [Std.Array.to_slice, Std.Array.make, List.anyM, tagLens, core.cmp.PartialEqUsize,
    core.cmp.impls.PartialEqUsize.eq, Slice.len, Slice.length]
  have hl : d.val.length ≤ Usize.max := d.property
  have e16 : (Usize.ofNatCore d.val.length (by scalar_tac) = 16#usize) ↔ d.val.length = 16 := by
    constructor
    · intro h; have := congrArg UScalar.val h; rw [Usize.ofNatCore_val_eq] at this; simpa using this
    · intro h; apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]; simpa using h
  have e20 : (Usize.ofNatCore d.val.length (by scalar_tac) = 20#usize) ↔ d.val.length = 20 := by
    constructor
    · intro h; have := congrArg UScalar.val h; rw [Usize.ofNatCore_val_eq] at this; simpa using this
    · intro h; apply UScalar.eq_of_val_eq; rw [Usize.ofNatCore_val_eq]; simpa using h
  by_cases h16 : d.val.length = 16
  · rw [if_pos (e16.mpr h16)]; simp [h16]; rfl
  · rw [if_neg (fun h => h16 (e16.mp h))]
    by_cases h20 : d.val.length = 20
    · rw [decide_eq_true (e20.mpr h20)]; simp [h20]; rfl
    · rw [decide_eq_false (fun h => h20 (e20.mp h))]; simp [h16, h20]; rfl

/-- A stream SENDME (tor-spec §7.4, Arti's body check `bodyOk`): refused under XON/XOFF, where
edges use no stream windows; a body `bodyOk` refuses is `MalformedSendme`; otherwise it is
`Send.put`, refused with `UnexpectedSendme` when it would raise the window over its start. A
refused SENDME leaves the stream unchanged. `hmax` is `put_spec`'s: the stream window's maximum is
500. -/
theorem sendme_received_spec (sf : congestion.flow.StreamFlow) (data : Slice Std.U8)
    (hmax : ∀ s rw, sf.mode = .Window s rw → s.cells_max.val < U16.max) :
    congestion.flow.StreamFlow.sendme_received sf data ⦃ r sf' =>
      match sf.mode with
      | .XonXoff _ => r = .Err .SendmeUnderCongestionControl ∧ sf' = sf
      | .Window s rw =>
        if bodyOk (parseSendme (nats data.val)) then
          match (sendOf s).put with
          | none => r = .Err .UnexpectedSendme ∧ sf' = sf
          | some t => r = .Ok () ∧ sf'.bucket = sf.bucket ∧
              sf'.pending_rate_bytes_per_s = sf.pending_rate_bytes_per_s ∧
              ∃ s', sf'.mode = .Window s' rw ∧ sendOf s' = t
        else r = .Err .MalformedSendme ∧ sf' = sf ⦄ := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases mode with
  | XonXoff st => simp [congestion.flow.StreamFlow.sendme_received, WP.spec_ok]
  | Window s rw =>
    have hm := hmax s rw rfl
    unfold congestion.flow.StreamFlow.sendme_received
    simp only []
    step with Proofs.parse_sendme_spec as ⟨r, hr⟩
    cases r with
    | Err e =>
      have hb : bodyOk (parseSendme (nats data.val)) = false := by
        cases e <;> simp [sendmeView] at hr <;> rw [← hr] <;> rfl
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        congestion.flow.StreamFlow.sendme_received.closure.Insts.CoreOpsFunctionFnOnceTupleRelayErrorFlowError.call_once,
        hb, WP.spec_ok]
    | Ok o =>
      cases o with
      | none =>
        have hb : bodyOk (parseSendme (nats data.val)) = true := by
          simp [sendmeView] at hr; rw [← hr]; rfl
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.option.Option.is_some_and, Bool.false_eq_true, ↓reduceIte, hb, if_true]
        step with FlowWindow.put_spec s hm as ⟨r2, s', hp⟩
        revert hp
        cases (sendOf s).put with
        | none =>
          rintro ⟨rfl, rfl⟩
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            congestion.flow.FlowError.Insts.CoreConvertFromWindowError.from, WP.spec_ok]
        | some t =>
          rintro ⟨rfl, hs'⟩
          simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, hs']
      | some d =>
        have hp : parseSendme (nats data.val) = .v1 (nats d.val) := by
          simp [sendmeView] at hr; exact hr.symm
        have hb : bodyOk (parseSendme (nats data.val)) = tagLens.contains d.val.length := by
          rw [hp]; simp [bodyOk, nats]
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.option.Option.is_some_and,
          congestion.flow.StreamFlow.sendme_received.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8Bool.call_once,
          lift, tag_lens_contains, hb]
        cases hc : tagLens.contains d.val.length
        · simp [WP.spec_ok]
        · simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_true,
            decide_not, not_true_eq_false, decide_false]
          step with FlowWindow.put_spec s hm as ⟨r2, s', hp⟩
          revert hp
          cases (sendOf s).put with
          | none =>
            rintro ⟨rfl, rfl⟩
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              congestion.flow.FlowError.Insts.CoreConvertFromWindowError.from, WP.spec_ok]
          | some t =>
            rintro ⟨rfl, hs'⟩
            simp [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok, hs']

/-! ## The windows' invariant

`StreamFlow`'s fields, and `SendWindow`'s and `RecvWindow`'s, are private to their modules, so a
stream's windows are the ones `StreamFlow::new` makes (`SendWindow::stream`,
`RecvWindow::stream`), changed only by the methods below. `Inv` holds of those windows and every
method keeps it, so `data_received_spec`'s and `sendme_received_spec`'s premises hold of every
stream a caller can have: `RecvWindow::data_received`'s assertion never fails, and `put` never
saturates. -/

/-- A stream window's maximum is below `u16::MAX`, and the receive window has a cell to count
and a positive increment. -/
def Inv : congestion.flow.Mode → Prop
  | .Window s rw => s.cells_max.val < U16.max ∧ 0 < rw.cells_until_sendme.val ∧
      0 < rw.increment_cells.val
  | .XonXoff _ => True

/-- The windows `StreamFlow::new` makes. -/
example : Inv (.Window ⟨500#u16, 50#u16, 500#u16⟩ ⟨50#u16, 50#u16, 500#u16⟩) := by
  refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem new_inv (c : congestion.CongestionControl) (p : congestion.params.CircuitParams)
    (now : Std.U64) (sf : congestion.flow.StreamFlow)
    (h : congestion.flow.StreamFlow.new c p now = ok sf) : Inv sf.mode := by
  unfold congestion.flow.StreamFlow.new at h
  simp only [bind_tc_eq, bind_eq_ok_iff'] at h
  obtain ⟨_, _, m, h, _, _, h'⟩ := h
  simp only [ok.injEq] at h'
  subst h'
  split at h
  · simp only [congestion.fixed.SendWindow.stream, congestion.fixed.RecvWindow.stream, bind_tc_eq,
      bind_ok, ok.injEq] at h
    subst h
    simp only [Inv, congestion.params.STREAM_WINDOW_CELLS_MAX,
      congestion.params.STREAM_WINDOW_INCREMENT_CELLS]
    refine ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
  · repeat' okpeel
    all_goals subst_vars
    all_goals exact trivial

theorem admit_inv (sf sf' : congestion.flow.StreamFlow) (now w : Std.U64) (a : congestion.bucket.Admission)
    (h : congestion.flow.StreamFlow.admit sf now w = ok (a, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  unfold congestion.flow.StreamFlow.admit at h
  simp only [core.option.Option.take] at h
  repeat' okpeel
  all_goals subst_vars
  all_goals exact hi

theorem data_sent_inv (sf sf' : congestion.flow.StreamFlow) (pl : Std.U16) (r)
    (h : congestion.flow.StreamFlow.data_sent sf pl = ok (r, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  have hs := of_spec (data_sent_spec sf pl) h
  obtain ⟨mode, bk, pd⟩ := sf
  obtain ⟨_, _, hs⟩ := hs
  cases mode with
  | XonXoff st => obtain ⟨_, m', hm, _⟩ := hs; rw [hm]; trivial
  | Window s rw =>
    simp only at hs hi
    cases ht : (sendOf s).take with
    | none => rw [ht] at hs; obtain ⟨_, rfl⟩ := hs; exact hi
    | some t =>
      rw [ht] at hs
      obtain ⟨_, s', hm, hs'⟩ := hs
      rw [hm]
      have : s'.cells_max.val = s.cells_max.val := by
        simp only [Spec.FlowWindow.Send.take] at ht
        split at ht
        · cases ht
        · cases ht; have e := congrArg Spec.FlowWindow.Send.max hs'; simpa [sendOf] using e
      exact ⟨this ▸ hi.1, hi.2⟩

theorem data_received_inv (sf sf' : congestion.flow.StreamFlow) (b : Bool)
    (h : congestion.flow.StreamFlow.data_received sf = ok (b, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  have hp : ∀ s rw, sf.mode = .Window s rw → 0 < rw.cells_until_sendme.val := by
    intro s rw e; rw [e] at hi; exact hi.2.1
  have hs := of_spec (data_received_spec sf hp) h
  obtain ⟨mode, bk, pd⟩ := sf
  obtain ⟨_, _, hs⟩ := hs
  cases mode with
  | XonXoff st => obtain ⟨_, rfl⟩ := hs; trivial
  | Window s rw =>
    obtain ⟨h1, h2, h3⟩ := hi
    obtain ⟨rw', hm, hr⟩ := hs
    rw [hm]
    simp only [Spec.FlowWindow.Recv.received] at hr
    by_cases hc : 1 < (recvOf rw).untilSendme
    · rw [if_pos hc] at hr
      simp only [recvOf, Prod.mk.injEq, Spec.FlowWindow.Recv.mk.injEq] at hr hc
      exact ⟨h1, by omega, by omega⟩
    · rw [if_neg hc] at hr
      simp only [recvOf, Prod.mk.injEq, Spec.FlowWindow.Recv.mk.injEq] at hr hc
      exact ⟨h1, by omega, by omega⟩

theorem sendme_received_inv (sf sf' : congestion.flow.StreamFlow) (data : Slice Std.U8) (r)
    (h : congestion.flow.StreamFlow.sendme_received sf data = ok (r, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  have hp : ∀ s rw, sf.mode = .Window s rw → s.cells_max.val < U16.max := by
    intro s rw e; rw [e] at hi; exact hi.1
  have hs := of_spec (sendme_received_spec sf data hp) h
  obtain ⟨mode, bk, pd⟩ := sf
  cases mode with
  | XonXoff st => obtain ⟨_, rfl⟩ := hs; trivial
  | Window s rw =>
    simp only at hs hi
    split at hs
    · cases ht : (sendOf s).put with
      | none => rw [ht] at hs; obtain ⟨_, rfl⟩ := hs; exact hi
      | some t =>
        rw [ht] at hs
        obtain ⟨_, _, _, s', hm, hs'⟩ := hs
        rw [hm]
        have : s'.cells_max.val = s.cells_max.val := by
          simp only [Spec.FlowWindow.Send.put] at ht
          split at ht
          · cases ht
          · cases ht; have e := congrArg Spec.FlowWindow.Send.max hs'; simpa [sendOf] using e
        exact ⟨this ▸ hi.1, hi.2⟩
    · obtain ⟨_, rfl⟩ := hs; exact hi

theorem xon_received_inv (sf sf' : congestion.flow.StreamFlow) (data : Slice Std.U8) (r)
    (h : congestion.flow.StreamFlow.xon_received sf data = ok (r, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  unfold congestion.flow.StreamFlow.xon_received at h
  repeat' okpeel
  all_goals subst_vars
  all_goals first | exact hi | exact trivial

theorem xoff_received_inv (sf sf' : congestion.flow.StreamFlow) (data : Slice Std.U8) (r)
    (h : congestion.flow.StreamFlow.xoff_received sf data = ok (r, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  unfold congestion.flow.StreamFlow.xoff_received at h
  repeat' okpeel
  all_goals subst_vars
  all_goals first | exact hi | exact trivial

theorem maybe_xoff_inv (sf sf' : congestion.flow.StreamFlow) (bb : Std.U64) (r)
    (h : congestion.flow.StreamFlow.maybe_xoff sf bb = ok (r, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  unfold congestion.flow.StreamFlow.maybe_xoff at h
  repeat' okpeel
  all_goals subst_vars
  all_goals first | exact hi | exact trivial

theorem drain_kilobytes_inv (sf sf' : congestion.flow.StreamFlow) (kb : Std.U32) (bb : Std.U64) (r)
    (h : congestion.flow.StreamFlow.drain_kilobytes sf kb bb = ok (r, sf')) (hi : Inv sf.mode) :
    Inv sf'.mode := by
  unfold congestion.flow.StreamFlow.drain_kilobytes at h
  repeat' okpeel
  all_goals subst_vars
  all_goals first | exact hi | exact trivial

/-- `data_received_spec` for every stream a caller can have. -/
theorem data_received_reach (sf : congestion.flow.StreamFlow) (hi : Inv sf.mode) :
    congestion.flow.StreamFlow.data_received sf ⦃ b sf' =>
      sf'.bucket = sf.bucket ∧ sf'.pending_rate_bytes_per_s = sf.pending_rate_bytes_per_s ∧
      match sf.mode with
      | .Window s rw => ∃ rw', sf'.mode = .Window s rw' ∧ (b, recvOf rw') = (recvOf rw).received
      | .XonXoff _ => b = false ∧ sf' = sf ⦄ :=
  data_received_spec sf (fun s rw e => by rw [e] at hi; exact hi.2.1)

end AnonRpcTor.Proofs.FlowStream
