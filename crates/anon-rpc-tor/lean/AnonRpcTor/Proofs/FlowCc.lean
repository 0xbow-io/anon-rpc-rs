/-
`congestion::CongestionControl` (`src/congestion/mod.rs`): the invariant its public methods keep,
that the cells in flight cover the SENDMEs still expected (prop 324 §3: every SENDME
acknowledges `cc_sendme_inc` cells, and the client asks for one SENDME per `cc_sendme_inc` cells
it sends), which discharges `Vegas::sendme_received`'s assert (`vegas.rs:130`), and the window
update a SENDME makes under it, with no premise left on the SENDME.
-/
import AnonRpcTor.Proofs.FlowVegas
import AnonRpcTor.Proofs.FlowWindow
import AnonRpcTor.Proofs.Relay

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowCc

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open AnonRpcTor.Spec.FlowVegas AnonRpcTor.Proofs.FlowVegas

/-! `Rtt::update` never fails on a window whose `cc_sendme_inc` and `cc_cwnd_inc_rate` are
positive: its sums fit a `u128`. -/

theorem ewma_n_spec (r : congestion.rtt.Rtt) (ss : Bool) (c : congestion.window.Cwnd)
    (hi : CwndInv c) :
    congestion.rtt.Rtt.ewma_n r ss c ⦃ n => 2 ≤ n.val ∧ n.val < 2 ^ 32 ⦄ := by
  unfold congestion.rtt.Rtt.ewma_n
  have h1 := r.params.ewma_ss_max.hBounds
  have h2 := r.params.ewma_cwnd_pct.hBounds
  have h3 := r.params.ewma_max.hBounds
  cases ss
  · simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
    step with update_rate_spec c false hi.2 hi.1 as ⟨i, hi'⟩
    have hb := i.hBounds
    have hm := mul_small i.val r.params.ewma_cwnd_pct.val (by scalar_tac) (by scalar_tac)
    step*
    all_goals simp_all [core.convert.num.FromU64U32.from_val_eq, congestion.rtt.PERCENT,
      congestion.rtt.EWMA_N_MIN, core.cmp.impls.OrdU64.max_val, core.cmp.impls.OrdU64.min_val]
    all_goals scalar_tac
  · simp only [ite_true, bind_ok, WP.spec_ok]
    simp [core.convert.num.FromU64U32.from_val_eq, congestion.rtt.EWMA_N_MIN,
      core.cmp.impls.OrdU64.max_val]
    scalar_tac

@[simp] theorem sat_sub128_val (x y : Std.U128) :
    (core.num.U128.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U128.saturating_sub, UScalar.saturating_sub]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

@[step] theorem scaled_ok (x : Std.U64) : congestion.rtt.scaled x ⦃ y => y.val = x.val * 5000 ⦄ := by
  unfold congestion.rtt.scaled
  simp only [lift, bind_ok]
  have := x.hBounds
  step*
  simp_all [core.convert.num.FromU128U64.from_val_eq, congestion.rtt.DELTA_DISCREPANCY_RATIO_MAX]

@[step] theorem clock_stalled_ok (r : congestion.rtt.Rtt) (raw : Std.U64) (ss : Bool) :
    congestion.rtt.Rtt.is_clock_stalled r raw ss ⦃ _ => True ⦄ := by
  unfold congestion.rtt.Rtt.is_clock_stalled
  simp only [lift, bind_ok]
  split
  · simp
  · cases hu : r.us_ewma
    · simp [core.option.Option.filter]
    · cases ss
      · simp only [core.option.Option.filter, bind_ok,
          congestion.rtt.Rtt.is_clock_stalled.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once]
        step*
      · simp [core.option.Option.filter,
          congestion.rtt.Rtt.is_clock_stalled.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once]

@[step] theorem opt_max_ok (a : Option Std.U64) (x : Std.U64) :
    core.cmp.Ord.max.trait_default (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdU64) a (some x) ⦃ _ => True ⦄ := by
  cases a
  · simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
      core.cmp.PartialOrd.lt_body, core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp]
  · simp only [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
      core.option.Option.Insts.CoreCmpOrd, core.option.Option.Insts.CoreCmpPartialOrdOption,
      core.cmp.PartialOrd.lt_body, core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp]
    simp [core.cmp.PartialOrdU64, core.cmp.PartialOrd.lt_body]
    split <;> simp

theorem rtt_update_ok (r : congestion.rtt.Rtt) (s n : Std.U64) (ss : Bool)
    (c : congestion.window.Cwnd) (hi : CwndInv c) :
    congestion.rtt.Rtt.update r s n ss c ⦃ _ => True ⦄ := by
  unfold congestion.rtt.Rtt.update
  simp only [lift, bind_ok]
  step with clock_stalled_ok as ⟨b, r1⟩
  split
  · simp
  step with opt_max_ok as ⟨o⟩
  step with ewma_n_spec _ ss c hi as ⟨k, hk1, hk2⟩
  have hb1 := (core.num.U64.saturating_sub n s).hBounds
  have hp := r1.params.reset_pct.hBounds
  apply WP.spec_bind (Pₘ := fun _ => True)
  · split
    · simp
    · rename_i prev _
      have : prev.val < 2 ^ 64 := by scalar_tac
      have hm : (k.val - 1) * prev.val < 2 ^ 96 := by
        have := Nat.mul_lt_mul'' (show k.val - 1 < 2 ^ 32 by omega) (show prev.val < 2 ^ 64 by omega)
        omega
      step*
      all_goals simp_all [core.convert.num.FromU128U64.from_val_eq]
      all_goals try scalar_tac
      simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar]
      split <;> simp
  · intro e _
    split
    · simp
    · rename_i um _
      simp only [congestion.window.Cwnd.get, congestion.window.Cwnd.cells_min, bind_ok, lift]
      split
      · split
        · split <;> simp
        · have h1 : (core.cmp.impls.OrdU64.max e um).val < 2 ^ 64 := by scalar_tac
          have h2 : (core.cmp.impls.OrdU64.min e um).val < 2 ^ 64 := by scalar_tac
          have hp' : r1.params.reset_pct.val < 2 ^ 32 := by scalar_tac
          have hm1 : r1.params.reset_pct.val * (core.cmp.impls.OrdU64.max e um).val < 2 ^ 96 := by
            have := Nat.mul_lt_mul'' hp' h1; omega
          have hm2 : (100 - r1.params.reset_pct.val) * (core.cmp.impls.OrdU64.min e um).val < 2 ^ 96 := by
            have := Nat.mul_lt_mul'' (show 100 - r1.params.reset_pct.val < 2 ^ 32 by omega) h2; omega
          step*
          all_goals simp_all [core.convert.num.FromU128U64.from_val_eq,
            core.convert.num.FromU128U32.from_val_eq, congestion.rtt.PERCENT]
          all_goals try scalar_tac
          simp [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar]
          split <;> simp
      · split <;> simp

/-! The window update keeps the cells in flight and the window's parameters; the SENDME's
acknowledgement then takes `cc_sendme_inc` cells from flight (prop 324 §3). -/

theorem slowStartStep_inflight (v : Vegas) (q : Nat) : (v.slowStartStep q).inflight = v.inflight := by
  unfold Vegas.slowStartStep; dsimp only; split_ifs <;> rfl

theorem steadyStep_inflight (v : Vegas) (q : Nat) : (v.steadyStep q).inflight = v.inflight := by
  unfold Vegas.steadyStep; split_ifs <;> rfl

theorem update_inflight (v : Vegas) : v.update.inflight = v.inflight ∧
    v.update.cwnd.params = v.cwnd.params := by
  have hm : v.markFull.inflight = v.inflight ∧ v.markFull.cwnd.params = v.cwnd.params :=
    ⟨rfl, evalFullness_params _ _ _ _⟩
  unfold Vegas.update
  dsimp only
  refine ⟨?_, ?_⟩
  · show (Vegas.resetCounters _).inflight = _
    unfold Vegas.resetCounters; dsimp only
    split_ifs <;> simp only [slowStartStep_inflight, steadyStep_inflight, hm.1]
  · rw [resetCounters_params]
    split_ifs <;> simp only [slowStartStep_params, steadyStep_params, hm.2]

theorem sendmeReceived_inflight (v : Vegas) (rtt : RttView) (sig : Signals) (st : Bool) :
    (v.sendmeReceived rtt sig st).inflight = v.inflight - v.cwnd.params.sendmeInc ∧
    (v.sendmeReceived rtt sig st).cwnd.params = v.cwnd.params := by
  unfold Vegas.sendmeReceived
  dsimp only
  split_ifs
  · exact ⟨rfl, rfl⟩
  · have := update_inflight (({ v with untilUpdate := v.untilUpdate - 1, perCwnd := v.perCwnd - 1 }.updateBdp
      rtt sig).noteChannel rtt sig)
    simp only [Vegas.releaseAcked, this.1, this.2]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! The invariant -/

/-- What `CongestionControl` keeps between calls. Under Vegas the window's own invariant holds,
and the cells in flight cover the SENDMEs still expected, `cc_sendme_inc` cells each (prop 324
§3); `assert_inflight_covers_expected` checks the second after every call. -/
def CcInv (cc : congestion.CongestionControl) : Prop :=
  match cc.window with
  | .Fixed _ => True
  | .Vegas v _ => CwndInv v.cwnd ∧
      cc.expected.pending.val.length * v.cwnd.params.sendme_inc_cells.val ≤ v.inflight_cells.val

@[step] theorem assert_ok (cc : congestion.CongestionControl) (h : CcInv cc) :
    congestion.CongestionControl.assert_inflight_covers_expected cc ⦃ _ => True ⦄ := by
  unfold congestion.CongestionControl.assert_inflight_covers_expected
  unfold CcInv at h
  split
  · simp
  · rename_i v rt hw
    rw [hw] at h
    obtain ⟨-, hc⟩ := h
    have hf := v.inflight_cells.hBounds
    have hl : cc.expected.pending.val.length * v.cwnd.params.sendme_inc_cells.val < 2 ^ 32 := by
      scalar_tac
    simp only [congestion.sendme.ExpectedSendmes.len, alloc.collections.vec_deque.VecDeque.len,
      congestion.vegas.Vegas.impl.cwnd, congestion.vegas.Vegas.impl.inflight_cells,
      congestion.window.Cwnd.sendme_inc_cells, lift, bind_ok]
    step*
    all_goals simp_all [core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU32U8.from_val_eq]
    all_goals try scalar_tac

/-- A sent cell keeps the cover: it adds a cell to flight, and asks for one more SENDME only when
the cells in flight reach the next multiple of `cc_sendme_inc`. -/
theorem cover_sent (L m x : Nat) (hm : 0 < m) (hm' : m < 256) (hL : L < 16384) (hx : x ≤ u32Max)
    (h : L * m ≤ x) :
    (satAdd x 1 % m = 0 → (L + 1) * m ≤ satAdd x 1) ∧ L * m ≤ satAdd x 1 := by
  simp only [satAdd, narrow]
  by_cases hx1 : x + 1 ≤ u32Max
  · rw [Nat.min_eq_left hx1]
    refine ⟨fun hd => ?_, by omega⟩
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hd
    have hlt : L * m < q * m := by rw [Nat.mul_comm q]; omega
    have := Nat.lt_of_mul_lt_mul_right hlt
    rw [hq, Nat.mul_comm m q]
    exact Nat.mul_le_mul_right m this
  · rw [Nat.min_eq_right (by omega)]
    refine ⟨fun _ => ?_, by omega⟩
    have := Nat.mul_le_mul (show L + 1 ≤ 16384 by omega) (show m ≤ 255 by omega)
    unfold u32Max at *; omega

theorem is_full_eq (q : congestion.sendme.ExpectedSendmes) :
    congestion.sendme.ExpectedSendmes.is_full q = ok (decide (16384 ≤ q.pending.val.length)) := by
  unfold congestion.sendme.ExpectedSendmes.is_full
  simp only [alloc.collections.vec_deque.VecDeque.len, bind_ok, congestion.sendme.EXPECTED_SENDMES_MAX]
  congr 1

theorem tagsOf_length (q : congestion.sendme.ExpectedSendmes) :
    (FlowWindow.tagsOf q).length = q.pending.val.length := by
  simp [FlowWindow.tagsOf]

theorem expected_new_spec : congestion.sendme.ExpectedSendmes.new ⦃ q => q.pending.val = [] ⦄ := by
  unfold congestion.sendme.ExpectedSendmes.new congestion.sendme.ExpectedSendmes.Insts.CoreDefaultDefault.default
  apply WP.spec_bind (Pₘ := fun vd => vd.val = [])
  · exact (WP.spec_ok _).mpr rfl
  · intro vd hvd
    exact (WP.spec_ok _).mpr hvd

/-- `CongestionControl::new` establishes `CcInv`: a Vegas window starts with no cell in flight and
no SENDME expected, and `Cwnd::new` asserts its own invariant. -/
theorem new_inv (p : congestion.params.CircuitParams) (cc : congestion.CongestionControl)
    (h : congestion.CongestionControl.new p = ok cc) : CcInv cc := by
  unfold congestion.CongestionControl.new at h
  simp only [congestion.vegas.Vegas.new, congestion.params.CircuitParams.impl.algorithm, bind_ok,
    congestion.fixed.FixedWindow.new, congestion.params.CircuitParams.impl.circuit_window_start_cells,
    congestion.fixed.SendWindow.circuit, congestion.fixed.RecvWindow.circuit, congestion.rtt.Rtt.new,
    congestion.params.CircuitParams.impl.rtt] at h
  obtain ⟨q, hq, hq0⟩ := ok_of_spec expected_new_spec
  rw [hq] at h
  split at h
  · simp at h
    subst h; trivial
  · simp only [congestion.window.Cwnd.new, congestion.params.CircuitParams.impl.cwnd, bind_ok] at h
    unfold massert at h
    split at h
    · split at h
      · simp only [bind_ok, congestion.window.Cwnd.sendme_inc_cells, ite_true] at h
        simp [congestion.window.Cwnd.update_rate] at h
        subst h
        refine ⟨⟨?_, ?_⟩, by simp [hq0]⟩ <;> scalar_tac
      · simp at h
    · simp at h

/-- `CongestionControl::data_sent` keeps `CcInv`, and never fails under it. -/
theorem data_sent_inv (cc : congestion.CongestionControl) (tag : crypt.SendmeTag) (now : Std.U64)
    (h : CcInv cc) :
    congestion.CongestionControl.data_sent cc tag now ⦃ _ cc' => CcInv cc' ⦄ := by
  unfold congestion.CongestionControl.data_sent
  rw [is_full_eq, bind_ok]
  split
  · simpa using h
  · rename_i hnf
    have hlen : cc.expected.pending.val.length < 16384 := by simpa using hnf
    split
    · rename_i f hw
      step with FlowWindow.data_sent_spec as ⟨r, f1, _⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      cases r with
      | Ok val =>
        simp only [bind_ok]
        apply WP.spec_bind (Pₘ := fun _ => True)
        · split
          · exact WP.spec_mono (FlowWindow.record_spec _ _ _ (by simpa [Spec.FlowWindow.tagsMax] using hlen))
              (fun _ _ => trivial)
          · simp
        · intro es _
          simp [congestion.CongestionControl.assert_inflight_covers_expected, CcInv]
      | Err e =>
        cases e <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, CcInv,
          congestion.CcError.Insts.CoreConvertFromWindowError.from]
    · rename_i v rt hw
      unfold CcInv at h
      rw [hw] at h
      obtain ⟨hi, hc⟩ := h
      simp only [congestion.vegas.Vegas.data_sent, lift, bind_ok]
      rw [is_next_cell_sendme_spec, bind_ok]
      have hinc := hi.1
      have hinc' : v.cwnd.params.sendme_inc_cells.val < 256 := by scalar_tac
      have hx : v.inflight_cells.val ≤ u32Max := by simp [u32Max]; scalar_tac
      have hcov := cover_sent _ _ _ hinc hinc' hlen hx hc
      have hnx : (vegasOf { v with inflight_cells := core.num.U32.saturating_add v.inflight_cells 1#u32 }).nextIsSendme =
          (satAdd v.inflight_cells.val 1 % v.cwnd.params.sendme_inc_cells.val == 0) := by
        simp [vegasOf, Vegas.nextIsSendme, cwndOf, paramsOf]
      rw [hnx]
      apply WP.spec_bind (Pₘ := fun es => es.pending.val.length * v.cwnd.params.sendme_inc_cells.val ≤
          satAdd v.inflight_cells.val 1)
      · split
        · rename_i hd
          refine WP.spec_mono (FlowWindow.record_spec _ _ _ (by simpa [Spec.FlowWindow.tagsMax] using hlen)) ?_
          intro es hes
          have := congrArg List.length hes
          simp only [tagsOf_length, List.length_append, List.length_singleton] at this
          rw [this]
          exact hcov.1 (by simpa using hd)
        · simpa using hcov.2
      · intro es hes
        have hinv : CcInv ⟨.Vegas { v with inflight_cells := core.num.U32.saturating_add v.inflight_cells 1#u32 } rt, es⟩ := by
          refine ⟨hi, ?_⟩
          simpa using hes
        step with assert_ok _ hinv
        simpa using hinv

theorem fixed_sendme_ok (f : congestion.fixed.FixedWindow) :
    congestion.fixed.FixedWindow.sendme_received f ⦃ _ => True ⦄ := by
  simp [congestion.fixed.FixedWindow.sendme_received, congestion.fixed.SendWindow.put, lift]
  split <;> simp

/-- `CongestionControl::sendme_received` keeps `CcInv` and never fails under it. Under Vegas, a
SENDME it accepts is a version 1 SENDME (prop 289 §4) whose tag is the oldest expected one, which
it drops; the RTT estimator then takes the time that tag's cell was sent, and the window update is
`Vegas.sendmeReceived` (prop 324 §2.1.1, §3.1, §3.3) on the estimator's new state, with no
premise: the cells in flight cover the expected SENDMEs, so the assert at `vegas.rs:130` holds. -/
theorem sendme_received_inv (cc : congestion.CongestionControl) (data : Slice Std.U8)
    (sg : congestion.vegas.Signals) (now : Std.U64) (h : CcInv cc) :
    congestion.CongestionControl.sendme_received cc data sg now ⦃ r cc' => CcInv cc' ∧
      ∀ v rt, cc.window = .Vegas v rt → r = .Ok () →
        ∃ tag us st rt' v', Spec.parseSendme (nats data.val) = .v1 tag ∧
          Spec.FlowWindow.validate (FlowWindow.tagsOf cc.expected) tag =
            .ok (us.val, FlowWindow.tagsOf cc'.expected) ∧
          congestion.rtt.Rtt.update rt us now v.in_slow_start v.cwnd = ok (st, rt') ∧
          cc'.window = .Vegas v' rt' ∧
          vegasOf v' = (vegasOf v).sendmeReceived (rttOf rt') (sigOf sg) (stallOf st) ⦄ := by
  unfold congestion.CongestionControl.sendme_received
  step with parse_sendme_spec as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      congestion.CongestionControl.sendme_received.closure.Insts.CoreOpsFunctionFnOnceTupleRelayErrorCcError.call_once, h]
  | Ok o =>
    cases o with
    | none =>
      simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, h]
    | some d =>
      have hp : Spec.parseSendme (nats data.val) = .v1 (nats d.val) := by
        simp [sendmeView] at hr; exact hr.symm
      simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
        core.option.Option.ok_or, bind_ok]
      step with FlowWindow.validate_spec as ⟨r3, es, hv⟩
      revert hv
      cases hval : Spec.FlowWindow.validate (FlowWindow.tagsOf cc.expected) (d.val.map (·.val)) with
      | error e =>
        cases e
        all_goals
          rintro ⟨rfl, rfl⟩
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            congestion.CcError.Insts.CoreConvertFromSendmeError.from, h]
      | ok p =>
        obtain ⟨us, rest⟩ := p
        rintro ⟨⟨u, rfl, hu⟩, hes⟩
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hlen : (FlowWindow.tagsOf cc.expected).length = rest.length + 1 := by
          unfold Spec.FlowWindow.validate at hval
          split at hval
          · simp at hval
          · split at hval
            · simp at hval; rename_i hh _; rw [hh, ← hval.2]; simp
            · simp at hval
        rw [tagsOf_length] at hlen
        have hlen' : es.pending.val.length = rest.length := by rw [← tagsOf_length, hes]
        split
        · rename_i f hw
          step with fixed_sendme_ok as ⟨r4, f1⟩
          cases r4 with
          | Ok _ => simp [congestion.CongestionControl.assert_inflight_covers_expected, CcInv, hw]
          | Err e =>
            cases e <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              congestion.CcError.Insts.CoreConvertFromWindowError.from, CcInv, hw]
        · rename_i v rt hw
          have h' := h
          unfold CcInv at h'
          rw [hw] at h'
          obtain ⟨hi, hc⟩ := h'
          simp only [congestion.vegas.Vegas.impl.in_slow_start, congestion.vegas.Vegas.impl.cwnd, bind_ok]
          obtain ⟨⟨st, rt1⟩, hrt, -⟩ := ok_of_spec (rtt_update_ok rt u now v.in_slow_start v.cwnd hi)
          rw [hrt, bind_ok]
          have hack : v.cwnd.params.sendme_inc_cells.val ≤ v.inflight_cells.val := by
            have := Nat.mul_le_mul_right v.cwnd.params.sendme_inc_cells.val (show 1 ≤ cc.expected.pending.val.length by omega)
            omega
          step with sendme_received_spec v rt1 sg st hi (fun _ _ _ => hack) as ⟨v1, hv1⟩
          have hsr := sendmeReceived_inflight (vegasOf v) (rttOf rt1) (sigOf sg) (stallOf st)
          rw [← hv1] at hsr
          have hi1 : CwndInv v1.cwnd := inv_of_params (by
            have := hsr.2; simp only [vegasOf, cwndOf] at this; exact this) hi
          have hf1 : v1.inflight_cells.val = v.inflight_cells.val - v.cwnd.params.sendme_inc_cells.val := by
            have := hsr.1; simp only [vegasOf, cwndOf, paramsOf] at this; exact this
          have hp1 : v1.cwnd.params.sendme_inc_cells.val = v.cwnd.params.sendme_inc_cells.val := by
            have := congrArg Params.sendmeInc hsr.2; simpa [vegasOf, cwndOf, paramsOf] using this
          have hinv : CcInv ⟨.Vegas v1 rt1, es⟩ := by
            refine ⟨hi1, ?_⟩
            show es.pending.val.length * v1.cwnd.params.sendme_inc_cells.val ≤ v1.inflight_cells.val
            rw [hp1, hf1, hlen']
            rw [hlen, Nat.add_mul, Nat.one_mul] at hc
            omega
          step with assert_ok _ hinv
          refine ⟨hinv, ?_⟩
          intro v' rt' hw' _
          rw [hw] at hw'
          cases hw'
          exact ⟨_, u, st, rt1, v1, hp, hval.trans (by rw [hu, hes]), hrt, rfl, hv1⟩

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β} :
    (x >>= f) = ok y → ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => intro h; exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp
  | div => simp

theorem vegas_data_received_frame (v v1 : congestion.vegas.Vegas) (b : Bool)
    (h : congestion.vegas.Vegas.data_received v = ok (b, v1)) :
    v1.cwnd = v.cwnd ∧ v1.inflight_cells = v.inflight_cells := by
  unfold congestion.vegas.Vegas.data_received massert at h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨i, -, h⟩ := bind_eq_ok h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
    · obtain ⟨j, -, h⟩ := bind_eq_ok h
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · simp at h

/-- `CongestionControl::data_received` changes neither the cells in flight, the expected SENDMEs
nor the window's parameters, so it keeps `CcInv`. -/
theorem data_received_inv (cc cc' : congestion.CongestionControl) (b : Bool) (h : CcInv cc)
    (hr : congestion.CongestionControl.data_received cc = ok (b, cc')) : CcInv cc' := by
  unfold congestion.CongestionControl.data_received at hr
  unfold CcInv at h
  split at hr
  · obtain ⟨⟨b1, f1⟩, -, hr⟩ := bind_eq_ok hr
    simp at hr
    rw [← hr.2]
    trivial
  · rename_i v rt hw
    rw [hw] at h
    obtain ⟨⟨b1, v1⟩, h1, hr⟩ := bind_eq_ok hr
    simp at hr
    rw [← hr.2]
    obtain ⟨hc, hf⟩ := vegas_data_received_frame v v1 b1 h1
    show CwndInv v1.cwnd ∧ _
    rw [hc, hf]
    exact h

/-! A state that satisfies `CcInv`: prop 324 §6.5's defaults (`sampleVegas`, 62 cells in flight,
`cc_sendme_inc` 31) with two SENDMEs expected. -/

def sampleCc : congestion.CongestionControl :=
  ⟨.Vegas sampleVegas sampleRtt, ⟨⟨[(FlowWindow.sampleTag, 7#u64), (FlowWindow.sampleTag, 9#u64)], by scalar_tac⟩⟩⟩

example : CcInv sampleCc := ⟨sample_inv, by decide⟩

end AnonRpcTor.Proofs.FlowCc
