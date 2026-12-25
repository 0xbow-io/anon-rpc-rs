/-
`congestion::window` (`Cwnd`) and `congestion::vegas` (`Vegas`) against `Spec.FlowVegas`
(proposal 324 §3, §3.3, §6.5).
-/
import AnonRpcTor.Spec.FlowVegas
import AnonRpcTor.Funs

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowVegas

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open AnonRpcTor.Spec.FlowVegas

def paramsOf (p : congestion.params.CwndParams) : Params :=
  ⟨p.init_cells.val, p.inc_pct_ss.val, p.inc_cells.val, p.inc_rate.val, p.cells_min.val,
    p.cells_max.val, p.sendme_inc_cells.val⟩

/-- The window a `Cwnd` holds. -/
def cwndOf (c : congestion.window.Cwnd) : Cwnd := ⟨paramsOf c.params, c.value_cells.val, c.full⟩

theorem u32max_eq : UScalar.max UScalarTy.U32 = u32Max := by simp [UScalar.max, u32Max, U32.max_eq]

@[step] theorem narrow_spec (x : Std.U64) :
    congestion.window.narrow x ⦃ y => y.val = narrow x.val ⦄ := by
  unfold congestion.window.narrow U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
    core.num.tryFromUScalar
  have hx := x.hBounds
  by_cases h : x.val ≤ UScalar.max .U32
  · rw [if_pos h]
    simp only [bind_ok, WP.spec_ok, core.result.Result.unwrap_or, narrow]
    rw [u32max_eq] at h
    rw [Nat.min_eq_left h]
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth] at *
    apply Nat.mod_eq_of_lt
    simp [u32Max] at h ⊢; omega
  · rw [if_neg h]
    simp only [bind_ok, WP.spec_ok, core.result.Result.unwrap_or, narrow]
    rw [u32max_eq] at h
    rw [Nat.min_eq_right (by omega)]
    simp [core.num.U32.MAX, u32Max, U32.max_eq, U32.rMax]

@[simp] theorem sat_add_val (x y : Std.U32) :
    (core.num.U32.saturating_add x y).val = satAdd x.val y.val := by
  simp only [core.num.U32.saturating_add, UScalar.saturating_add, satAdd, narrow, u32max_eq]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by
    have := Nat.min_le_left u32Max (x.bv.toNat + y.bv.toNat)
    simp only [u32Max, UScalarTy.U32_numBits_eq] at *; omega)]
  exact Nat.min_comm _ _

@[simp] theorem sat_sub_val (x y : Std.U32) :
    (core.num.U32.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U32.saturating_sub, UScalar.saturating_sub]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem percent_val : congestion.window.PERCENT.val = 100 := by
  unfold congestion.window.PERCENT; rfl

theorem round_half_val : congestion.window.ROUND_HALF_PERCENT.val = 50 := by
  unfold congestion.window.ROUND_HALF_PERCENT; rfl

theorem mul_small (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) : a * b < 2 ^ 64 := by
  have : a * b < 4294967296 * 4294967296 := Nat.mul_lt_mul'' ha hb
  omega

@[step] theorem sendme_inc_spec (c : congestion.window.Cwnd) :
    congestion.window.Cwnd.sendme_inc_cells c ⦃ i => i.val = c.params.sendme_inc_cells.val ∧ i.val < 256 ⦄ := by
  simp only [congestion.window.Cwnd.sendme_inc_cells, WP.spec_ok, core.convert.num.FromU32U8.from_val_eq]
  have := c.params.sendme_inc_cells.hBounds
  scalar_tac

/-- `Cwnd::increase` is `Cwnd.increase` (§3.3). -/
theorem increase_spec (c : congestion.window.Cwnd) :
    congestion.window.Cwnd.increase c ⦃ c' => cwndOf c' = (cwndOf c).increase ⦄ := by
  simp [congestion.window.Cwnd.increase, lift, cwndOf, Cwnd.increase, paramsOf]

/-- `Cwnd::decrease` is `Cwnd.decrease` (§3.3). -/
theorem decrease_spec (c : congestion.window.Cwnd) :
    congestion.window.Cwnd.decrease c ⦃ c' => cwndOf c' = (cwndOf c).decrease ⦄ := by
  simp [congestion.window.Cwnd.decrease, lift, cwndOf, Cwnd.decrease, paramsOf]

/-- `Cwnd::update_rate` is `Cwnd.updateRate` (§3.3), for a window whose `cc_cwnd_inc_rate` and
`cc_sendme_inc` are positive, as `Cwnd::new` asserts. -/
theorem update_rate_spec (c : congestion.window.Cwnd) (ss : Bool)
    (hr : 0 < c.params.inc_rate.val) (hs : 0 < c.params.sendme_inc_cells.val) :
    congestion.window.Cwnd.update_rate c ss ⦃ n => n.val = (cwndOf c).updateRate ss ⦄ := by
  unfold congestion.window.Cwnd.update_rate
  cases ss
  · simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
    have := c.params.inc_rate.hBounds
    have := c.value_cells.hBounds
    have := c.params.sendme_inc_cells.hBounds
    have hm := mul_small c.params.inc_rate.val c.params.sendme_inc_cells.val (by scalar_tac) (by scalar_tac)
    have hpos := Nat.mul_pos hr hs
    step*
    all_goals simp_all [cwndOf, Cwnd.updateRate, paramsOf, core.convert.num.FromU64U32.from_val_eq]
    all_goals omega
  · simp [cwndOf, Cwnd.updateRate]

/-- `Cwnd::sendme_per_cwnd` is `Cwnd.sendmePerCwnd` (§3.3) for a positive `cc_sendme_inc`. -/
theorem sendme_per_cwnd_spec (c : congestion.window.Cwnd) (hs : 0 < c.params.sendme_inc_cells.val) :
    congestion.window.Cwnd.sendme_per_cwnd c ⦃ n => n.val = (cwndOf c).sendmePerCwnd ⦄ := by
  unfold congestion.window.Cwnd.sendme_per_cwnd
  simp only [lift, bind_ok]
  have := c.value_cells.hBounds
  step*
  all_goals simp_all [cwndOf, Cwnd.sendmePerCwnd, paramsOf, core.convert.num.FromU64U32.from_val_eq]
  all_goals omega

/-- `Cwnd::rfc3742_ss_inc` is `Cwnd.ssInc` (§3.3). -/
theorem ss_inc_spec (c : congestion.window.Cwnd) (cap : Std.U32) :
    congestion.window.Cwnd.rfc3742_ss_inc c cap ⦃ r =>
      (r.1.val, cwndOf r.2) = (cwndOf c).ssInc cap.val ⦄ := by
  unfold congestion.window.Cwnd.rfc3742_ss_inc
  simp only [lift, bind_ok]
  have := c.value_cells.hBounds
  have := cap.hBounds
  have := c.params.inc_pct_ss.hBounds
  have := c.params.sendme_inc_cells.hBounds
  have hm1 := mul_small c.params.inc_pct_ss.val c.params.sendme_inc_cells.val (by scalar_tac) (by scalar_tac)
  have hm2 := mul_small c.params.sendme_inc_cells.val cap.val (by scalar_tac) (by scalar_tac)
  have hp := percent_val
  have hr := round_half_val
  step with sendme_inc_spec as ⟨i, hi, hi2⟩
  apply WP.spec_bind (Pₘ := fun p => p.1 = c.params ∧ p.2.val = (if c.value_cells.val ≤ cap.val
      then (c.params.inc_pct_ss.val * c.params.sendme_inc_cells.val + 50) / 100
      else max ((c.params.sendme_inc_cells.val * cap.val + c.value_cells.val) / (c.value_cells.val * 2)) 1))
  · split
    · rename_i hle
      have hle' : c.value_cells.val ≤ cap.val := by scalar_tac
      step*
      all_goals simp_all [core.convert.num.FromU64U32.from_val_eq]
      all_goals omega
    · rename_i hgt
      have hgt' : ¬ c.value_cells.val ≤ cap.val := by scalar_tac
      step*
      all_goals simp_all [core.convert.num.FromU64U32.from_val_eq]
      all_goals omega
  · rintro ⟨cp, inc⟩ ⟨hcp, hinc⟩
    show (do
      let inc1 ← congestion.window.narrow inc
      ok (inc1, ({ c with params := cp, value_cells := core.num.U32.saturating_add c.value_cells inc1 } : congestion.window.Cwnd))) ⦃ r => _ ⦄
    simp only at hcp
    subst hcp
    step*
    simp only [cwndOf, Cwnd.ssInc, Cwnd.ssIncBy, sat_add_val, inc1_post]
    simp only at hinc
    simp only [paramsOf]
    rw [hinc]
    all_goals (split <;> rename_i hc <;> simp [hc] <;> (rw [if_neg (by omega)]; simp))

/-- `Cwnd::eval_fullness` is `Cwnd.evalFullness` (§3.3). -/
theorem eval_fullness_spec (c : congestion.window.Cwnd) (inflight gap pct : Std.U32) :
    congestion.window.Cwnd.eval_fullness c inflight gap pct ⦃ c' =>
      cwndOf c' = (cwndOf c).evalFullness inflight.val gap.val pct.val ⦄ := by
  unfold congestion.window.Cwnd.eval_fullness
  simp only [lift, bind_ok]
  have := c.value_cells.hBounds
  have := inflight.hBounds
  have := gap.hBounds
  have := pct.hBounds
  have := c.params.sendme_inc_cells.hBounds
  have hm1 := mul_small c.params.sendme_inc_cells.val gap.val (by scalar_tac) (by scalar_tac)
  have hm2 := mul_small pct.val c.value_cells.val (by scalar_tac) (by scalar_tac)
  have hp := percent_val
  generalize hE : (cwndOf c).evalFullness inflight.val gap.val pct.val = E
  by_cases h1 : c.value_cells.val ≤ inflight.val + c.params.sendme_inc_cells.val * gap.val
  · have e : E = { cwndOf c with full := true } := by
      rw [← hE]; simp [Cwnd.evalFullness, cwndOf, paramsOf, h1]
    subst e
    step*
    all_goals simp only [core.convert.num.FromU64U32.from_val_eq] at *
    all_goals first | (exfalso; scalar_tac) | rfl
  · by_cases h2 : 100 * inflight.val < pct.val * c.value_cells.val
    · have e : E = { cwndOf c with full := false } := by
        rw [← hE]; simp [Cwnd.evalFullness, cwndOf, paramsOf, h1, h2]
      subst e
      step*
      all_goals simp only [core.convert.num.FromU64U32.from_val_eq] at *
      all_goals first | (exfalso; scalar_tac) | rfl
    · have e : E = cwndOf c := by
        rw [← hE]; simp [Cwnd.evalFullness, cwndOf, paramsOf, h1, h2]
      subst e
      step*
      all_goals simp only [core.convert.num.FromU64U32.from_val_eq] at *
      all_goals first | (exfalso; scalar_tac) | rfl

/-! `Vegas` -/

def vparamsOf (p : congestion.params.VegasParams) : VParams :=
  ⟨p.alpha_cells.val, p.beta_cells.val, p.delta_cells.val, p.gamma_cells.val, p.ss_cap_cells.val,
    p.ss_cwnd_cells_max.val, p.full_gap.val, p.full_pct_min.val, p.full_per_cwnd.val⟩

/-- The sender a `Vegas` holds. -/
def vegasOf (v : congestion.vegas.Vegas) : Vegas :=
  ⟨vparamsOf v.params, cwndOf v.cwnd, v.in_slow_start, v.bdp_cells.val, v.cells_until_sendme.val,
    v.sendmes_until_cwnd_update.val, v.sendmes_per_cwnd.val, v.inflight_cells.val,
    v.blocked_on_channel⟩

/-- The window's own invariant, which `Cwnd::new` asserts: `cc_sendme_inc` and
`cc_cwnd_inc_rate` are positive. -/
def CwndInv (c : congestion.window.Cwnd) : Prop :=
  0 < c.params.sendme_inc_cells.val ∧ 0 < c.params.inc_rate.val

/-- `Vegas::can_send` is `Vegas.canSend` (§3). -/
theorem can_send_spec (v : congestion.vegas.Vegas) :
    congestion.vegas.Vegas.can_send v = ok (vegasOf v).canSend := by
  unfold congestion.vegas.Vegas.can_send congestion.window.Cwnd.get
  simp only [bind_ok, vegasOf, cwndOf, Vegas.canSend]
  by_cases h : v.inflight_cells < v.cwnd.value_cells
  · have : v.inflight_cells.val < v.cwnd.value_cells.val := by scalar_tac
    simp [h, this]
  · have : ¬ v.inflight_cells.val < v.cwnd.value_cells.val := by scalar_tac
    simp [h, this]

/-- `Vegas::is_next_cell_sendme` is `Vegas.nextIsSendme` (§3). -/
theorem is_next_cell_sendme_spec (v : congestion.vegas.Vegas) :
    congestion.vegas.Vegas.is_next_cell_sendme v = ok (vegasOf v).nextIsSendme := by
  simp [congestion.vegas.Vegas.is_next_cell_sendme, congestion.window.Cwnd.sendme_inc_cells,
    core.num.U32.is_multiple_of, UScalar.is_multiple_of, Vegas.nextIsSendme, vegasOf, cwndOf,
    paramsOf, core.convert.num.FromU32U8.from_val_eq]

/-- `Vegas::data_sent` is `Vegas.dataSent` (§3). -/
theorem data_sent_spec (v : congestion.vegas.Vegas) :
    congestion.vegas.Vegas.data_sent v ⦃ v' => vegasOf v' = (vegasOf v).dataSent ⦄ := by
  simp [congestion.vegas.Vegas.data_sent, lift, vegasOf, Vegas.dataSent]

/-- `Vegas::data_received` is `Vegas.dataReceived` (§3) while a cell is still to count, as the
Rust asserts. -/
theorem data_received_spec (v : congestion.vegas.Vegas) (h : 0 < v.cells_until_sendme.val) :
    congestion.vegas.Vegas.data_received v ⦃ r => (r.1, vegasOf r.2) = (vegasOf v).dataReceived ⦄ := by
  unfold congestion.vegas.Vegas.data_received
  simp only [massert, show v.cells_until_sendme > 0#u32 from by scalar_tac, ite_true, bind_ok]
  generalize hE : (vegasOf v).dataReceived = E
  by_cases h1 : 1 < v.cells_until_sendme.val
  · have e : E = (false, { vegasOf v with untilSendme := v.cells_until_sendme.val - 1 }) := by
      rw [← hE]; simp [Vegas.dataReceived, vegasOf, h1]
    subst e
    step*
    all_goals first | (exfalso; scalar_tac) | simp_all [vegasOf]
  · have e : E = (true, { vegasOf v with untilSendme := v.cwnd.params.sendme_inc_cells.val }) := by
      rw [← hE]; simp [Vegas.dataReceived, vegasOf, h1, cwndOf, paramsOf]
    subst e
    step*
    all_goals first | (exfalso; scalar_tac) | simp_all [vegasOf]

/-- `Vegas::release_acked` is `Vegas.releaseAcked` (§3). -/
theorem release_acked_spec (v : congestion.vegas.Vegas) :
    congestion.vegas.Vegas.release_acked v ⦃ v' => vegasOf v' = (vegasOf v).releaseAcked ⦄ := by
  simp [congestion.vegas.Vegas.release_acked, congestion.window.Cwnd.sendme_inc_cells, lift,
    vegasOf, Vegas.releaseAcked, cwndOf, paramsOf, core.convert.num.FromU32U8.from_val_eq]

theorem narrow_call (x : Std.U64) :
    P.Insts.CoreOpsFunctionFnOnceTupleU64U32.call_once congestion.window.narrow x =
      congestion.window.narrow x := rfl

/-- `Vegas::steady_step` is `Vegas.steadyStep` (§3.3). -/
theorem steady_step_spec (v : congestion.vegas.Vegas) (q : Std.U32) :
    congestion.vegas.Vegas.steady_step v q ⦃ v' => vegasOf v' = (vegasOf v).steadyStep q.val ⦄ := by
  unfold congestion.vegas.Vegas.steady_step
  simp only [congestion.window.Cwnd.inc_cells, congestion.window.Cwnd.cells_min,
    congestion.window.Cwnd.set, congestion.window.Cwnd.is_full, lift, bind_ok]
  have := v.bdp_cells.hBounds
  have := v.params.delta_cells.hBounds
  generalize hE : (vegasOf v).steadyStep q.val = E
  by_cases hd : v.params.delta_cells.val < q.val
  · have hq : q > v.params.delta_cells := by scalar_tac
    simp only [hq, ite_true]
    step*
    rw [← hE]
    simp only [Vegas.steadyStep, vegasOf, vparamsOf, hd, ite_true, Vegas.deltaTarget, cwndOf, paramsOf]
    simp only [core.convert.num.FromU64U32.from_val_eq] at target_post
    have hs := U64.checked_sub_bv_spec target (core.convert.num.FromU64U32.from v.cwnd.params.inc_cells)
    revert hs
    cases hc : U64.checked_sub target (core.convert.num.FromU64U32.from v.cwnd.params.inc_cells) with
    | none =>
      intro hs
      simp only [core.convert.num.FromU64U32.from_val_eq] at hs
      have hn : ¬ v.cwnd.params.inc_cells.val ≤ v.bdp_cells.val + v.params.delta_cells.val := by omega
      simp only [core.option.Option.map_or, bind_ok, WP.spec_ok, hn, ite_false]
    | some z =>
      intro hs
      simp only [core.convert.num.FromU64U32.from_val_eq] at hs
      obtain ⟨h1, h2, -⟩ := hs
      have hn : v.cwnd.params.inc_cells.val ≤ v.bdp_cells.val + v.params.delta_cells.val := by omega
      simp only [core.option.Option.map_or, narrow_call, hn, ite_true]
      step with narrow_spec as ⟨y, hy⟩
      simp only [WP.spec_ok, hy, h2, target_post]
  · have hq : ¬ q > v.params.delta_cells := by scalar_tac
    simp only [hq, ite_false]
    by_cases hb : v.params.beta_cells.val < q.val
    · have hq2 : q > v.params.beta_cells := by scalar_tac
      simp only [hq2, ite_true]
      step with decrease_spec as ⟨c, hc⟩
      rw [← hE]
      simp [Vegas.steadyStep, vegasOf, vparamsOf, hd, hb, hc]
    · have hq2 : ¬ q > v.params.beta_cells := by scalar_tac
      simp only [hq2, ite_false]
      cases hbl : v.blocked_on_channel
      · simp only [Bool.false_eq_true, ite_false, bind_ok]
        cases hf : v.cwnd.full
        · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          rw [← hE]
          simp [Vegas.steadyStep, vegasOf, vparamsOf, hd, hb, hbl, cwndOf, hf]
        · simp only [ite_true]
          by_cases ha : q.val < v.params.alpha_cells.val
          · have hq3 : q < v.params.alpha_cells := by scalar_tac
            simp only [hq3, ite_true]
            step with increase_spec as ⟨c, hc⟩
            rw [← hE]
            simp [Vegas.steadyStep, vegasOf, vparamsOf, hd, hb, hbl, ha, hc, show (cwndOf v.cwnd).full = true from hf]
          · have hq3 : ¬ q < v.params.alpha_cells := by scalar_tac
            simp only [hq3, ite_false, WP.spec_ok]
            rw [← hE]
            simp [Vegas.steadyStep, vegasOf, vparamsOf, hd, hb, hbl, cwndOf, hf, ha]
      · simp only [ite_true]
        step with decrease_spec as ⟨c, hc⟩
        rw [← hE]
        simp [Vegas.steadyStep, vegasOf, vparamsOf, hd, hb, hbl, hc]

theorem params_sendme_eq {a b : congestion.window.Cwnd} (h : (cwndOf a).params = (cwndOf b).params) :
    a.params.sendme_inc_cells.val = b.params.sendme_inc_cells.val ∧
      a.params.inc_rate.val = b.params.inc_rate.val := by
  simp only [cwndOf, paramsOf, Params.mk.injEq] at h
  exact ⟨h.2.2.2.2.2.2, h.2.2.2.1⟩

/-- The first half of `Vegas::slow_start_step`, the window and slow-start flag before the
`cc_sscap_exit` cap, is `Vegas.slowStartPair` (§3.3). -/
theorem slow_start_pair_spec (v : congestion.vegas.Vegas) (q : Std.U32) (hi : CwndInv v.cwnd) :
    (if q < v.params.gamma_cells then
      if v.blocked_on_channel then do
        let c1 ← congestion.window.Cwnd.set v.cwnd
          (core.num.U32.saturating_add v.bdp_cells v.params.gamma_cells)
        ok (c1, false)
      else do
        let b1 ← congestion.window.Cwnd.is_full v.cwnd
        if b1 then do
          let (inc, c1) ← congestion.window.Cwnd.rfc3742_ss_inc v.cwnd v.params.ss_cap_cells
          let i1 ← congestion.window.Cwnd.sendme_per_cwnd c1
          let ss_growth ← core.convert.num.FromU64U32.from inc * core.convert.num.FromU64U32.from i1
          let i3 ← congestion.window.Cwnd.inc_cells c1
          let i5 ← congestion.window.Cwnd.inc_rate c1
          let steady_growth ← core.convert.num.FromU64U32.from i3 * core.convert.num.FromU64U32.from i5
          let b2 ← if ss_growth ≤ steady_growth then ok false else ok v.in_slow_start
          ok (c1, b2)
        else ok (v.cwnd, v.in_slow_start)
    else do
      let c1 ← congestion.window.Cwnd.set v.cwnd
        (core.num.U32.saturating_add v.bdp_cells v.params.gamma_cells)
      ok (c1, false)) ⦃ p =>
      cwndOf p.1 = ((vegasOf v).slowStartPair q.val).1 ∧ p.2 = ((vegasOf v).slowStartPair q.val).2 ⦄ := by
  by_cases hg : q.val < v.params.gamma_cells.val
  · have hg' : q < v.params.gamma_cells := by scalar_tac
    simp only [hg', ite_true]
    cases hbl : v.blocked_on_channel
    · simp only [Bool.false_eq_true, ite_false, congestion.window.Cwnd.is_full, bind_ok]
      cases hf : v.cwnd.full
      · simp [WP.spec_ok, Vegas.slowStartPair, vegasOf, vparamsOf, hg, hbl, hf,
          show (cwndOf v.cwnd).full = false from hf]
      · simp only [ite_true]
        step with ss_inc_spec as ⟨inc, c1, h1⟩
        have hinc := congrArg Prod.fst h1
        have hc1 := congrArg Prod.snd h1
        simp only at hinc hc1
        have hp : (cwndOf c1).params = (cwndOf v.cwnd).params := by rw [hc1]; rfl
        obtain ⟨hs1, hr1⟩ := params_sendme_eq hp
        step with sendme_per_cwnd_spec c1 (by rw [hs1]; exact hi.1) as ⟨i1, hi1⟩
        simp only [congestion.window.Cwnd.inc_cells, congestion.window.Cwnd.inc_rate, bind_ok]
        have hb1 := inc.hBounds
        have hb2 := i1.hBounds
        have hb3 := c1.params.inc_cells.hBounds
        have hb4 := c1.params.inc_rate.hBounds
        have m1 := mul_small inc.val i1.val (by scalar_tac) (by scalar_tac)
        have m2 := mul_small c1.params.inc_cells.val c1.params.inc_rate.val (by scalar_tac) (by scalar_tac)
        step as ⟨g1, hg1⟩
        step as ⟨g2, hg2⟩
        simp only [core.convert.num.FromU64U32.from_val_eq] at hg1 hg2
        have hspec : (vegasOf v).slowStartPair q.val =
            (((cwndOf v.cwnd).ssInc v.params.ss_cap_cells.val).2,
              if decide (((cwndOf v.cwnd).ssInc v.params.ss_cap_cells.val).1 *
                  ((cwndOf v.cwnd).ssInc v.params.ss_cap_cells.val).2.sendmePerCwnd ≤
                ((cwndOf v.cwnd).ssInc v.params.ss_cap_cells.val).2.params.inc *
                  ((cwndOf v.cwnd).ssInc v.params.ss_cap_cells.val).2.params.incRate)
              then false else v.in_slow_start) := by
          simp [Vegas.slowStartPair, vegasOf, vparamsOf, hg, hbl, show (cwndOf v.cwnd).full = true from hf]
        rw [hspec, ← hc1, ← hinc, ← hi1]
        by_cases hle : inc.val * i1.val ≤ c1.params.inc_cells.val * c1.params.inc_rate.val
        · have : g1 ≤ g2 := by scalar_tac
          simp only [this, ite_true, bind_ok, WP.spec_ok, true_and]
          simp [cwndOf, paramsOf, hle]
        · have : ¬ g1 ≤ g2 := by scalar_tac
          simp only [this, ite_false, bind_ok, WP.spec_ok, true_and]
          simp [cwndOf, paramsOf, hle]
    · simp only [ite_true, congestion.window.Cwnd.set, bind_ok, WP.spec_ok]
      simp [Vegas.slowStartPair, vegasOf, vparamsOf, hg, hbl, cwndOf]
  · have hg' : ¬ q < v.params.gamma_cells := by scalar_tac
    simp only [hg', ite_false, congestion.window.Cwnd.set, bind_ok, WP.spec_ok]
    simp [Vegas.slowStartPair, vegasOf, vparamsOf, hg, cwndOf]

/-- `Vegas::slow_start_step` is `Vegas.slowStartStep` (§3.3). -/
theorem slow_start_step_spec (v : congestion.vegas.Vegas) (q : Std.U32) (hi : CwndInv v.cwnd) :
    congestion.vegas.Vegas.slow_start_step v q ⦃ v' =>
      vegasOf v' = (vegasOf v).slowStartStep q.val ⦄ := by
  unfold congestion.vegas.Vegas.slow_start_step
  simp only [lift, bind_ok]
  step with slow_start_pair_spec v q hi as ⟨c, b, hc, hb⟩
  simp only [congestion.window.Cwnd.get, congestion.window.Cwnd.set, bind_ok]
  simp only [Vegas.slowStartStep]
  generalize (vegasOf v).slowStartPair q.val = r at hc hb ⊢
  obtain ⟨r1, r2⟩ := r
  simp only at hc hb
  subst hc hb
  by_cases hm : v.params.ss_cwnd_cells_max.val ≤ c.value_cells.val
  · have : c.value_cells ≥ v.params.ss_cwnd_cells_max := by scalar_tac
    simp only [this, ite_true, WP.spec_ok]
    simp [vegasOf, vparamsOf, cwndOf, hm]
  · have : ¬ c.value_cells ≥ v.params.ss_cwnd_cells_max := by scalar_tac
    simp only [this, ite_false, WP.spec_ok]
    simp [vegasOf, vparamsOf, cwndOf, hm]

theorem ok_of_spec {α : Type _} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact ((WP.spec_div).mp h).elim

theorem u32_eq_iff (a b : Std.U32) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

/-- `Vegas::reset_counters` is `Vegas.resetCounters` (§3.3). -/
theorem reset_counters_spec (v : congestion.vegas.Vegas) (hi : CwndInv v.cwnd) :
    congestion.vegas.Vegas.reset_counters v ⦃ v' => vegasOf v' = (vegasOf v).resetCounters ⦄ := by
  obtain ⟨hs, hr⟩ := hi
  unfold congestion.vegas.Vegas.reset_counters
  simp only [congestion.window.Cwnd.reset_full, congestion.vegas.period_ended, bind_ok]
  obtain ⟨u, hu1, hu2⟩ := ok_of_spec (update_rate_spec v.cwnd v.in_slow_start hr hs)
  obtain ⟨pc, hp1, hp2⟩ := ok_of_spec (sendme_per_cwnd_spec v.cwnd hs)
  simp only [hu1, hp1]
  by_cases h1 : v.sendmes_until_cwnd_update = 0#u32 <;>
  by_cases h2 : v.sendmes_per_cwnd = 0#u32 <;>
  by_cases h3 : v.params.full_per_cwnd = 0#u32 <;>
  simp only [h1, h2, h3, ite_true, ite_false, bind_ok, bne_self_eq_false, Bool.false_eq_true] <;>
  (try simp only [bne_iff_ne, ne_eq, h3, not_false_eq_true, ite_true]) <;>
  (try simp only [bind_tc_ok, bind_ok]) <;>
  (try split) <;>
  simp_all [WP.spec_ok, Vegas.resetCounters, vegasOf, vparamsOf, cwndOf, u32_eq_iff]

/-- What `Vegas` reads from an `Rtt`. -/
def rttOf (r : congestion.rtt.Rtt) : RttView :=
  ⟨r.clock_stalled, !r.clock_stalled && r.us_last.isSome, r.us_min.map (·.val), r.us_ewma.map (·.val)⟩

def sigOf (s : congestion.vegas.Signals) : Signals := ⟨s.channel_blocked, s.channel_outbound_cells.val⟩

theorem is_ready_eq (r : congestion.rtt.Rtt) : congestion.rtt.Rtt.is_ready r = ok (rttOf r).ready := by
  unfold congestion.rtt.Rtt.is_ready rttOf
  cases r.clock_stalled <;> simp [core.option.Option.is_some]

/-- `Vegas::note_channel` is `Vegas.noteChannel` (§3.3). -/
theorem note_channel_spec (v : congestion.vegas.Vegas) (r : congestion.rtt.Rtt) (sg : congestion.vegas.Signals) :
    congestion.vegas.Vegas.note_channel v r sg = ok
      (⟨v.params, v.cwnd, v.in_slow_start, v.bdp_cells, v.cells_until_sendme,
        if (rttOf r).ready = true ∧ sg.channel_blocked ≠ v.blocked_on_channel then 0#u32
        else v.sendmes_until_cwnd_update, v.sendmes_per_cwnd, v.inflight_cells, sg.channel_blocked⟩) ∧
    vegasOf (⟨v.params, v.cwnd, v.in_slow_start, v.bdp_cells, v.cells_until_sendme,
        if (rttOf r).ready = true ∧ sg.channel_blocked ≠ v.blocked_on_channel then 0#u32
        else v.sendmes_until_cwnd_update, v.sendmes_per_cwnd, v.inflight_cells, sg.channel_blocked⟩ :
          congestion.vegas.Vegas) = (vegasOf v).noteChannel (rttOf r) (sigOf sg) := by
  constructor
  · unfold congestion.vegas.Vegas.note_channel
    rw [is_ready_eq]
    cases (rttOf r).ready <;> cases sg.channel_blocked <;> cases v.blocked_on_channel <;> simp
  · simp only [vegasOf, Vegas.noteChannel, sigOf]
    by_cases hc : (rttOf r).ready = true ∧ sg.channel_blocked ≠ v.blocked_on_channel
    · simp [hc]
    · simp [hc]

theorem try_u32_val (y : Std.U64) :
    ∃ x, (do
      let r ← U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from y
      core.result.Result.ok r) = ok x ∧
      (core.option.Option.unwrap_or x core.num.U32.MAX).val = u32Of (some y.val) := by
  simp only [U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  have hb := y.hBounds
  by_cases hy : y.val ≤ UScalar.max .U32
  · rw [if_pos hy]
    refine ⟨_, by simp [core.result.Result.ok]; rfl, ?_⟩
    rw [u32max_eq] at hy
    simp only [core.option.Option.unwrap_or, u32Of, hy, ite_true]
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth] at *
    apply Nat.mod_eq_of_lt
    simp [u32Max] at hy ⊢; omega
  · rw [if_neg hy]
    refine ⟨_, by simp [core.result.Result.ok]; rfl, ?_⟩
    rw [u32max_eq] at hy
    simp only [u32Max] at hy
    simp [core.option.Option.unwrap_or, u32Of, hy, core.num.U32.MAX, U32.max_eq, u32Max, U32.rMax]

theorem us_min_u32 (o : Option Std.U64) :
    ∃ x, core.option.Option.and_then
      congestion.vegas.Vegas.update_bdp.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32 o () = ok x ∧
      (core.option.Option.unwrap_or x core.num.U32.MAX).val = u32Of (o.map (·.val)) := by
  cases o with
  | none => exact ⟨none, rfl, by simp [core.option.Option.unwrap_or, u32Of, core.num.U32.MAX,
      U32.max_eq, u32Max, U32.rMax]⟩
  | some y =>
    obtain ⟨x, h1, h2⟩ := try_u32_val y
    exact ⟨x, h1, h2⟩

theorem us_ewma_u32 (o : Option Std.U64) :
    ∃ x, core.option.Option.and_then
      congestion.vegas.Vegas.update_bdp.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32 o () = ok x ∧
      (core.option.Option.unwrap_or x core.num.U32.MAX).val = u32Of (o.map (·.val)) := by
  cases o with
  | none => exact ⟨none, rfl, by simp [core.option.Option.unwrap_or, u32Of, core.num.U32.MAX,
      U32.max_eq, u32Max, U32.rMax]⟩
  | some y =>
    obtain ⟨x, h1, h2⟩ := try_u32_val y
    exact ⟨x, h1, h2⟩

theorem sat_mul_val (x y : Std.U32) :
    ∃ z, core.num.U32.saturating_mul x y = ok z ∧ z.val = min u32Max (x.val * y.val) := by
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat, U32.max_eq]
  apply Nat.mod_eq_of_lt
  have := Nat.min_le_left 4294967295 (x.bv.toNat * y.bv.toNat)
  simp only [UScalarTy.U32_numBits_eq, u32Max]; omega

/-- `Vegas::update_bdp` is `Vegas.updateBdp` (prop 324 §3.1.2, §3.1.4) on every input. Like
Arti 0.49, the Rust multiplies `cwnd * RTT_min` in `u32` with saturation (`vegas.rs:102`), and
`Vegas.updateBdp` says so; `update_bdp_running` gives §3.1.2's formula while that product fits a
`u32`. -/
theorem update_bdp_spec (v : congestion.vegas.Vegas) (r : congestion.rtt.Rtt) (sg : congestion.vegas.Signals) :
    congestion.vegas.Vegas.update_bdp v r sg ⦃ v' =>
      v' = { v with bdp_cells := v'.bdp_cells } ∧
      vegasOf v' = (vegasOf v).updateBdp (rttOf r) (sigOf sg) ⦄ := by
  unfold congestion.vegas.Vegas.update_bdp
  simp only [congestion.window.Cwnd.get, congestion.rtt.Rtt.impl.clock_stalled,
    congestion.rtt.Rtt.impl.us_min, congestion.rtt.Rtt.impl.us_ewma, congestion.window.Cwnd.cells_min,
    lift, bind_ok]
  cases hst : r.clock_stalled
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨a, ha, hav⟩ := us_min_u32 r.us_min
    obtain ⟨e, he, hev⟩ := us_ewma_u32 r.us_ewma
    obtain ⟨m, hm, hmv⟩ := sat_mul_val v.cwnd.value_cells (core.option.Option.unwrap_or a core.num.U32.MAX)
    simp only [ha, he, hm, bind_ok, core.num.U32.saturating_div]
    have hd : (core.cmp.impls.OrdU32.max (core.option.Option.unwrap_or e core.num.U32.MAX) 1#u32).val ≠ 0 := by
      simp only [core.cmp.impls.OrdU32.max_val]; simp
    step as ⟨q, hq⟩
    simp only [vegasOf, Vegas.updateBdp, rttOf, hst, Bool.false_eq_true, ite_false, cwndOf]
    rw [hq, hmv, core.cmp.impls.OrdU32.max_val, hav, hev]
    simp only [Vegas.mk.injEq, true_and, and_true]
    rw [Nat.min_comm]
    rfl
  · simp only [ite_true]
    cases hb : sg.channel_blocked
    · simp [WP.spec_ok, vegasOf, Vegas.updateBdp, rttOf, hst, sigOf, hb, cwndOf]
    · simp [WP.spec_ok, vegasOf, Vegas.updateBdp, rttOf, hst, sigOf, hb, cwndOf, paramsOf]

/-- On a running clock while `cwnd * RTT_min` fits a `u32`, `Vegas::update_bdp` sets §3.1.2's
`BDP = cwnd * RTT_min / RTT_current_ewma`. -/
theorem update_bdp_running (v : congestion.vegas.Vegas) (r : congestion.rtt.Rtt)
    (sg : congestion.vegas.Signals) (hs : r.clock_stalled = false)
    (hfit : v.cwnd.value_cells.val * u32Of (r.us_min.map (·.val)) ≤ u32Max) :
    congestion.vegas.Vegas.update_bdp v r sg ⦃ v' =>
      v'.bdp_cells.val = v.cwnd.value_cells.val * u32Of (r.us_min.map (·.val)) /
        max (u32Of (r.us_ewma.map (·.val))) 1 ⦄ :=
  WP.spec_mono (update_bdp_spec v r sg) (fun v' h => by
    have e := congrArg Vegas.bdp h.2
    have := updateBdp_running (vegasOf v) (rttOf r) (sigOf sg) hs hfit
    simp only [vegasOf, cwndOf, rttOf] at e this ⊢
    rw [e, this])

/-! The window update on a SENDME -/

theorem inv_of_params {a b : congestion.window.Cwnd} (h : paramsOf a.params = paramsOf b.params)
    (hb : CwndInv b) : CwndInv a := by
  simp only [paramsOf, Params.mk.injEq] at h
  exact ⟨h.2.2.2.2.2.2 ▸ hb.1, h.2.2.2.1 ▸ hb.2⟩

theorem ssInc_params (c : Cwnd) (cap : Nat) : (c.ssInc cap).2.params = c.params := rfl

theorem slowStartStep_params (v : Vegas) (q : Nat) :
    (v.slowStartStep q).cwnd.params = v.cwnd.params := by
  unfold Vegas.slowStartStep Vegas.slowStartPair
  dsimp only
  split_ifs <;> rfl

theorem steadyStep_params (v : Vegas) (q : Nat) :
    (v.steadyStep q).cwnd.params = v.cwnd.params := by
  unfold Vegas.steadyStep
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem resetCounters_params (v : Vegas) : v.resetCounters.cwnd.params = v.cwnd.params := by
  unfold Vegas.resetCounters
  dsimp only
  split_ifs <;> rfl

theorem evalFullness_params (c : Cwnd) (a b d : Nat) : (c.evalFullness a b d).params = c.params := by
  unfold Cwnd.evalFullness; split_ifs <;> rfl

theorem cwndOf_params (c : congestion.window.Cwnd) : (cwndOf c).params = paramsOf c.params := rfl

/-- The window update `Vegas::sendme_received` runs once RTTs are measured or while the OR
connection is blocked, written out as the extraction has it twice, is `Vegas.update` followed by
`Vegas.releaseAcked` (§3.3). -/
theorem update_block_spec (v2 : congestion.vegas.Vegas) (hi : CwndInv v2.cwnd) :
    (do
      let i2 ← congestion.window.Cwnd.get v2.cwnd
      let c ← congestion.window.Cwnd.eval_fullness v2.cwnd v2.inflight_cells
        v2.params.full_gap v2.params.full_pct_min
      let self3 ←
        if v2.in_slow_start then
          congestion.vegas.Vegas.slow_start_step { v2 with cwnd := c } (core.num.U32.saturating_sub i2 v2.bdp_cells)
        else if v2.sendmes_until_cwnd_update = 0#u32 then
          congestion.vegas.Vegas.steady_step { v2 with cwnd := c } (core.num.U32.saturating_sub i2 v2.bdp_cells)
        else ok { v2 with cwnd := c }
      let self4 ← congestion.vegas.Vegas.reset_counters self3
      congestion.vegas.Vegas.release_acked self4) ⦃ v' =>
      vegasOf v' = (vegasOf v2).update.releaseAcked ⦄ := by
  simp only [congestion.window.Cwnd.get, lift, bind_ok]
  step with eval_fullness_spec as ⟨c, hc⟩
  have hic : CwndInv c := inv_of_params (by rw [← cwndOf_params, hc, evalFullness_params]; rfl) hi
  have hv2c : vegasOf { v2 with cwnd := c } = (vegasOf v2).markFull := by
    simp only [vegasOf, hc, vparamsOf, Vegas.markFull]
  have hq : (core.num.U32.saturating_sub v2.cwnd.value_cells v2.bdp_cells).val =
      (vegasOf v2).cwnd.value - (vegasOf v2).bdp := by simp [vegasOf, cwndOf]
  apply WP.spec_bind (Pₘ := fun v3 => vegasOf v3 =
      (if (vegasOf v2).slowStart then (vegasOf v2).markFull.slowStartStep ((vegasOf v2).cwnd.value - (vegasOf v2).bdp)
      else if (vegasOf v2).untilUpdate = 0 then
        (vegasOf v2).markFull.steadyStep ((vegasOf v2).cwnd.value - (vegasOf v2).bdp)
      else (vegasOf v2).markFull))
  · cases hs : v2.in_slow_start
    · rw [hs] at hv2c
      simp only [Bool.false_eq_true, ite_false]
      have hsv : (vegasOf v2).slowStart = false := hs
      rw [hsv]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hu : v2.sendmes_until_cwnd_update = 0#u32
      · have hu' : (vegasOf v2).untilUpdate = 0 := by simp [vegasOf, hu]
        rw [hu] at hv2c
        simp only [hu, hu', ite_true]
        apply WP.spec_mono (steady_step_spec _ _)
        intro v3 h3
        rw [h3, hv2c, hq]
      · have hu' : ¬ (vegasOf v2).untilUpdate = 0 := by
          simp only [vegasOf]; intro e; exact hu (UScalar.eq_of_val_eq (by simpa using e))
        simp only [hu, hu', ite_false, WP.spec_ok]
        exact hv2c
    · rw [hs] at hv2c
      simp only [ite_true]
      have hsv : (vegasOf v2).slowStart = true := hs
      rw [hsv]
      simp only [ite_true]
      apply WP.spec_mono (slow_start_step_spec _ _ hic)
      intro v3 h3
      rw [h3, hv2c, hq]
  · intro v3 h3
    have hi3 : CwndInv v3.cwnd := by
      apply inv_of_params _ hic
      rw [← cwndOf_params, ← cwndOf_params]
      have : (vegasOf v3).cwnd.params = (cwndOf c).params := by
        rw [h3, hc]
        split
        · rw [slowStartStep_params]; rfl
        · split
          · rw [steadyStep_params]; rfl
          · rfl
      exact this
    step with reset_counters_spec v3 hi3 as ⟨v4, h4⟩
    apply WP.spec_mono (release_acked_spec _)
    intro v5 h5
    rw [h5, h4, h3]
    rfl

theorem note_channel_ok (v : congestion.vegas.Vegas) (r : congestion.rtt.Rtt) (sg : congestion.vegas.Signals) :
    ∃ v2, congestion.vegas.Vegas.note_channel v r sg = ok v2 ∧
      vegasOf v2 = (vegasOf v).noteChannel (rttOf r) (sigOf sg) ∧
      v2.cwnd = v.cwnd ∧ v2.inflight_cells = v.inflight_cells ∧ v2.blocked_on_channel = sg.channel_blocked :=
  ⟨_, (note_channel_spec v r sg).1, (note_channel_spec v r sg).2, rfl, rfl, rfl⟩

/-- Whether a SENDME arrived across a clock stall (§2.1.1). -/
def stallOf : congestion.rtt.ClockStall → Bool
  | .Detected => true
  | .NotDetected => false

/-- `Vegas::sendme_received` is `Vegas.sendmeReceived` (prop 324 §2.1.1, §3.1, §3.3).

The premises:
- the window's invariant, which `Cwnd::new` establishes;
- `hack`, the Rust's assert (`vegas.rs:130`). A SENDME that arrives before any RTT is measured,
  with the OR connection open, acknowledges cells that are in flight. -/
theorem sendme_received_spec (v : congestion.vegas.Vegas) (r : congestion.rtt.Rtt)
    (sg : congestion.vegas.Signals) (st : congestion.rtt.ClockStall) (hi : CwndInv v.cwnd)
    (hack : st = .NotDetected → (rttOf r).ready = false → sg.channel_blocked = false →
      v.cwnd.params.sendme_inc_cells.val ≤ v.inflight_cells.val) :
    congestion.vegas.Vegas.sendme_received v r sg st ⦃ v' =>
      vegasOf v' = (vegasOf v).sendmeReceived (rttOf r) (sigOf sg) (stallOf st) ⦄ := by
  unfold congestion.vegas.Vegas.sendme_received
  simp only [lift, bind_ok, congestion.rtt.ClockStall.Insts.CoreCmpPartialEqClockStall.eq]
  have hv0 : vegasOf { v with sendmes_until_cwnd_update := core.num.U32.saturating_sub v.sendmes_until_cwnd_update 1#u32, sendmes_per_cwnd := core.num.U32.saturating_sub v.sendmes_per_cwnd 1#u32 } =
      { vegasOf v with untilUpdate := (vegasOf v).untilUpdate - 1, perCwnd := (vegasOf v).perCwnd - 1 } := by
    simp [vegasOf]
  cases st
  · simp only [read_discriminant, decide_true, ite_true]
    apply WP.spec_mono (release_acked_spec _)
    intro v' h
    rw [h, hv0]
    simp [Vegas.sendmeReceived, stallOf]
  · rw [if_neg (by simp [congestion.rtt.ClockStall.read_discriminant])]
    step with update_bdp_spec { v with sendmes_until_cwnd_update := core.num.U32.saturating_sub v.sendmes_until_cwnd_update 1#u32, sendmes_per_cwnd := core.num.U32.saturating_sub v.sendmes_per_cwnd 1#u32 } r sg as ⟨v1, hv1a, hv1b⟩
    obtain ⟨v2, hn1, hn2, hn3, hn4, hn5⟩ := note_channel_ok v1 r sg
    rw [hn1]
    simp only [bind_ok, is_ready_eq]
    have hc1 : v1.cwnd = v.cwnd := by rw [hv1a]
    have hf1 : v1.inflight_cells = v.inflight_cells := by rw [hv1a]
    have hi2 : CwndInv v2.cwnd := by rw [hn3, hc1]; exact hi
    have hv2 : vegasOf v2 = (({ vegasOf v with untilUpdate := (vegasOf v).untilUpdate - 1, perCwnd := (vegasOf v).perCwnd - 1 }).updateBdp (rttOf r) (sigOf sg)).noteChannel (rttOf r) (sigOf sg) := by
      rw [hn2, hv1b, hv0]
    have hb2 : (vegasOf v2).blocked = sg.channel_blocked := by simp [vegasOf, hn5]
    cases hr : (rttOf r).ready
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hbt : v2.blocked_on_channel = true
      swap
      · have hb : v2.blocked_on_channel = false := by simpa using hbt
        rw [if_neg hbt]
        simp only [congestion.window.Cwnd.sendme_inc_cells, bind_ok]
        have hle : v2.cwnd.params.sendme_inc_cells.val ≤ v2.inflight_cells.val := by
          rw [hn3, hn4, hc1, hf1]; exact hack rfl hr (by rw [← hn5]; exact hb)
        have hm : v2.inflight_cells ≥ core.convert.num.FromU32U8.from v2.cwnd.params.sendme_inc_cells :=
          show (core.convert.num.FromU32U8.from v2.cwnd.params.sendme_inc_cells).val ≤ v2.inflight_cells.val by
            rw [core.convert.num.FromU32U8.from_val_eq]; exact hle
        have hmm : massert (v2.inflight_cells ≥ core.convert.num.FromU32U8.from v2.cwnd.params.sendme_inc_cells) = ok () := by
          unfold massert; rw [if_pos hm]
        rw [hmm]
        simp only [bind_ok]
        apply WP.spec_mono (release_acked_spec _)
        intro v' h
        rw [h, hv2]
        have hb' : (vegasOf v2).blocked = false := by simp [vegasOf, hb]
        rw [hv2] at hb'
        simp only [Vegas.sendmeReceived, stallOf, Bool.false_eq_true, ite_false, hr, hb', or_self]
      · have hb := hbt
        rw [if_pos hbt]
        refine WP.spec_mono (update_block_spec v2 hi2) ?_
        intro v' h
        rw [h, hv2]
        have hb' : (vegasOf v2).blocked = true := by simp [vegasOf, hb]
        rw [hv2] at hb'
        simp only [Vegas.sendmeReceived, stallOf, Bool.false_eq_true, ite_false, hr, hb', or_true, ite_true]
    · simp only [↓reduceIte]
      apply WP.spec_mono (update_block_spec v2 hi2)
      intro v' h
      rw [h, hv2]
      simp only [Vegas.sendmeReceived, stallOf, Bool.false_eq_true, ite_false, hr, true_or, ite_true]

/-! Examples that reach `Ok`, at prop 324 §6.5's defaults: `cc_cwnd_init` 124, `cc_cwnd_inc` 31,
`cc_cwnd_inc_rate` 1, `cc_cwnd_min` 124, `cc_sendme_inc` 31, and the Vegas exit parameters. -/

def sampleParams : congestion.params.CwndParams :=
  ⟨124#u32, 100#u32, 31#u32, 1#u32, 124#u32, 2147483647#u32, 31#u8⟩

def sampleCwnd : congestion.window.Cwnd := ⟨sampleParams, 124#u32, false⟩

def sampleVParams : congestion.params.VegasParams :=
  ⟨186#u32, 248#u32, 310#u32, 186#u32, 600#u32, 5000#u32, 4#u32, 25#u32, 1#u32⟩

def sampleVegas : congestion.vegas.Vegas :=
  ⟨sampleVParams, sampleCwnd, true, 0#u32, 31#u32, 1#u32, 4#u32, 62#u32, false⟩

def sampleRtt : congestion.rtt.Rtt :=
  ⟨⟨50#u32, 100#u32, 2#u32, 100#u32⟩, some 60000#u64, some 60000#u64, some 50000#u64, some 70000#u64, false⟩

def sampleSignals : congestion.vegas.Signals := ⟨false, 0#u32⟩

theorem sample_inv : CwndInv sampleCwnd := ⟨by decide, by decide⟩

example : congestion.window.Cwnd.increase sampleCwnd ⦃ c' => c'.value_cells.val = 155 ⦄ :=
  WP.spec_mono (increase_spec _) (fun c' h => by
    have := congrArg Cwnd.value h; simp only [cwndOf] at this; rw [this]; decide)

example : congestion.window.Cwnd.decrease ⟨sampleParams, 200#u32, false⟩ ⦃ c' => c'.value_cells.val = 169 ⦄ :=
  WP.spec_mono (decrease_spec _) (fun c' h => by
    have := congrArg Cwnd.value h; simp only [cwndOf] at this; rw [this]; decide)

example : congestion.window.Cwnd.update_rate sampleCwnd false ⦃ n => n.val = 4 ⦄ :=
  WP.spec_mono (update_rate_spec _ _ (by decide) (by decide)) (fun n h => by rw [h]; decide)

example : congestion.window.Cwnd.sendme_per_cwnd sampleCwnd ⦃ n => n.val = 4 ⦄ :=
  WP.spec_mono (sendme_per_cwnd_spec _ (by decide)) (fun n h => by rw [h]; decide)

example : congestion.window.Cwnd.rfc3742_ss_inc sampleCwnd 600#u32 ⦃ r => r.1.val = 31 ⦄ :=
  WP.spec_mono (ss_inc_spec _ _) (fun r h => by
    have := congrArg Prod.fst h; simp only at this; rw [this]; decide)

example : congestion.window.Cwnd.eval_fullness sampleCwnd 100#u32 4#u32 25#u32 ⦃ c' => c'.full = true ⦄ :=
  WP.spec_mono (eval_fullness_spec _ _ _ _) (fun c' h => by
    have := congrArg Cwnd.full h; simp only [cwndOf] at this; rw [this]; decide)

example : congestion.vegas.Vegas.can_send sampleVegas = ok true := by
  rw [can_send_spec]; rfl

example : congestion.vegas.Vegas.is_next_cell_sendme sampleVegas = ok true := by
  rw [is_next_cell_sendme_spec]; rfl

example : congestion.vegas.Vegas.data_sent sampleVegas ⦃ v' => v'.inflight_cells.val = 63 ⦄ :=
  WP.spec_mono (data_sent_spec _) (fun v' h => by
    have := congrArg Vegas.inflight h; simp only [vegasOf] at this; rw [this]; decide)

example : congestion.vegas.Vegas.data_received sampleVegas ⦃ r => r.1 = false ⦄ :=
  WP.spec_mono (data_received_spec _ (by decide)) (fun r h => by
    have := congrArg Prod.fst h; simp only at this; rw [this]; decide)

example : congestion.vegas.Vegas.release_acked sampleVegas ⦃ v' => v'.inflight_cells.val = 31 ⦄ :=
  WP.spec_mono (release_acked_spec _) (fun v' h => by
    have := congrArg Vegas.inflight h; simp only [vegasOf] at this; rw [this]; decide)

example : congestion.vegas.Vegas.steady_step { sampleVegas with blocked_on_channel := true } 0#u32
    ⦃ v' => v'.cwnd.value_cells.val = 124 ⦄ :=
  WP.spec_mono (steady_step_spec _ _) (fun v' h => by
    have := congrArg (fun x => x.cwnd.value) h; simp only [vegasOf, cwndOf] at this; rw [this]; decide)

example : congestion.vegas.Vegas.slow_start_step sampleVegas 200#u32
    ⦃ v' => v'.in_slow_start = false ⦄ :=
  WP.spec_mono (slow_start_step_spec _ _ sample_inv) (fun v' h => by
    have := congrArg Vegas.slowStart h; simp only [vegasOf] at this; rw [this]; decide)

example : congestion.vegas.Vegas.reset_counters sampleVegas ⦃ v' => v'.sendmes_per_cwnd.val = 4 ⦄ :=
  WP.spec_mono (reset_counters_spec _ sample_inv) (fun v' h => by
    have := congrArg Vegas.perCwnd h; simp only [vegasOf] at this; rw [this]; decide)

example : congestion.vegas.Vegas.note_channel sampleVegas sampleRtt ⟨true, 0#u32⟩ =
    ok { sampleVegas with sendmes_until_cwnd_update := 0#u32, blocked_on_channel := true } := by
  rw [(note_channel_spec _ _ _).1]; simp [rttOf, sampleRtt, sampleVegas]

example : congestion.vegas.Vegas.update_bdp sampleVegas sampleRtt sampleSignals
    ⦃ v' => v'.bdp_cells.val = 103 ⦄ :=
  WP.spec_mono (update_bdp_spec _ _ _) (fun v' h => by
    have := congrArg Vegas.bdp h.2; simp only [vegasOf] at this; rw [this]; decide)

example : congestion.vegas.Vegas.sendme_received sampleVegas sampleRtt sampleSignals
    .NotDetected ⦃ v' => v'.inflight_cells.val = 31 ⦄ :=
  WP.spec_mono (sendme_received_spec _ _ _ _ sample_inv (fun _ _ _ => by decide))
    (fun v' h => by
      have := congrArg Vegas.inflight h; simp only [vegasOf] at this; rw [this]; decide)

/-- `update_bdp_running`'s premises hold of the sample. -/
example : sampleRtt.clock_stalled = false ∧
    sampleVegas.cwnd.value_cells.val * u32Of (sampleRtt.us_min.map (·.val)) ≤ u32Max := by
  decide

end AnonRpcTor.Proofs.FlowVegas
