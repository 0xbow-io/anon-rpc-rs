/-
`Rtt::update` (`src/congestion/rtt.rs`) is `Spec.RttUpdate.update` (tor-spec
`congestion-control.md`, proposal 324 section 2.1, with Arti's choices named there), on any
window whose `cc_sendme_inc` and `cc_cwnd_inc_rate` are positive.
-/
import AnonRpcTor.Proofs.FlowCc
import AnonRpcTor.Spec.RttUpdate

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.RttUpdate

set_option linter.unusedSimpArgs false

open AnonRpcTor.Spec.RttUpdate AnonRpcTor.Proofs.FlowVegas AnonRpcTor.Proofs.FlowCc

def parOf (p : congestion.params.RttParams) : Params :=
  ⟨p.ewma_cwnd_pct.val, p.ewma_max.val, p.ewma_ss_max.val, p.reset_pct.val⟩

def stOf (r : congestion.rtt.Rtt) : State :=
  ⟨r.us_last.map (·.val), r.us_ewma.map (·.val), r.us_min.map (·.val), r.us_max.map (·.val),
    r.clock_stalled⟩

def stallOf : congestion.rtt.ClockStall → Bool
  | .Detected => true
  | .NotDetected => false

theorem clock_check_spec (r : congestion.rtt.Rtt) (raw : Std.U64) (ss : Bool) :
    congestion.rtt.Rtt.is_clock_stalled r raw ss ⦃ b r' =>
      b = (clockCheck (stOf r) raw.val ss).1 ∧
      r' = { r with clock_stalled := (clockCheck (stOf r) raw.val ss).2 } ⦄ := by
  unfold congestion.rtt.Rtt.is_clock_stalled
  simp only [lift, bind_ok]
  by_cases h0 : raw = 0#u64
  · have : raw.val = 0 := by rw [h0]; rfl
    simp [h0, clockCheck, this]
  · have : raw.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simp [h]))
    simp only [h0, if_false]
    cases hu : r.us_ewma with
    | none =>
      simp [core.option.Option.filter, clockCheck, stOf, hu, this]
      cases r; simp_all
    | some e =>
      cases ss
      · simp only [core.option.Option.filter, bind_ok,
          congestion.rtt.Rtt.is_clock_stalled.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once]
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ite_true]
        have hcc : clockCheck (stOf r) raw.val false = (if e.val * 5000 < raw.val then
            (true, r.clock_stalled) else if raw.val * 5000 < e.val then
            (r.clock_stalled, r.clock_stalled) else (false, false)) := by
          simp [clockCheck, stOf, hu, this, DELTA_DISCREPANCY_RATIO_MAX]
        rw [hcc]
        by_cases ha : e.val * 5000 < raw.val
        · simp only [ha, ite_true]
          step*
          all_goals simp_all [core.convert.num.FromU128U64.from_val_eq]
          cases r; simp_all
        · by_cases hb : raw.val * 5000 < e.val
          · simp only [ha, hb, ite_true, ite_false]
            step*
            all_goals simp_all [core.convert.num.FromU128U64.from_val_eq]
            all_goals (cases r; simp_all)
          · simp only [ha, hb, ite_false]
            step*
            all_goals simp_all [core.convert.num.FromU128U64.from_val_eq]
            all_goals (cases r; simp_all)
      · simp [core.option.Option.filter, clockCheck, stOf, hu, this,
          congestion.rtt.Rtt.is_clock_stalled.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once]
        cases r; simp_all

theorem ewma_n_eq (r : congestion.rtt.Rtt) (ss : Bool) (c : congestion.window.Cwnd)
    (hi : CwndInv c) :
    congestion.rtt.Rtt.ewma_n r ss c ⦃ k =>
      k.val = ewmaN (parOf r.params) ss ((cwndOf c).updateRate false) ∧ k.val < 2 ^ 32 ⦄ := by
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
      congestion.rtt.EWMA_N_MIN, core.cmp.impls.OrdU64.max_val, core.cmp.impls.OrdU64.min_val,
      ewmaN, parOf]
    all_goals scalar_tac
  · simp only [ite_true, bind_ok, WP.spec_ok]
    simp [core.convert.num.FromU64U32.from_val_eq, congestion.rtt.EWMA_N_MIN,
      core.cmp.impls.OrdU64.max_val, ewmaN, parOf]
    scalar_tac

theorem opt_max_eq (a : Option Std.U64) (x : Std.U64) :
    core.cmp.Ord.max.trait_default (core.option.Option.Insts.CoreCmpOrd core.cmp.OrdU64) a (some x)
      ⦃ o => o.map (·.val) = some (maxStep x.val (a.map (·.val))) ⦄ := by
  cases a
  · simp [core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
      core.cmp.PartialOrd.lt_body, core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp,
      maxStep]
  · simp only [maxStep, core.cmp.Ord.max.trait_default, core.cmp.Ord.max.default, core.cmp.Ord.max_body,
      core.option.Option.Insts.CoreCmpOrd, core.option.Option.Insts.CoreCmpPartialOrdOption,
      core.cmp.PartialOrd.lt_body, core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp]
    simp [core.cmp.PartialOrdU64, core.cmp.PartialOrd.lt_body]
    split <;> simp_all [core.cmp.impls.PartialOrdU64.partial_cmp, Nat.compare_eq_lt] <;> omega

theorem u64_sat_sub_val (x y : Std.U64) :
    (core.num.U64.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem try_from_small (x : Std.U128) (h : x.val < 2 ^ 64) :
    ∃ y : Std.U64, U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Ok y) ∧
      y.val = x.val := by
  simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar]
  split
  · exact ⟨_, rfl, by simp; omega⟩
  · rename_i hh; exfalso; apply hh; scalar_tac

theorem try_from_big (x : Std.U128) (h : ¬ x.val < 2 ^ 64) :
    ∃ err, U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x = ok (.Err err) := by
  simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar]
  split
  · rename_i hh; exfalso; apply h; scalar_tac
  · exact ⟨_, rfl⟩

theorem ewma_some_spec (prev raw : Std.U64) (n : Std.U128)
    (hn : 2 ≤ n.val) (hn2 : n.val < 2 ^ 32) :
    (do
        let i2 ← core.convert.num.FromU128U64.from raw * 2#u128
        let i3 ← n - 1#u128
        let i5 ← i3 * core.convert.num.FromU128U64.from prev
        let sum ← i2 + i5
        let i6 ← n + 1#u128
        let i7 ← sum / i6
        let r ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from i7
        ok (core.result.Result.unwrap_or r core.num.U64.MAX)) ⦃ e =>
      e.val = ewmaStep n.val raw.val (some prev.val) ⦄ := by
    have hp : prev.val < 2 ^ 64 := by scalar_tac
    have hr : raw.val < 2 ^ 64 := by scalar_tac
    have hm : (n.val - 1) * prev.val < 2 ^ 96 := by
      have := Nat.mul_lt_mul'' (show n.val - 1 < 2 ^ 32 by omega) hp
      omega
    step*
    all_goals simp_all [core.convert.num.FromU128U64.from_val_eq]
    all_goals try scalar_tac
    have hle := ewmaStep_le n.val raw.val prev.val (by omega)
    simp only [ewmaStep] at hle
    have hlt : (raw.val * 2 + prev.val * (n.val - 1)) / (n.val + 1) < 2 ^ 64 :=
      lt_of_le_of_lt hle (Nat.max_lt.mpr ⟨hr, hp⟩)
    obtain ⟨y, hy, hyv⟩ := try_from_small i7 (by rw [i7_post, Nat.mul_comm (n.val - 1)]; exact hlt)
    rw [hy]
    simp only [bind_ok, WP.spec_ok, core.result.Result.unwrap_or]
    rw [hyv, i7_post, ewmaStep, Nat.mul_comm (n.val - 1)]

/-- `Rtt::update` is `Spec.RttUpdate.update`: the same drop decision and the same estimator
after, on a window whose `cc_sendme_inc` and `cc_cwnd_inc_rate` are positive, with the window's
`CWND_UPDATE_RATE` and whether it is at `cc_cwnd_min`. -/
theorem update_spec (r : congestion.rtt.Rtt) (s n : Std.U64) (ss : Bool)
    (c : congestion.window.Cwnd) (hi : CwndInv c) :
    congestion.rtt.Rtt.update r s n ss c ⦃ y =>
      (stallOf y.1, stOf y.2) = update (parOf r.params) (stOf r) s.val n.val ss
        (decide (c.value_cells.val = c.params.cells_min.val)) ((cwndOf c).updateRate false) ∧
      y.2.params = r.params ⦄ := by
  unfold congestion.rtt.Rtt.update
  simp only [lift, bind_ok]
  step with clock_check_spec as ⟨b, r1, hb, hr1⟩
  subst hr1
  have hraw := u64_sat_sub_val n s
  simp only [update]
  rw [← hraw]
  generalize hcc : clockCheck (stOf r) (core.num.U64.saturating_sub n s).val ss = cc at hb ⊢
  obtain ⟨drop, flag⟩ := cc
  simp only at hb
  subst hb
  cases b
  · simp only [Bool.false_eq_true, ite_false, if_false]
    step with opt_max_eq as ⟨o, ho⟩
    step with ewma_n_eq _ ss c hi as ⟨k, hk, hk32⟩
    have hk2 : 2 ≤ k.val := by rw [hk]; simp [ewmaN]
    have hkv : (core.convert.num.FromU128U64.from k).val = k.val := by
      simp [core.convert.num.FromU128U64.from_val_eq]
    have hcalc : (match r.us_ewma with
        | none => ok (core.num.U64.saturating_sub n s)
        | some previous_us => do
          let i2 ← core.convert.num.FromU128U64.from (core.num.U64.saturating_sub n s) * 2#u128
          let i3 ← core.convert.num.FromU128U64.from k - 1#u128
          let i5 ← i3 * core.convert.num.FromU128U64.from previous_us
          let sum ← i2 + i5
          let i6 ← core.convert.num.FromU128U64.from k + 1#u128
          let i7 ← sum / i6
          let r ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from i7
          ok (core.result.Result.unwrap_or r core.num.U64.MAX)) ⦃ e =>
        e.val = ewmaStep k.val (core.num.U64.saturating_sub n s).val (r.us_ewma.map (·.val)) ⦄ := by
      cases r.us_ewma with
      | none => simp [ewmaStep]
      | some prev =>
        have := ewma_some_spec prev (core.num.U64.saturating_sub n s)
          (core.convert.num.FromU128U64.from k) (by omega) (by omega)
        rw [hkv] at this
        exact this
    refine WP.spec_bind hcalc (fun e he => ?_)
    have hse : (stOf r).ewma = r.us_ewma.map (·.val) := rfl
    have hsm : (stOf r).min = r.us_min.map (·.val) := rfl
    have hsx : (stOf r).max = r.us_max.map (·.val) := rfl
    rw [← hk, hse, ← he, hsm, hsx, ← ho]
    cases hum : r.us_min with
    | none => simp [stOf, stallOf, minStep]
    | some m =>
      simp only [congestion.window.Cwnd.get, congestion.window.Cwnd.cells_min, bind_ok,
        Option.map_some]
      have hemin : (if e < m then some e else some m).map (·.val) = some (Nat.min e.val m.val) := by
        by_cases hlt : e < m
        · have : e.val < m.val := hlt
          simp [hlt]; omega
        · have : ¬ e.val < m.val := hlt
          simp [hlt]; omega
      by_cases hc : c.value_cells = c.params.cells_min
      · have hcv : decide (c.value_cells.val = c.params.cells_min.val) = true := by simp [hc]
        rw [if_pos hc, hcv]
        cases ss
        · simp only [Bool.false_eq_true, ite_false]
          have h1 : (core.cmp.impls.OrdU64.max e m).val < 2 ^ 64 := by scalar_tac
          have h2 : (core.cmp.impls.OrdU64.min e m).val < 2 ^ 64 := by scalar_tac
          have hp' : r.params.reset_pct.val < 2 ^ 32 := by scalar_tac
          have hm1 : r.params.reset_pct.val * (core.cmp.impls.OrdU64.max e m).val < 2 ^ 96 := by
            have := Nat.mul_lt_mul'' hp' h1; omega
          have hm2 : (100 - r.params.reset_pct.val) * (core.cmp.impls.OrdU64.min e m).val <
              2 ^ 96 := by
            have := Nat.mul_lt_mul'' (show 100 - r.params.reset_pct.val < 2 ^ 32 by omega) h2
            omega
          step*
          all_goals first
            | (simp [core.convert.num.FromU128U64.from_val_eq, congestion.rtt.PERCENT]; done)
            | (simp_all [core.convert.num.FromU128U64.from_val_eq,
                core.convert.num.FromU128U32.from_val_eq, congestion.rtt.PERCENT]; scalar_tac)
            | skip
          have hreset : reset.val = r.params.reset_pct.val * Nat.max e.val m.val / 100 +
              (100 - r.params.reset_pct.val) * Nat.min e.val m.val / 100 := by
            rw [reset_post, i7_post, i12_post, i10_post, i5_post]
            simp [core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U32.from_val_eq,
              core.cmp.impls.OrdU64.max_val, core.cmp.impls.OrdU64.min_val, congestion.rtt.PERCENT]
          have hmv : (core.num.U64.MAX).val = U64_MAX := by
            simp [core.num.U64.MAX, U64_MAX, U64.rMax]
          by_cases hfit : reset.val < 2 ^ 64
          · obtain ⟨y, hy, hyv⟩ := try_from_small reset hfit
            rw [hy]
            simp only [bind_ok, WP.spec_ok, core.result.Result.unwrap_or]
            simp only [stOf, stallOf, minStep, parOf, Bool.and_true, Bool.not_false, ite_true,
              Option.map_some, true_and, and_true]
            simp only [State.mk.injEq, true_and, and_true, Option.some.injEq]
            rw [hyv, hreset]
            rw [hreset] at hfit
            simp only [U64_MAX]
            exact (Nat.min_eq_left (Nat.le_pred_of_lt hfit)).symm
          · obtain ⟨err, hy⟩ := try_from_big reset hfit
            rw [hy]
            simp only [bind_ok, WP.spec_ok, core.result.Result.unwrap_or]
            simp only [stOf, stallOf, minStep, parOf, Bool.and_true, Bool.not_false, ite_true,
              Option.map_some, true_and, and_true]
            simp only [State.mk.injEq, true_and, and_true, Option.some.injEq]
            rw [hmv]
            rw [hreset] at hfit
            simp only [U64_MAX]
            exact (Nat.min_eq_right (Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_not_lt hfit))).symm
        · simp only [ite_true]
          by_cases hlt : e < m
          · simp only [hlt, ite_true, WP.spec_ok]
            simp [stOf, stallOf, minStep, hum]
            have : e.val < m.val := hlt
            omega
          · simp only [hlt, ite_false, WP.spec_ok]
            simp [stOf, stallOf, minStep, hum]
            have : ¬ e.val < m.val := hlt
            omega
      · have hcv : decide (c.value_cells.val = c.params.cells_min.val) = false := by
          simp; intro h; exact hc (UScalar.eq_of_val_eq h)
        rw [if_neg hc, hcv]
        by_cases hlt : e < m
        · simp only [hlt, ite_true, WP.spec_ok]
          simp [stOf, stallOf, minStep, hum]
          have : e.val < m.val := hlt
          omega
        · simp only [hlt, ite_false, WP.spec_ok]
          simp [stOf, stallOf, minStep, hum]
          have : ¬ e.val < m.val := hlt
          omega
  · simp [stOf, stallOf]

/-- `update_spec`'s premise holds of the consensus defaults (`cc_sendme_inc` 31,
`cc_cwnd_inc_rate` 1). -/
example : CwndInv (congestion.window.Cwnd.mk
    (congestion.params.CwndParams.mk 124#u32 100#u32 31#u32 1#u32 124#u32 2147483647#u32 31#u8)
    124#u32 false) :=
  ⟨by decide +kernel, by decide +kernel⟩

end AnonRpcTor.Proofs.RttUpdate
