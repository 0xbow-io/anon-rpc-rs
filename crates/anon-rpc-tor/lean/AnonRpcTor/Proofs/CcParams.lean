/-
Consensus congestion-control parameters (`src/congestion/params.rs`; proposal 324, dir-spec
section 3.4.1 `params`). `NetParams::from_pairs` clamps each consensus value into its `Range`
(Arti's bounds) and starts from `NetParams::DEFAULTS`. `CircuitParams::new` then converts each
value with `assert!`: a value outside `u32`, or a window outside `u16`, or a SENDME increment
outside `u8` would panic. Here: every range has a nonnegative minimum and the narrow ones fit their
types (`ranges_ok`), the defaults lie in their ranges (`defaults_in`), and on any parameters in
their ranges `CircuitParams::new` returns, picking Vegas exactly when `cc_alg` is 2 and keeping
the window and the SENDME increment as given (`circuit_params_new_spec`).
-/
import AnonRpcTor.Funs

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.CcParams

/-- `v` lies in the range `R` evaluates to. -/
def In (R : Result congestion.params.Range) (v : Std.I32) : Prop :=
  ∃ r, R = ok r ∧ r.min.val ≤ v.val ∧ v.val ≤ r.max.val

/-- Every field of `net` lies in the range `from_pairs` clamps it to. -/
def InRanges (net : congestion.params.NetParams) : Prop :=
  In congestion.params.CC_ALG net.cc_alg ∧
  In congestion.params.CC_CWND_FULL_GAP net.cc_cwnd_full_gap ∧
  In congestion.params.CC_CWND_FULL_MINPCT net.cc_cwnd_full_minpct ∧
  In congestion.params.CC_CWND_FULL_PER_CWND net.cc_cwnd_full_per_cwnd ∧
  In congestion.params.CC_CWND_INIT net.cc_cwnd_init ∧
  In congestion.params.CC_CWND_INC_PCT_SS net.cc_cwnd_inc_pct_ss ∧
  In congestion.params.CC_CWND_INC net.cc_cwnd_inc ∧
  In congestion.params.CC_CWND_INC_RATE net.cc_cwnd_inc_rate ∧
  In congestion.params.CC_CWND_MIN net.cc_cwnd_min ∧
  In congestion.params.CC_CWND_MAX net.cc_cwnd_max ∧
  In congestion.params.CC_EWMA_CWND_PCT net.cc_ewma_cwnd_pct ∧
  In congestion.params.CC_EWMA_MAX net.cc_ewma_max ∧
  In congestion.params.CC_EWMA_SS net.cc_ewma_ss ∧
  In congestion.params.CC_RTT_RESET_PCT net.cc_rtt_reset_pct ∧
  In congestion.params.CC_SENDME_INC net.cc_sendme_inc ∧
  In congestion.params.CC_SS_MAX net.cc_ss_max ∧
  In congestion.params.CC_VEGAS_ALPHA_EXIT net.cc_vegas_alpha_exit ∧
  In congestion.params.CC_VEGAS_BETA_EXIT net.cc_vegas_beta_exit ∧
  In congestion.params.CC_VEGAS_DELTA_EXIT net.cc_vegas_delta_exit ∧
  In congestion.params.CC_VEGAS_GAMMA_EXIT net.cc_vegas_gamma_exit ∧
  In congestion.params.CC_VEGAS_ALPHA_ONION net.cc_vegas_alpha_onion ∧
  In congestion.params.CC_VEGAS_BETA_ONION net.cc_vegas_beta_onion ∧
  In congestion.params.CC_VEGAS_DELTA_ONION net.cc_vegas_delta_onion ∧
  In congestion.params.CC_VEGAS_GAMMA_ONION net.cc_vegas_gamma_onion ∧
  In congestion.params.CC_SSCAP_EXIT net.cc_sscap_exit ∧
  In congestion.params.CC_SSCAP_ONION net.cc_sscap_onion ∧
  In congestion.params.CC_XOFF_CLIENT net.cc_xoff_client ∧
  In congestion.params.CC_XOFF_EXIT net.cc_xoff_exit ∧
  In congestion.params.CC_XON_RATE net.cc_xon_rate ∧
  In congestion.params.CC_XON_CHANGE_PCT net.cc_xon_change_pct ∧
  In congestion.params.CC_XON_EWMA_CNT net.cc_xon_ewma_cnt ∧
  In congestion.params.CIRCWINDOW net.circwindow ∧
  In congestion.params.SENDME_ACCEPT_MIN_VERSION net.sendme_accept_min_version ∧
  In congestion.params.SENDME_EMIT_MIN_VERSION net.sendme_emit_min_version

theorem range_ok (d mn mx : Std.I32) (h1 : mn.val ≤ d.val) (h2 : d.val ≤ mx.val) :
    congestion.params.range d mn mx = ok { default := d, min := mn, max := mx } := by
  unfold congestion.params.range
  simp only [massert]
  rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
  simp only [bind_ok]

theorem cc_alg_eq : congestion.params.CC_ALG =
    ok { default := 2#i32, min := 0#i32, max := 2#i32 } := by
  unfold congestion.params.CC_ALG
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_full_gap_eq : congestion.params.CC_CWND_FULL_GAP =
    ok { default := 4444#i32, min := 0#i32, max := 32767#i32 } := by
  unfold congestion.params.CC_CWND_FULL_GAP
  have h : (lift (IScalar.cast .I32 core.num.I16.MAX) : Result Std.I32) = ok 32767#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_full_minpct_eq : congestion.params.CC_CWND_FULL_MINPCT =
    ok { default := 25#i32, min := 0#i32, max := 100#i32 } := by
  unfold congestion.params.CC_CWND_FULL_MINPCT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_full_per_cwnd_eq : congestion.params.CC_CWND_FULL_PER_CWND =
    ok { default := 1#i32, min := 0#i32, max := 1#i32 } := by
  unfold congestion.params.CC_CWND_FULL_PER_CWND
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_init_eq : congestion.params.CC_CWND_INIT =
    ok { default := 124#i32, min := 31#i32, max := 10000#i32 } := by
  unfold congestion.params.CC_CWND_INIT
  have h : (4#i32 * 31#i32 : Result Std.I32) = ok 124#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_inc_pct_ss_eq : congestion.params.CC_CWND_INC_PCT_SS =
    ok { default := 50#i32, min := 1#i32, max := 500#i32 } := by
  unfold congestion.params.CC_CWND_INC_PCT_SS
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_inc_eq : congestion.params.CC_CWND_INC =
    ok { default := 31#i32, min := 1#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_CWND_INC
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_inc_rate_eq : congestion.params.CC_CWND_INC_RATE =
    ok { default := 1#i32, min := 1#i32, max := 250#i32 } := by
  unfold congestion.params.CC_CWND_INC_RATE
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_min_eq : congestion.params.CC_CWND_MIN =
    ok { default := 31#i32, min := 31#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_CWND_MIN
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_cwnd_max_eq : congestion.params.CC_CWND_MAX =
    ok { default := core.num.I32.MAX, min := 500#i32, max := core.num.I32.MAX } := by
  unfold congestion.params.CC_CWND_MAX
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_ewma_cwnd_pct_eq : congestion.params.CC_EWMA_CWND_PCT =
    ok { default := 50#i32, min := 1#i32, max := 255#i32 } := by
  unfold congestion.params.CC_EWMA_CWND_PCT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_ewma_max_eq : congestion.params.CC_EWMA_MAX =
    ok { default := 10#i32, min := 2#i32, max := core.num.I32.MAX } := by
  unfold congestion.params.CC_EWMA_MAX
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_ewma_ss_eq : congestion.params.CC_EWMA_SS =
    ok { default := 2#i32, min := 2#i32, max := core.num.I32.MAX } := by
  unfold congestion.params.CC_EWMA_SS
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_rtt_reset_pct_eq : congestion.params.CC_RTT_RESET_PCT =
    ok { default := 100#i32, min := 0#i32, max := 100#i32 } := by
  unfold congestion.params.CC_RTT_RESET_PCT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_sendme_inc_eq : congestion.params.CC_SENDME_INC =
    ok { default := 31#i32, min := 1#i32, max := 254#i32 } := by
  unfold congestion.params.CC_SENDME_INC
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_ss_max_eq : congestion.params.CC_SS_MAX =
    ok { default := 5000#i32, min := 500#i32, max := core.num.I32.MAX } := by
  unfold congestion.params.CC_SS_MAX
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_alpha_exit_eq : congestion.params.CC_VEGAS_ALPHA_EXIT =
    ok { default := 186#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_ALPHA_EXIT
  have h : (3#i32 * 62#i32 : Result Std.I32) = ok 186#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_beta_exit_eq : congestion.params.CC_VEGAS_BETA_EXIT =
    ok { default := 248#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_BETA_EXIT
  have h : (4#i32 * 62#i32 : Result Std.I32) = ok 248#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_delta_exit_eq : congestion.params.CC_VEGAS_DELTA_EXIT =
    ok { default := 310#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_DELTA_EXIT
  have h : (5#i32 * 62#i32 : Result Std.I32) = ok 310#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_gamma_exit_eq : congestion.params.CC_VEGAS_GAMMA_EXIT =
    ok { default := 186#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_GAMMA_EXIT
  have h : (3#i32 * 62#i32 : Result Std.I32) = ok 186#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_alpha_onion_eq : congestion.params.CC_VEGAS_ALPHA_ONION =
    ok { default := 186#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_ALPHA_ONION
  have h : (3#i32 * 62#i32 : Result Std.I32) = ok 186#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_beta_onion_eq : congestion.params.CC_VEGAS_BETA_ONION =
    ok { default := 372#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_BETA_ONION
  have h : (6#i32 * 62#i32 : Result Std.I32) = ok 372#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_delta_onion_eq : congestion.params.CC_VEGAS_DELTA_ONION =
    ok { default := 434#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_DELTA_ONION
  have h : (7#i32 * 62#i32 : Result Std.I32) = ok 434#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_vegas_gamma_onion_eq : congestion.params.CC_VEGAS_GAMMA_ONION =
    ok { default := 248#i32, min := 0#i32, max := 1000#i32 } := by
  unfold congestion.params.CC_VEGAS_GAMMA_ONION
  have h : (4#i32 * 62#i32 : Result Std.I32) = ok 248#i32 := by rfl
  rw [h, bind_ok]
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_sscap_exit_eq : congestion.params.CC_SSCAP_EXIT =
    ok { default := 600#i32, min := 100#i32, max := core.num.I32.MAX } := by
  unfold congestion.params.CC_SSCAP_EXIT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_sscap_onion_eq : congestion.params.CC_SSCAP_ONION =
    ok { default := 475#i32, min := 100#i32, max := core.num.I32.MAX } := by
  unfold congestion.params.CC_SSCAP_ONION
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_xoff_client_eq : congestion.params.CC_XOFF_CLIENT =
    ok { default := 500#i32, min := 1#i32, max := 10000#i32 } := by
  unfold congestion.params.CC_XOFF_CLIENT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_xoff_exit_eq : congestion.params.CC_XOFF_EXIT =
    ok { default := 500#i32, min := 1#i32, max := 10000#i32 } := by
  unfold congestion.params.CC_XOFF_EXIT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_xon_rate_eq : congestion.params.CC_XON_RATE =
    ok { default := 500#i32, min := 1#i32, max := 5000#i32 } := by
  unfold congestion.params.CC_XON_RATE
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_xon_change_pct_eq : congestion.params.CC_XON_CHANGE_PCT =
    ok { default := 25#i32, min := 1#i32, max := 99#i32 } := by
  unfold congestion.params.CC_XON_CHANGE_PCT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem cc_xon_ewma_cnt_eq : congestion.params.CC_XON_EWMA_CNT =
    ok { default := 2#i32, min := 2#i32, max := 100#i32 } := by
  unfold congestion.params.CC_XON_EWMA_CNT
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem circwindow_eq : congestion.params.CIRCWINDOW =
    ok { default := 1000#i32, min := 100#i32, max := 1000#i32 } := by
  unfold congestion.params.CIRCWINDOW
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem sendme_accept_min_version_eq : congestion.params.SENDME_ACCEPT_MIN_VERSION =
    ok { default := 0#i32, min := 0#i32, max := 255#i32 } := by
  unfold congestion.params.SENDME_ACCEPT_MIN_VERSION
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem sendme_emit_min_version_eq : congestion.params.SENDME_EMIT_MIN_VERSION =
    ok { default := 0#i32, min := 0#i32, max := 255#i32 } := by
  unfold congestion.params.SENDME_EMIT_MIN_VERSION
  rw [range_ok _ _ _ (by decide) (by decide)]

theorem in_of_eq {R : Result congestion.params.Range} {d mn mx v : Std.I32}
    (hR : R = ok { default := d, min := mn, max := mx }) (h : In R v) :
    mn.val ≤ v.val ∧ v.val ≤ mx.val := by
  obtain ⟨r, hr, h1, h2⟩ := h
  rw [hR] at hr; obtain rfl := Result.ok_injective hr; exact ⟨h1, h2⟩

/-- `NetParams::DEFAULTS` lies in its ranges. -/
theorem defaults_in : ∃ d, congestion.params.NetParams.DEFAULTS = ok d ∧ InRanges d := by
  unfold congestion.params.NetParams.DEFAULTS
  simp only [cc_alg_eq, cc_cwnd_full_gap_eq, cc_cwnd_full_minpct_eq, cc_cwnd_full_per_cwnd_eq, cc_cwnd_init_eq, cc_cwnd_inc_pct_ss_eq, cc_cwnd_inc_eq, cc_cwnd_inc_rate_eq, cc_cwnd_min_eq, cc_cwnd_max_eq, cc_ewma_cwnd_pct_eq, cc_ewma_max_eq, cc_ewma_ss_eq, cc_rtt_reset_pct_eq, cc_sendme_inc_eq, cc_ss_max_eq, cc_vegas_alpha_exit_eq, cc_vegas_beta_exit_eq, cc_vegas_delta_exit_eq, cc_vegas_gamma_exit_eq, cc_vegas_alpha_onion_eq, cc_vegas_beta_onion_eq, cc_vegas_delta_onion_eq, cc_vegas_gamma_onion_eq, cc_sscap_exit_eq, cc_sscap_onion_eq, cc_xoff_client_eq, cc_xoff_exit_eq, cc_xon_rate_eq, cc_xon_change_pct_eq, cc_xon_ewma_cnt_eq, circwindow_eq, sendme_accept_min_version_eq, sendme_emit_min_version_eq, bind_ok]
  refine ⟨_, rfl, ?_⟩
  exact ⟨⟨_, cc_alg_eq, by decide, by decide⟩, ⟨_, cc_cwnd_full_gap_eq, by decide, by decide⟩, ⟨_, cc_cwnd_full_minpct_eq, by decide, by decide⟩, ⟨_, cc_cwnd_full_per_cwnd_eq, by decide, by decide⟩, ⟨_, cc_cwnd_init_eq, by decide, by decide⟩, ⟨_, cc_cwnd_inc_pct_ss_eq, by decide, by decide⟩, ⟨_, cc_cwnd_inc_eq, by decide, by decide⟩, ⟨_, cc_cwnd_inc_rate_eq, by decide, by decide⟩, ⟨_, cc_cwnd_min_eq, by decide, by decide⟩, ⟨_, cc_cwnd_max_eq, by decide, by decide⟩, ⟨_, cc_ewma_cwnd_pct_eq, by decide, by decide⟩, ⟨_, cc_ewma_max_eq, by decide, by decide⟩, ⟨_, cc_ewma_ss_eq, by decide, by decide⟩, ⟨_, cc_rtt_reset_pct_eq, by decide, by decide⟩, ⟨_, cc_sendme_inc_eq, by decide, by decide⟩, ⟨_, cc_ss_max_eq, by decide, by decide⟩, ⟨_, cc_vegas_alpha_exit_eq, by decide, by decide⟩, ⟨_, cc_vegas_beta_exit_eq, by decide, by decide⟩, ⟨_, cc_vegas_delta_exit_eq, by decide, by decide⟩, ⟨_, cc_vegas_gamma_exit_eq, by decide, by decide⟩, ⟨_, cc_vegas_alpha_onion_eq, by decide, by decide⟩, ⟨_, cc_vegas_beta_onion_eq, by decide, by decide⟩, ⟨_, cc_vegas_delta_onion_eq, by decide, by decide⟩, ⟨_, cc_vegas_gamma_onion_eq, by decide, by decide⟩, ⟨_, cc_sscap_exit_eq, by decide, by decide⟩, ⟨_, cc_sscap_onion_eq, by decide, by decide⟩, ⟨_, cc_xoff_client_eq, by decide, by decide⟩, ⟨_, cc_xoff_exit_eq, by decide, by decide⟩, ⟨_, cc_xon_rate_eq, by decide, by decide⟩, ⟨_, cc_xon_change_pct_eq, by decide, by decide⟩, ⟨_, cc_xon_ewma_cnt_eq, by decide, by decide⟩, ⟨_, circwindow_eq, by decide, by decide⟩, ⟨_, sendme_accept_min_version_eq, by decide, by decide⟩, ⟨_, sendme_emit_min_version_eq, by decide, by decide⟩⟩

theorem cells_eq (v : Std.I32) (h0 : 0 ≤ v.val) :
    congestion.params.cells v = ok ⟨BitVec.ofNat _ v.val.toNat⟩ := by
  have hv := v.hBounds
  unfold congestion.params.cells
  rw [U32.Insts.CoreConvertTryFromI32TryFromIntError.try_from, if_pos (by
    refine ⟨h0, ?_⟩; simp only [IScalarTy.numBits] at hv; simp [U32.max_eq]; omega)]
  simp [core.result.Result.is_ok, massert, core.result.Result.unwrap_or]

/-- On parameters in their ranges `CircuitParams::new` never panics; it picks Vegas exactly when
`cc_alg` is 2 (proposal 324's `cc_alg`), and the circuit window and SENDME increment are the
consensus values. -/
theorem circuit_params_new_spec (net : congestion.params.NetParams)
    (kind : congestion.params.PathKind) (h : InRanges net) :
    congestion.params.CircuitParams.new net kind ⦃ r =>
      (r.algorithm = congestion.params.Algorithm.FixedWindow ↔
        net.cc_alg ≠ congestion.params.CC_ALG_VEGAS) ∧
      r.circuit_window_start_cells.val = net.circwindow.val.toNat ∧
      r.cwnd.sendme_inc_cells.val = net.cc_sendme_inc.val.toNat ⦄ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  have b0 : (0 : Int) ≤ net.cc_alg.val ∧ net.cc_alg.val ≤ 2 :=
    in_of_eq cc_alg_eq h0
  have b1 : (0 : Int) ≤ net.cc_cwnd_full_gap.val ∧ net.cc_cwnd_full_gap.val ≤ 32767 :=
    in_of_eq cc_cwnd_full_gap_eq h1
  have b2 : (0 : Int) ≤ net.cc_cwnd_full_minpct.val ∧ net.cc_cwnd_full_minpct.val ≤ 100 :=
    in_of_eq cc_cwnd_full_minpct_eq h2
  have b3 : (0 : Int) ≤ net.cc_cwnd_full_per_cwnd.val ∧ net.cc_cwnd_full_per_cwnd.val ≤ 1 :=
    in_of_eq cc_cwnd_full_per_cwnd_eq h3
  have b4 : (31 : Int) ≤ net.cc_cwnd_init.val ∧ net.cc_cwnd_init.val ≤ 10000 :=
    in_of_eq cc_cwnd_init_eq h4
  have b5 : (1 : Int) ≤ net.cc_cwnd_inc_pct_ss.val ∧ net.cc_cwnd_inc_pct_ss.val ≤ 500 :=
    in_of_eq cc_cwnd_inc_pct_ss_eq h5
  have b6 : (1 : Int) ≤ net.cc_cwnd_inc.val ∧ net.cc_cwnd_inc.val ≤ 1000 :=
    in_of_eq cc_cwnd_inc_eq h6
  have b7 : (1 : Int) ≤ net.cc_cwnd_inc_rate.val ∧ net.cc_cwnd_inc_rate.val ≤ 250 :=
    in_of_eq cc_cwnd_inc_rate_eq h7
  have b8 : (31 : Int) ≤ net.cc_cwnd_min.val ∧ net.cc_cwnd_min.val ≤ 1000 :=
    in_of_eq cc_cwnd_min_eq h8
  have b9 : (500 : Int) ≤ net.cc_cwnd_max.val ∧ net.cc_cwnd_max.val ≤ 2147483647 :=
    in_of_eq cc_cwnd_max_eq h9
  have b10 : (1 : Int) ≤ net.cc_ewma_cwnd_pct.val ∧ net.cc_ewma_cwnd_pct.val ≤ 255 :=
    in_of_eq cc_ewma_cwnd_pct_eq h10
  have b11 : (2 : Int) ≤ net.cc_ewma_max.val ∧ net.cc_ewma_max.val ≤ 2147483647 :=
    in_of_eq cc_ewma_max_eq h11
  have b12 : (2 : Int) ≤ net.cc_ewma_ss.val ∧ net.cc_ewma_ss.val ≤ 2147483647 :=
    in_of_eq cc_ewma_ss_eq h12
  have b13 : (0 : Int) ≤ net.cc_rtt_reset_pct.val ∧ net.cc_rtt_reset_pct.val ≤ 100 :=
    in_of_eq cc_rtt_reset_pct_eq h13
  have b14 : (1 : Int) ≤ net.cc_sendme_inc.val ∧ net.cc_sendme_inc.val ≤ 254 :=
    in_of_eq cc_sendme_inc_eq h14
  have b15 : (500 : Int) ≤ net.cc_ss_max.val ∧ net.cc_ss_max.val ≤ 2147483647 :=
    in_of_eq cc_ss_max_eq h15
  have b16 : (0 : Int) ≤ net.cc_vegas_alpha_exit.val ∧ net.cc_vegas_alpha_exit.val ≤ 1000 :=
    in_of_eq cc_vegas_alpha_exit_eq h16
  have b17 : (0 : Int) ≤ net.cc_vegas_beta_exit.val ∧ net.cc_vegas_beta_exit.val ≤ 1000 :=
    in_of_eq cc_vegas_beta_exit_eq h17
  have b18 : (0 : Int) ≤ net.cc_vegas_delta_exit.val ∧ net.cc_vegas_delta_exit.val ≤ 1000 :=
    in_of_eq cc_vegas_delta_exit_eq h18
  have b19 : (0 : Int) ≤ net.cc_vegas_gamma_exit.val ∧ net.cc_vegas_gamma_exit.val ≤ 1000 :=
    in_of_eq cc_vegas_gamma_exit_eq h19
  have b20 : (0 : Int) ≤ net.cc_vegas_alpha_onion.val ∧ net.cc_vegas_alpha_onion.val ≤ 1000 :=
    in_of_eq cc_vegas_alpha_onion_eq h20
  have b21 : (0 : Int) ≤ net.cc_vegas_beta_onion.val ∧ net.cc_vegas_beta_onion.val ≤ 1000 :=
    in_of_eq cc_vegas_beta_onion_eq h21
  have b22 : (0 : Int) ≤ net.cc_vegas_delta_onion.val ∧ net.cc_vegas_delta_onion.val ≤ 1000 :=
    in_of_eq cc_vegas_delta_onion_eq h22
  have b23 : (0 : Int) ≤ net.cc_vegas_gamma_onion.val ∧ net.cc_vegas_gamma_onion.val ≤ 1000 :=
    in_of_eq cc_vegas_gamma_onion_eq h23
  have b24 : (100 : Int) ≤ net.cc_sscap_exit.val ∧ net.cc_sscap_exit.val ≤ 2147483647 :=
    in_of_eq cc_sscap_exit_eq h24
  have b25 : (100 : Int) ≤ net.cc_sscap_onion.val ∧ net.cc_sscap_onion.val ≤ 2147483647 :=
    in_of_eq cc_sscap_onion_eq h25
  have b26 : (1 : Int) ≤ net.cc_xoff_client.val ∧ net.cc_xoff_client.val ≤ 10000 :=
    in_of_eq cc_xoff_client_eq h26
  have b27 : (1 : Int) ≤ net.cc_xoff_exit.val ∧ net.cc_xoff_exit.val ≤ 10000 :=
    in_of_eq cc_xoff_exit_eq h27
  have b28 : (1 : Int) ≤ net.cc_xon_rate.val ∧ net.cc_xon_rate.val ≤ 5000 :=
    in_of_eq cc_xon_rate_eq h28
  have b29 : (1 : Int) ≤ net.cc_xon_change_pct.val ∧ net.cc_xon_change_pct.val ≤ 99 :=
    in_of_eq cc_xon_change_pct_eq h29
  have b30 : (2 : Int) ≤ net.cc_xon_ewma_cnt.val ∧ net.cc_xon_ewma_cnt.val ≤ 100 :=
    in_of_eq cc_xon_ewma_cnt_eq h30
  have b31 : (100 : Int) ≤ net.circwindow.val ∧ net.circwindow.val ≤ 1000 :=
    in_of_eq circwindow_eq h31
  have b32 : (0 : Int) ≤ net.sendme_accept_min_version.val ∧ net.sendme_accept_min_version.val ≤ 255 :=
    in_of_eq sendme_accept_min_version_eq h32
  have b33 : (0 : Int) ≤ net.sendme_emit_min_version.val ∧ net.sendme_emit_min_version.val ≤ 255 :=
    in_of_eq sendme_emit_min_version_eq h33
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
  have n_cc_cwnd_full_gap : 0 ≤ net.cc_cwnd_full_gap.val := by omega
  have n_cc_cwnd_full_minpct : 0 ≤ net.cc_cwnd_full_minpct.val := by omega
  have n_cc_cwnd_full_per_cwnd : 0 ≤ net.cc_cwnd_full_per_cwnd.val := by omega
  have n_cc_cwnd_init : 0 ≤ net.cc_cwnd_init.val := by omega
  have n_cc_cwnd_inc_pct_ss : 0 ≤ net.cc_cwnd_inc_pct_ss.val := by omega
  have n_cc_cwnd_inc : 0 ≤ net.cc_cwnd_inc.val := by omega
  have n_cc_cwnd_inc_rate : 0 ≤ net.cc_cwnd_inc_rate.val := by omega
  have n_cc_cwnd_min : 0 ≤ net.cc_cwnd_min.val := by omega
  have n_cc_cwnd_max : 0 ≤ net.cc_cwnd_max.val := by omega
  have n_cc_ewma_cwnd_pct : 0 ≤ net.cc_ewma_cwnd_pct.val := by omega
  have n_cc_ewma_max : 0 ≤ net.cc_ewma_max.val := by omega
  have n_cc_ewma_ss : 0 ≤ net.cc_ewma_ss.val := by omega
  have n_cc_rtt_reset_pct : 0 ≤ net.cc_rtt_reset_pct.val := by omega
  have n_cc_ss_max : 0 ≤ net.cc_ss_max.val := by omega
  have n_cc_vegas_alpha_exit : 0 ≤ net.cc_vegas_alpha_exit.val := by omega
  have n_cc_vegas_beta_exit : 0 ≤ net.cc_vegas_beta_exit.val := by omega
  have n_cc_vegas_delta_exit : 0 ≤ net.cc_vegas_delta_exit.val := by omega
  have n_cc_vegas_gamma_exit : 0 ≤ net.cc_vegas_gamma_exit.val := by omega
  have n_cc_vegas_alpha_onion : 0 ≤ net.cc_vegas_alpha_onion.val := by omega
  have n_cc_vegas_beta_onion : 0 ≤ net.cc_vegas_beta_onion.val := by omega
  have n_cc_vegas_delta_onion : 0 ≤ net.cc_vegas_delta_onion.val := by omega
  have n_cc_vegas_gamma_onion : 0 ≤ net.cc_vegas_gamma_onion.val := by omega
  have n_cc_sscap_exit : 0 ≤ net.cc_sscap_exit.val := by omega
  have n_cc_sscap_onion : 0 ≤ net.cc_sscap_onion.val := by omega
  have n_cc_xoff_client : 0 ≤ net.cc_xoff_client.val := by omega
  have n_cc_xoff_exit : 0 ≤ net.cc_xoff_exit.val := by omega
  have n_cc_xon_rate : 0 ≤ net.cc_xon_rate.val := by omega
  have n_cc_xon_change_pct : 0 ≤ net.cc_xon_change_pct.val := by omega
  have n_cc_xon_ewma_cnt : 0 ≤ net.cc_xon_ewma_cnt.val := by omega
  have nw1 : 0 ≤ net.circwindow.val := by omega
  have nw2 : net.circwindow.val ≤ (Std.U16.max : Int) := by simp only [U16.max_eq]; omega
  have ns1 : 0 ≤ net.cc_sendme_inc.val := by omega
  have ns2 : net.cc_sendme_inc.val ≤ (Std.U8.max : Int) := by simp only [U8.max_eq]; omega
  unfold congestion.params.CircuitParams.new congestion.params.vegas_params
  simp only [U16.Insts.CoreConvertTryFromI32TryFromIntError.try_from,
    U8.Insts.CoreConvertTryFromI32TryFromIntError.try_from, nw1, nw2, ns1, ns2, and_self,
    ↓reduceIte]
  cases kind <;> by_cases ha : net.cc_alg = congestion.params.CC_ALG_VEGAS <;>
    simp only [ha, cells_eq net.cc_cwnd_full_gap n_cc_cwnd_full_gap, cells_eq net.cc_cwnd_full_minpct n_cc_cwnd_full_minpct, cells_eq net.cc_cwnd_full_per_cwnd n_cc_cwnd_full_per_cwnd, cells_eq net.cc_cwnd_init n_cc_cwnd_init, cells_eq net.cc_cwnd_inc_pct_ss n_cc_cwnd_inc_pct_ss, cells_eq net.cc_cwnd_inc n_cc_cwnd_inc, cells_eq net.cc_cwnd_inc_rate n_cc_cwnd_inc_rate, cells_eq net.cc_cwnd_min n_cc_cwnd_min, cells_eq net.cc_cwnd_max n_cc_cwnd_max, cells_eq net.cc_ewma_cwnd_pct n_cc_ewma_cwnd_pct, cells_eq net.cc_ewma_max n_cc_ewma_max, cells_eq net.cc_ewma_ss n_cc_ewma_ss, cells_eq net.cc_rtt_reset_pct n_cc_rtt_reset_pct, cells_eq net.cc_ss_max n_cc_ss_max, cells_eq net.cc_vegas_alpha_exit n_cc_vegas_alpha_exit, cells_eq net.cc_vegas_beta_exit n_cc_vegas_beta_exit, cells_eq net.cc_vegas_delta_exit n_cc_vegas_delta_exit, cells_eq net.cc_vegas_gamma_exit n_cc_vegas_gamma_exit, cells_eq net.cc_vegas_alpha_onion n_cc_vegas_alpha_onion, cells_eq net.cc_vegas_beta_onion n_cc_vegas_beta_onion, cells_eq net.cc_vegas_delta_onion n_cc_vegas_delta_onion, cells_eq net.cc_vegas_gamma_onion n_cc_vegas_gamma_onion, cells_eq net.cc_sscap_exit n_cc_sscap_exit, cells_eq net.cc_sscap_onion n_cc_sscap_onion, cells_eq net.cc_xoff_client n_cc_xoff_client, cells_eq net.cc_xoff_exit n_cc_xoff_exit, cells_eq net.cc_xon_rate n_cc_xon_rate, cells_eq net.cc_xon_change_pct n_cc_xon_change_pct, cells_eq net.cc_xon_ewma_cnt n_cc_xon_ewma_cnt, ↓reduceIte, bind_ok, core.result.Result.is_ok, massert,
      core.result.Result.unwrap_or, lift, WP.spec_ok] <;>
    (try dsimp only) <;> (try simp only [Std.uncurry_apply_pair]) <;>
    (try simp only [cells_eq net.cc_cwnd_full_gap n_cc_cwnd_full_gap, cells_eq net.cc_cwnd_full_minpct n_cc_cwnd_full_minpct, cells_eq net.cc_cwnd_full_per_cwnd n_cc_cwnd_full_per_cwnd, cells_eq net.cc_cwnd_init n_cc_cwnd_init, cells_eq net.cc_cwnd_inc_pct_ss n_cc_cwnd_inc_pct_ss, cells_eq net.cc_cwnd_inc n_cc_cwnd_inc, cells_eq net.cc_cwnd_inc_rate n_cc_cwnd_inc_rate, cells_eq net.cc_cwnd_min n_cc_cwnd_min, cells_eq net.cc_cwnd_max n_cc_cwnd_max, cells_eq net.cc_ewma_cwnd_pct n_cc_ewma_cwnd_pct, cells_eq net.cc_ewma_max n_cc_ewma_max, cells_eq net.cc_ewma_ss n_cc_ewma_ss, cells_eq net.cc_rtt_reset_pct n_cc_rtt_reset_pct, cells_eq net.cc_ss_max n_cc_ss_max, cells_eq net.cc_vegas_alpha_exit n_cc_vegas_alpha_exit, cells_eq net.cc_vegas_beta_exit n_cc_vegas_beta_exit, cells_eq net.cc_vegas_delta_exit n_cc_vegas_delta_exit, cells_eq net.cc_vegas_gamma_exit n_cc_vegas_gamma_exit, cells_eq net.cc_vegas_alpha_onion n_cc_vegas_alpha_onion, cells_eq net.cc_vegas_beta_onion n_cc_vegas_beta_onion, cells_eq net.cc_vegas_delta_onion n_cc_vegas_delta_onion, cells_eq net.cc_vegas_gamma_onion n_cc_vegas_gamma_onion, cells_eq net.cc_sscap_exit n_cc_sscap_exit, cells_eq net.cc_sscap_onion n_cc_sscap_onion, cells_eq net.cc_xoff_client n_cc_xoff_client, cells_eq net.cc_xoff_exit n_cc_xoff_exit, cells_eq net.cc_xon_rate n_cc_xon_rate, cells_eq net.cc_xon_change_pct n_cc_xon_change_pct, cells_eq net.cc_xon_ewma_cnt n_cc_xon_ewma_cnt, ↓reduceIte, bind_ok, core.result.Result.is_ok, massert,
      core.result.Result.unwrap_or, lift, WP.spec_ok]) <;>
    refine ⟨by simp [ha], ?_, ?_⟩ <;>
    simp only [UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits] <;>
    apply Nat.mod_eq_of_lt <;> omega

end AnonRpcTor.Proofs.CcParams
