/-
`congestion::flow`'s XON and XOFF (`xon_kilobytes`, `parse_xoff`, `bytes_per_s`,
`encode_kilobytes`, `encode_xoff`, `Mitigation`, `StreamFlow::{new, xon_received, xoff_received,
maybe_xoff, drain_kilobytes}`) against `Spec.FlowXon`: tor-spec congestion-control.md (proposal
324 §4.1).
-/
import AnonRpcTor.Spec.FlowXon
import AnonRpcTor.Proofs.Wire
import AnonRpcTor.Proofs.DirVerify

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowXon

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec AnonRpcTor.Spec.FlowXon AnonRpcTor.Proofs AnonRpcTor.Proofs.Dir

/-! ## The cells -/

/-- The verdict a parsed cell gives, as the Rust's error. -/
def cellRes {α : Type} (malformed : congestion.flow.FlowError) :
    Except CellErr α → core.result.Result α congestion.flow.FlowError → Prop
  | .ok x, r => r = .Ok x
  | .error .malformed, r => r = .Err malformed
  | .error (.unknownVersion v), r => ∃ b : Std.U8, b.val = v ∧ r = .Err (.UnknownVersion b)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.convert.FromSame core.convert.FromSame.from core.result.Result.map_err

theorem fcv_val : congestion.flow.FLOW_CONTROL_VERSION.val = 0 := by
  simp [congestion.flow.FLOW_CONTROL_VERSION]

/-- `xon_kilobytes` reads an `xon_cell` (`readXon`): the rate, `MalformedXon` for a cell too
short, or `UnknownVersion`. -/
theorem xon_kilobytes_spec (data : Slice Std.U8) :
    congestion.flow.xon_kilobytes data ⦃ r =>
      match readXon (nats data.val) with
      | .ok k => ∃ x : Std.U32, r = .Ok x ∧ x.val = k
      | .error .malformed => r = .Err .MalformedXon
      | .error (.unknownVersion v) => ∃ b : Std.U8, b.val = v ∧ r = .Err (.UnknownVersion b) ⦄ := by
  unfold congestion.flow.xon_kilobytes
  step as ⟨rd, hrd⟩
  step as ⟨r1, rd1, p1⟩
  cases hd : data.val with
  | nil =>
    have hlen : rd.rest.length < 1 := by simp [Slice.length, hrd, hd]
    have := (p1.2 hlen).1
    cases r1 with
    | Ok x => simp [okNat] at this
    | Err e =>
      simp [readXon, nats, hd, congestion.flow.xon_kilobytes.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedFlowError,
        congestion.flow.xon_kilobytes.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedFlowError.call_once]
  | cons b rest =>
    have hlen : 1 ≤ rd.rest.length := by simp [Slice.length, hrd, hd]
    obtain ⟨hv, hr⟩ := p1.1 hlen
    cases r1 with
    | Err e => simp [okNat] at hv
    | Ok x =>
      simp only [okNat, hrd, hd, Option.some.injEq] at hv hr
      have hx : x.val = b.val := by simpa [nats, be_single] using hv
      simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      by_cases hver : x = congestion.flow.FLOW_CONTROL_VERSION
      · have hb : b.val = 0 := by
          rw [← hx, hver, fcv_val]
        simp only [hver, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        step as ⟨r2, rd2, p2⟩
        have hl1 : rd1.rest.val = rest := by simpa using hr
        by_cases h4 : 4 ≤ rest.length
        · have := (p2.1 (by simp [Slice.length, hl1, h4])).1
          cases r2 with
          | Err e => simp [okNat] at this
          | Ok y =>
            simp only [okNat, Option.some.injEq] at this
            rw [hl1] at this
            simp [readXon, nats, version, hb, show ¬ rest.length < 4 by omega, WP.spec_ok, this,
              List.map_take]
        · have := (p2.2 (by simp [Slice.length, hl1]; omega)).1
          cases r2 with
          | Ok y => simp [okNat] at this
          | Err e =>
            simp [readXon, nats, version, hb, show rest.length < 4 by omega, WP.spec_ok,
              congestion.flow.xon_kilobytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedFlowError,
              congestion.flow.xon_kilobytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedFlowError.call_once]
      · have hb : b.val ≠ 0 := by
          intro hb; apply hver; apply UScalar.eq_of_val_eq; rw [hx, hb, fcv_val]
        have hne : (x != congestion.flow.FLOW_CONTROL_VERSION) = true := by simpa using hver
        simp only [hne, ↓reduceIte, WP.spec_ok]
        simp only [readXon, nats, List.map_cons, version, ne_eq, hb, not_false_eq_true, ↓reduceIte]
        exact ⟨x, hx, rfl⟩

/-- `parse_xoff` reads an `xoff_cell` (`readXoff`). -/
theorem parse_xoff_spec (data : Slice Std.U8) :
    congestion.flow.parse_xoff data ⦃ r =>
      match readXoff (nats data.val) with
      | .ok _ => r = .Ok ()
      | .error .malformed => r = .Err .MalformedXoff
      | .error (.unknownVersion v) => ∃ b : Std.U8, b.val = v ∧ r = .Err (.UnknownVersion b) ⦄ := by
  unfold congestion.flow.parse_xoff
  step as ⟨rd, hrd⟩
  step as ⟨r1, rd1, p1⟩
  cases hd : data.val with
  | nil =>
    have hlen : rd.rest.length < 1 := by simp [Slice.length, hrd, hd]
    have := (p1.2 hlen).1
    cases r1 with
    | Ok x => simp [okNat] at this
    | Err e =>
      simp [readXoff, nats, hd, congestion.flow.parse_xoff.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedFlowError,
        congestion.flow.parse_xoff.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedFlowError.call_once]
  | cons b rest =>
    have hlen : 1 ≤ rd.rest.length := by simp [Slice.length, hrd, hd]
    obtain ⟨hv, hr⟩ := p1.1 hlen
    cases r1 with
    | Err e => simp [okNat] at hv
    | Ok x =>
      simp only [okNat, hrd, hd, Option.some.injEq] at hv
      have hx : x.val = b.val := by simpa [nats, be_single] using hv
      simp only [core.result.Result.map_err, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      by_cases hver : x = congestion.flow.FLOW_CONTROL_VERSION
      · have hb : b.val = 0 := by
          rw [← hx, hver, fcv_val]
        simp [hver, readXoff, nats, version, hb, WP.spec_ok]
      · have hb : b.val ≠ 0 := by
          intro hb; apply hver; apply UScalar.eq_of_val_eq; rw [hx, hb, fcv_val]
        have hne : (x != congestion.flow.FLOW_CONTROL_VERSION) = true := by simpa using hver
        simp only [hne, ↓reduceIte, WP.spec_ok]
        simp only [readXoff, nats, List.map_cons, version, ne_eq, hb, not_false_eq_true, ↓reduceIte]
        exact ⟨x, hx, rfl⟩

/-- `bytes_per_s` is `rateOf`: unlimited for 0, else 1000 bytes per kilobyte. -/
theorem bytes_per_s_spec (k : Std.U32) :
    congestion.flow.bytes_per_s k ⦃ r => r.val = rateOf k.val ⦄ := by
  unfold congestion.flow.bytes_per_s
  by_cases h : k = 0#u32
  · have : k.val = 0 := by rw [h]; rfl
    simp [h, rateOf, this, rateMax, core.num.U64.MAX, U64.rMax]
  · have hk : k.val ≠ 0 := by intro hk; apply h; apply UScalar.eq_of_val_eq; rw [hk]; rfl
    simp only [h, ↓reduceIte, lift, bind_ok]
    have hv := core.convert.num.FromU64U32.from_val_eq k
    have hb : k.val < 2 ^ 32 := by scalar_tac
    have := U64.mul_spec (x := core.convert.num.FromU64U32.from k)
      (y := congestion.flow.BYTES_PER_KILOBYTE) (by
        simp [congestion.flow.BYTES_PER_KILOBYTE, hv, U64.max_eq]; omega)
    obtain ⟨z, hz, hzv⟩ := spec_ok_exists this
    rw [hz]
    simp only [WP.spec_ok, rateOf, hk, ↓reduceIte, hzv, hv, congestion.flow.BYTES_PER_KILOBYTE]
    simp; omega

/-- `encode_kilobytes` is `xonCell`. -/
theorem encode_kilobytes_spec (k : Std.U32) :
    congestion.flow.encode_kilobytes k ⦃ a => nats a.val = xonCell k.val ⦄ := by
  unfold congestion.flow.encode_kilobytes
  have hb := u32_to_be k
  simp only [lift, bind_ok]
  have hl : (core.num.U32.to_be_bytes k).val.length = 4 := by simp
  obtain ⟨x0, x1, x2, x3, hx⟩ : ∃ x0 x1 x2 x3, (core.num.U32.to_be_bytes k).val = [x0, x1, x2, x3] := by
    match h : (core.num.U32.to_be_bytes k).val, hl with
    | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩
  rw [hx] at hb
  simp [Array.index_usize, hx, WP.spec_ok, xonCell, version, congestion.flow.FLOW_CONTROL_VERSION, nats,
    ← hb, Array.make]

/-- `encode_xoff` is `xoffCell`. -/
theorem encode_xoff_spec : congestion.flow.encode_xoff ⦃ a => nats a.val = xoffCell ⦄ := by
  simp [congestion.flow.encode_xoff, WP.spec_ok, xoffCell, version, nats, Array.make,
    congestion.flow.FLOW_CONTROL_VERSION]

/-! ## The receiver's checks -/

/-- The state a `Mitigation` holds. -/
def isXoff : Option congestion.flow.LastSignal → Bool
  | some .Xoff => true
  | _ => false

def mitOf (m : congestion.flow.Mitigation) : Mit :=
  ⟨m.peer_xoff_limit_bytes.val, m.peer_xon_limit_bytes.val,
    isXoff m.last_received, m.sent_bytes.val, m.advisory_xons.val, m.xoffs.val⟩

/-- The Rust's result for a verdict. -/
def resOf : Verdict → core.result.Result Unit congestion.flow.FlowError
  | .accept => .Ok ()
  | .xonBeforeData => .Err .XonBeforeData
  | .advisoryTooEarly => .Err .AdvisoryXonTooEarly
  | .advisoryTooFrequent => .Err .AdvisoryXonTooFrequent
  | .xoffBeforeData => .Err .XoffBeforeData
  | .consecutiveXoff => .Err .ConsecutiveXoff
  | .xoffTooEarly => .Err .XoffTooEarly
  | .xoffTooFrequent => .Err .XoffTooFrequent

theorem sat_val (x : Std.U64) :
    (core.num.U64.saturating_add x 1#u64).val = satInc x.val := by
  unfold core.num.U64.saturating_add UScalar.saturating_add satInc rateMax
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have h1 : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by simp [UScalar.max, U64.max_eq]
  rw [h1, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  simp; omega

theorem last_eq (a : Option congestion.flow.LastSignal) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      congestion.flow.LastSignal.Insts.CoreCmpPartialEqLastSignal a (some .Xoff) =
      ok (isXoff a) := by
  rcases a with _ | ⟨_ | _⟩ <;>
  simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    congestion.flow.LastSignal.Insts.CoreCmpPartialEqLastSignal, isXoff,
    congestion.flow.LastSignal.Insts.CoreCmpPartialEqLastSignal.eq, read_discriminant, congestion.flow.LastSignal.read_discriminant]

theorem last_ne (a : Option congestion.flow.LastSignal) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption
        congestion.flow.LastSignal.Insts.CoreCmpPartialEqLastSignal) a (some .Xoff) =
      ok (!isXoff a) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    core.option.Option.Insts.CoreCmpPartialEqOption, last_eq, bind_tc_ok]
  cases isXoff a <;> rfl

theorem div_val (x y : Std.U64) (hy : y.val ≠ 0) : ∃ z : Std.U64, x / y = ok z ∧ z.val = x.val / y.val := by
  have := U64.div_spec x (y := y) hy
  obtain ⟨z, hz, hp⟩ := spec_ok_exists this
  exact ⟨z, hz, hp⟩

/-- `Mitigation::new` is `mitNew` of the flow parameters (Arti's halved receiver limits). -/
@[simp] theorem isXoff_xon : isXoff (some .Xon) = false := rfl
@[simp] theorem isXoff_xoff : isXoff (some .Xoff) = true := rfl
@[simp] theorem isXoff_none : isXoff none = false := rfl

theorem mitigation_new_spec (p : congestion.params.FlowParams) :
    congestion.flow.Mitigation.new p ⦃ m =>
      mitOf m = mitNew p.xoff_client_cells.val p.xoff_exit_cells.val p.xon_rate_cells.val ∧
      m.last_received = none ⦄ := by
  unfold congestion.flow.Mitigation.new
  simp only [lift, bind_ok]
  have h1 := core.convert.num.FromU64U32.from_val_eq
    (core.cmp.impls.OrdU32.min p.xoff_client_cells p.xoff_exit_cells)
  have h2 := core.convert.num.FromU64U32.from_val_eq p.xon_rate_cells
  have h3 := core.cmp.impls.OrdU32.min_val p.xoff_client_cells p.xoff_exit_cells
  have ha : p.xoff_client_cells.val < 2 ^ 32 := by scalar_tac
  have hb : p.xoff_exit_cells.val < 2 ^ 32 := by scalar_tac
  have hc : p.xon_rate_cells.val < 2 ^ 32 := by scalar_tac
  step*
  all_goals simp_all [mitOf, mitNew, xoffCellBytes, xonCellBytes, congestion.flow.XOFF_BYTES_PER_CELL,
    congestion.flow.XON_BYTES_PER_CELL, U64.max_eq]
  all_goals omega

/-- `Mitigation::xon_received` is `onXon`. -/
theorem mitigation_xon_spec (m : congestion.flow.Mitigation) :
    congestion.flow.Mitigation.xon_received m ⦃ r m' =>
      r = resOf (onXon (mitOf m)).1 ∧ mitOf m' = (onXon (mitOf m)).2 ⦄ := by
  unfold congestion.flow.Mitigation.xon_received
  by_cases h0 : m.sent_bytes = 0#u64
  · have : m.sent_bytes.val = 0 := by rw [h0]; rfl
    simp [h0, onXon, mitOf, this, resOf, WP.spec_ok]
  have hs : m.sent_bytes.val ≠ 0 := by
    intro h; apply h0; apply UScalar.eq_of_val_eq; rw [h]; rfl
  simp only [h0, ↓reduceIte, last_ne, bind_ok, lift]
  cases hp : isXoff m.last_received
  case true =>
    have : m.last_received = some .Xoff := by
      revert hp; rcases m.last_received with _ | ⟨_ | _⟩ <;> simp [isXoff]
    simp [this, onXon, mitOf, hs, resOf, WP.spec_ok]
  have hpd := hp
  simp only [Bool.not_false, ↓reduceIte]
  have hsat := sat_val m.advisory_xons
  by_cases he : m.sent_bytes < core.cmp.impls.OrdU64.min m.peer_xoff_limit_bytes m.peer_xon_limit_bytes
  · have he' : m.sent_bytes.val < min m.peer_xoff_limit_bytes.val m.peer_xon_limit_bytes.val := by
      have := core.cmp.impls.OrdU64.min_val m.peer_xoff_limit_bytes m.peer_xon_limit_bytes
      scalar_tac
    simp only [he, ↓reduceIte, WP.spec_ok]
    simp [onXon, mitOf, hs, hpd, he', resOf, hsat, hp]
  have he' : ¬ m.sent_bytes.val < min m.peer_xoff_limit_bytes.val m.peer_xon_limit_bytes.val := by
    have := core.cmp.impls.OrdU64.min_val m.peer_xoff_limit_bytes m.peer_xon_limit_bytes
    scalar_tac
  simp only [he, ↓reduceIte]
  by_cases hz : m.peer_xon_limit_bytes = 0#u64
  · have hz' : m.peer_xon_limit_bytes.val = 0 := by rw [hz]; rfl
    simp [hz, onXon, mitOf, hs, hpd, he', hz', resOf, hsat, hp, WP.spec_ok]
  have hz' : m.peer_xon_limit_bytes.val ≠ 0 := by
    intro h; apply hz; apply UScalar.eq_of_val_eq; rw [h]; rfl
  have hzb : (m.peer_xon_limit_bytes != 0#u64) = true := by simpa using hz
  obtain ⟨q, hq, hqv⟩ := div_val m.sent_bytes m.peer_xon_limit_bytes hz'
  simp only [hzb, ↓reduceIte, hq, bind_ok]
  by_cases hf : core.num.U64.saturating_add m.advisory_xons 1#u64 > q
  · have hf' : satInc m.advisory_xons.val > m.sent_bytes.val / m.peer_xon_limit_bytes.val := by
      rw [← hsat, ← hqv]; scalar_tac
    simp [hf, onXon, mitOf, hs, hpd, he', hz', hf', resOf, hsat, hp, WP.spec_ok]
  · have hf' : ¬ satInc m.advisory_xons.val > m.sent_bytes.val / m.peer_xon_limit_bytes.val := by
      rw [← hsat, ← hqv]; scalar_tac
    simp [hf, onXon, mitOf, hs, hpd, he', hz', hf', resOf, hsat, hp, WP.spec_ok]

/-- `Mitigation::xoff_received` is `onXoff`. -/
theorem mitigation_xoff_spec (m : congestion.flow.Mitigation) :
    congestion.flow.Mitigation.xoff_received m ⦃ r m' =>
      r = resOf (onXoff (mitOf m)).1 ∧ mitOf m' = (onXoff (mitOf m)).2 ⦄ := by
  unfold congestion.flow.Mitigation.xoff_received
  have hsat := sat_val m.xoffs
  simp only [lift, bind_ok]
  by_cases h0 : m.sent_bytes = 0#u64
  · have : m.sent_bytes.val = 0 := by rw [h0]; rfl
    simp [h0, onXoff, mitOf, this, resOf, WP.spec_ok, hsat]
  have hs : m.sent_bytes.val ≠ 0 := by
    intro h; apply h0; apply UScalar.eq_of_val_eq; rw [h]; rfl
  simp only [h0, ↓reduceIte, last_eq, bind_ok]
  cases hp : isXoff m.last_received
  case true =>
    simp [onXoff, mitOf, hs, resOf, WP.spec_ok, hsat, hp]
  have hpd := hp
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases he : m.sent_bytes < m.peer_xoff_limit_bytes
  · have he' : m.sent_bytes.val < m.peer_xoff_limit_bytes.val := by scalar_tac
    simp [he, onXoff, mitOf, hs, hpd, he', resOf, hsat, hp, WP.spec_ok]
  have he' : ¬ m.sent_bytes.val < m.peer_xoff_limit_bytes.val := by scalar_tac
  simp only [he, ↓reduceIte]
  by_cases hz : m.peer_xoff_limit_bytes = 0#u64
  · have hz' : m.peer_xoff_limit_bytes.val = 0 := by rw [hz]; rfl
    simp [hz, onXoff, mitOf, hs, hpd, he', hz', resOf, hsat, hp, WP.spec_ok]
  have hz' : m.peer_xoff_limit_bytes.val ≠ 0 := by
    intro h; apply hz; apply UScalar.eq_of_val_eq; rw [h]; rfl
  have hzb : (m.peer_xoff_limit_bytes != 0#u64) = true := by simpa using hz
  obtain ⟨q, hq, hqv⟩ := div_val m.sent_bytes m.peer_xoff_limit_bytes hz'
  simp only [hzb, ↓reduceIte, hq, bind_ok]
  by_cases hf : core.num.U64.saturating_add m.xoffs 1#u64 > q
  · have hf' : satInc m.xoffs.val > m.sent_bytes.val / m.peer_xoff_limit_bytes.val := by
      rw [← hsat, ← hqv]; scalar_tac
    simp [hf, onXoff, mitOf, hs, hpd, he', hz', hf', resOf, hsat, hp, WP.spec_ok]
  · have hf' : ¬ satInc m.xoffs.val > m.sent_bytes.val / m.peer_xoff_limit_bytes.val := by
      rw [← hsat, ← hqv]; scalar_tac
    simp [hf, onXoff, mitOf, hs, hpd, he', hz', hf', resOf, hsat, hp, WP.spec_ok]

/-! ## The stream's XON/XOFF machine -/

/-- A refused cell's result: `malformed` for a cell too short, `UnknownVersion` for another
version. -/
def CellRefused (malformed : congestion.flow.FlowError) (e : CellErr)
    (r : core.result.Result Unit congestion.flow.FlowError) : Prop :=
  match e with
  | .malformed => r = .Err malformed
  | .unknownVersion v => ∃ b : Std.U8, b.val = v ∧ r = .Err (.UnknownVersion b)

/-- A received XON (tor-spec congestion-control.md: the receiver-side machine and "Sidechannel
mitigation"): refused under stream windows; a malformed cell or unknown version is refused with
the stream unchanged; otherwise the receiver's checks are `onXon`, and an accepted XON sets the
rate to come to `rateOf` its `kbps_ewma`. -/
theorem stream_xon_spec (sf : congestion.flow.StreamFlow) (data : Slice Std.U8) :
    congestion.flow.StreamFlow.xon_received sf data ⦃ r sf' =>
      match sf.mode with
      | .Window _ _ => r = .Err .XonUnderWindow ∧ sf' = sf
      | .XonXoff st =>
        match readXon (nats data.val) with
        | .error e => CellRefused .MalformedXon e r ∧ sf' = sf
        | .ok k =>
          r = resOf (onXon (mitOf st.mitigation)).1 ∧ sf'.bucket = sf.bucket ∧
          ∃ m', sf'.mode = .XonXoff ({ st with mitigation := m' }) ∧
            mitOf m' = (onXon (mitOf st.mitigation)).2 ∧
            sf'.pending_rate_bytes_per_s.map (·.val) =
              if (onXon (mitOf st.mitigation)).1 = .accept then some (rateOf k)
              else sf.pending_rate_bytes_per_s.map (·.val) ⦄ := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases mode with
  | Window s w => simp [congestion.flow.StreamFlow.xon_received, WP.spec_ok]
  | XonXoff st =>
    unfold congestion.flow.StreamFlow.xon_received
    simp only []
    step with xon_kilobytes_spec as ⟨r, hr⟩
    cases hx : readXon (nats data.val) with
    | error e =>
      rw [hx] at hr
      cases e with
      | malformed => subst hr; simp [WP.spec_ok, CellRefused]
      | unknownVersion v =>
        obtain ⟨b, hb, rfl⟩ := hr
        simp [WP.spec_ok, CellRefused, hb]
    | ok k =>
      rw [hx] at hr
      obtain ⟨x, rfl, hxv⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with mitigation_xon_spec as ⟨r1, m', h1, h2⟩
      subst h1
      cases hv : (onXon (mitOf st.mitigation)).1
      case accept =>
        simp only [resOf, bind_ok]
        step with bytes_per_s_spec as ⟨i, hi⟩
        simp [WP.spec_ok, hv, h2, hi, hxv]
      all_goals simp [resOf, WP.spec_ok, hv, h2]

/-- A received XOFF: refused under stream windows; a malformed cell or unknown version is refused
with the stream unchanged; otherwise the checks are `onXoff`, and an accepted XOFF sets the rate
to come to 0, which pauses sending. -/
theorem stream_xoff_spec (sf : congestion.flow.StreamFlow) (data : Slice Std.U8) :
    congestion.flow.StreamFlow.xoff_received sf data ⦃ r sf' =>
      match sf.mode with
      | .Window _ _ => r = .Err .XoffUnderWindow ∧ sf' = sf
      | .XonXoff st =>
        match readXoff (nats data.val) with
        | .error e => CellRefused .MalformedXoff e r ∧ sf' = sf
        | .ok _ =>
          r = resOf (onXoff (mitOf st.mitigation)).1 ∧ sf'.bucket = sf.bucket ∧
          ∃ m', sf'.mode = .XonXoff ({ st with mitigation := m' }) ∧
            mitOf m' = (onXoff (mitOf st.mitigation)).2 ∧
            sf'.pending_rate_bytes_per_s.map (·.val) =
              if (onXoff (mitOf st.mitigation)).1 = .accept then some 0
              else sf.pending_rate_bytes_per_s.map (·.val) ⦄ := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases mode with
  | Window s w => simp [congestion.flow.StreamFlow.xoff_received, WP.spec_ok]
  | XonXoff st =>
    unfold congestion.flow.StreamFlow.xoff_received
    simp only []
    step with parse_xoff_spec as ⟨r, hr⟩
    cases hx : readXoff (nats data.val) with
    | error e =>
      rw [hx] at hr
      cases e with
      | malformed => subst hr; simp [WP.spec_ok, CellRefused]
      | unknownVersion v =>
        obtain ⟨b, hb, rfl⟩ := hr
        simp [WP.spec_ok, CellRefused, hb]
    | ok k =>
      rw [hx] at hr
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with mitigation_xoff_spec as ⟨r1, m', h1, h2⟩
      subst h1
      cases hv : (onXoff (mitOf st.mitigation)).1
      all_goals simp [resOf, WP.spec_ok, hv, h2]

/-- The sender's XOFF ("XON/XOFF Transmission Criteria"): once the buffer passes the XOFF limit,
send one XOFF, and none again until an XON; it marks the drain rate as wanted. -/
theorem maybe_xoff_spec (sf : congestion.flow.StreamFlow) (buffered : Std.U64) :
    congestion.flow.StreamFlow.maybe_xoff sf buffered ⦃ o sf' =>
      match sf.mode with
      | .Window _ _ => o = none ∧ sf' = sf
      | .XonXoff st =>
        if isXoff st.last_sent ∨ buffered.val ≤ st.xoff_limit_bytes.val then o = none ∧ sf' = sf
        else (∃ a, o = some a ∧ nats a.val = xoffCell) ∧
          sf' = { sf with mode := congestion.flow.Mode.XonXoff ({ st with last_sent := some .Xoff, drain_rate_wanted := true }) } ⦄ := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases mode with
  | Window s w => simp [congestion.flow.StreamFlow.maybe_xoff, WP.spec_ok]
  | XonXoff st =>
    unfold congestion.flow.StreamFlow.maybe_xoff
    simp only [last_eq, bind_ok]
    cases hl : isXoff st.last_sent
    · simp only [Bool.false_eq_true, ↓reduceIte, false_or]
      by_cases hb : buffered ≤ st.xoff_limit_bytes
      · have : buffered.val ≤ st.xoff_limit_bytes.val := by scalar_tac
        simp [hb, this, WP.spec_ok]
      · have : ¬ buffered.val ≤ st.xoff_limit_bytes.val := by scalar_tac
        simp only [hb, this, ↓reduceIte]
        step with encode_xoff_spec as ⟨a, ha⟩
        simp [WP.spec_ok, ha]
    · simp [WP.spec_ok]

/-- The sender's XON once the buffer is back within the XOFF limit: an XON cell with the drain
rate; above the limit, no XON yet, and the drain rate stays wanted. -/
theorem drain_kilobytes_spec (sf : congestion.flow.StreamFlow) (k : Std.U32) (buffered : Std.U64) :
    congestion.flow.StreamFlow.drain_kilobytes sf k buffered ⦃ o sf' =>
      match sf.mode with
      | .Window _ _ => o = none ∧ sf' = sf
      | .XonXoff st =>
        if st.xoff_limit_bytes.val < buffered.val then
          o = none ∧ sf' = { sf with mode := congestion.flow.Mode.XonXoff ({ st with drain_rate_wanted := true }) }
        else (∃ a, o = some a ∧ nats a.val = xonCell k.val) ∧
          sf' = { sf with mode := congestion.flow.Mode.XonXoff ({ st with last_sent := some .Xon, drain_rate_wanted := false }) } ⦄ := by
  obtain ⟨mode, bucket, pend⟩ := sf
  cases mode with
  | Window s w => simp [congestion.flow.StreamFlow.drain_kilobytes, WP.spec_ok]
  | XonXoff st =>
    unfold congestion.flow.StreamFlow.drain_kilobytes
    simp only []
    by_cases hb : buffered > st.xoff_limit_bytes
    · have : st.xoff_limit_bytes.val < buffered.val := by scalar_tac
      simp [hb, this, WP.spec_ok]
    · have : ¬ st.xoff_limit_bytes.val < buffered.val := by scalar_tac
      simp only [hb, this, ↓reduceIte]
      step with encode_kilobytes_spec as ⟨a, ha⟩
      simp [WP.spec_ok, ha]

/-- A stream under congestion control starts in XON/XOFF mode, sending, with the sender's XOFF
threshold `xoffSendLimit` and the receiver's limits `mitNew`; under stream windows it starts with
tor-spec's stream windows: 500 cells to send, a SENDME every 50 received. -/
theorem stream_new_spec (cc : congestion.CongestionControl) (params : congestion.params.CircuitParams)
    (now : Std.U64) :
    congestion.flow.StreamFlow.new cc params now ⦃ sf =>
      sf.pending_rate_bytes_per_s = none ∧
      match cc.window with
      | .Fixed _ => sf.mode = .Window ⟨500#u16, 50#u16, 500#u16⟩ ⟨50#u16, 50#u16, 500#u16⟩
      | .Vegas _ _ => ∃ st, sf.mode = .XonXoff st ∧ st.last_sent = none ∧
          st.drain_rate_wanted = false ∧
          st.xoff_limit_bytes.val =
            xoffSendLimit params.flow.xoff_client_cells.val params.flow.xoff_exit_cells.val ∧
          mitOf st.mitigation = mitNew params.flow.xoff_client_cells.val
            params.flow.xoff_exit_cells.val params.flow.xon_rate_cells.val ⦄ := by
  unfold congestion.flow.StreamFlow.new
  obtain ⟨w, rest⟩ := cc
  cases w with
  | Fixed f =>
    simp [congestion.CongestionControl.uses_stream_sendme, congestion.fixed.SendWindow.stream,
      congestion.fixed.RecvWindow.stream, congestion.bucket.TokenBucket.unlimited,
      congestion.bucket.TokenBucket.new, WP.spec_ok, congestion.params.STREAM_WINDOW_CELLS_MAX,
      congestion.params.STREAM_WINDOW_INCREMENT_CELLS]
  | Vegas a b =>
    simp only [congestion.CongestionControl.uses_stream_sendme, bind_ok, Bool.false_eq_true,
      ↓reduceIte, congestion.params.CircuitParams.impl.flow, lift]
    have h1 := core.convert.num.FromU64U32.from_val_eq
      (core.cmp.impls.OrdU32.max params.flow.xoff_client_cells params.flow.xoff_exit_cells)
    have h3 := core.cmp.impls.OrdU32.max_val params.flow.xoff_client_cells params.flow.xoff_exit_cells
    have ha : params.flow.xoff_client_cells.val < 2 ^ 32 := by scalar_tac
    have hb : params.flow.xoff_exit_cells.val < 2 ^ 32 := by scalar_tac
    step as ⟨i1, hi1⟩
    · simp [congestion.flow.XOFF_BYTES_PER_CELL, h1, h3, U64.max_eq]; omega
    step with mitigation_new_spec as ⟨m, hm, hm2⟩
    simp [congestion.bucket.TokenBucket.unlimited, congestion.bucket.TokenBucket.new, WP.spec_ok,
      hm, hi1, xoffSendLimit, xoffCellBytes, congestion.flow.XOFF_BYTES_PER_CELL, h1, h3]

end AnonRpcTor.Proofs.FlowXon
