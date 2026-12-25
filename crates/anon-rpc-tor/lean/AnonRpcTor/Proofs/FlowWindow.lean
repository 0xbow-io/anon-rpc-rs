/-
`congestion::fixed` (`SendWindow`, `RecvWindow`, `FixedWindow`) and `congestion::sendme`
(`ExpectedSendmes`) against `Spec.FlowWindow`: tor-spec §7.3 and §7.4 and proposal 289 §3.1
and §4.
-/
import AnonRpcTor.Spec.FlowWindow
import AnonRpcTor.Proofs.Crypt

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.FlowWindow

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open AnonRpcTor.Spec.FlowWindow

/-- The package window a `SendWindow` holds. -/
def sendOf (w : congestion.fixed.SendWindow) : Send :=
  ⟨w.cells.val, w.increment_cells.val, w.cells_max.val⟩

/-- The deliver window a `RecvWindow` holds. -/
def recvOf (w : congestion.fixed.RecvWindow) : Recv :=
  ⟨w.cells_until_sendme.val, w.increment_cells.val, w.cells_max.val⟩

theorem sendOf_inj {a b : congestion.fixed.SendWindow} (h : sendOf a = sendOf b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sendOf, Send.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [UScalar.eq_of_val_eq h1, UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3]

/-- `SendWindow::take` is `Send.take`: one cell less, or `SendWindowEmpty` with the window
unchanged (tor-spec §7.3). -/
theorem take_spec (w : congestion.fixed.SendWindow) :
    congestion.fixed.SendWindow.take w ⦃ r w' =>
      match (sendOf w).take with
      | none => r = .Err .SendWindowEmpty ∧ w' = w
      | some s => r = .Ok () ∧ sendOf w' = s ⦄ := by
  unfold congestion.fixed.SendWindow.take
  have hs := U16.checked_sub_bv_spec w.cells 1#u16
  simp only [lift, bind_ok]
  revert hs
  cases h : U16.checked_sub w.cells 1#u16 with
  | none =>
    intro hs
    have : w.cells.val = 0 := by simp at hs; omega
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Send.take, sendOf, this]
  | some z =>
    intro hs
    obtain ⟨h1, h2, -⟩ := hs
    have hne : w.cells.val ≠ 0 := by simp at h1; omega
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      WP.spec_ok, Send.take, sendOf, hne, ite_false]
    refine ⟨rfl, ?_⟩
    simp [h2]

/-- `SendWindow::should_record_tag` is `Send.recordTag` (prop 289 §3.1). -/
theorem should_record_tag_spec (w : congestion.fixed.SendWindow) :
    congestion.fixed.SendWindow.should_record_tag w = ok (sendOf w).recordTag := by
  simp [congestion.fixed.SendWindow.should_record_tag, core.num.U16.is_multiple_of,
    UScalar.is_multiple_of, Send.recordTag, sendOf]

/-- `SendWindow::put` is `Send.put` for a window whose maximum is below `u16::MAX`, as every
window the client builds is: one increment more, or `UnexpectedSendme` with the window unchanged
(tor-spec §7.3). -/
theorem put_spec (w : congestion.fixed.SendWindow) (hmax : w.cells_max.val < U16.max) :
    congestion.fixed.SendWindow.put w ⦃ r w' =>
      match (sendOf w).put with
      | none => r = .Err .UnexpectedSendme ∧ w' = w
      | some s => r = .Ok () ∧ sendOf w' = s ⦄ := by
  unfold congestion.fixed.SendWindow.put
  simp only [lift, bind_ok, core.num.U16.saturating_add, UScalar.saturating_add]
  have hv : (⟨BitVec.ofNat _ (min (UScalar.max UScalarTy.U16) (w.cells.val + w.increment_cells.val))⟩
      : Std.U16).val = min U16.max (w.cells.val + w.increment_cells.val) := by
    simp only [UScalar.val, BitVec.toNat_ofNat]
    have e : UScalar.max UScalarTy.U16 = U16.max := by simp [U16.max]
    rw [e]
    apply Nat.mod_eq_of_lt
    have h2 : U16.max < 2 ^ UScalarTy.U16.numBits := by rw [U16.max_eq]; simp
    have := Nat.min_le_left U16.max (w.cells.bv.toNat + w.increment_cells.bv.toNat)
    omega
  unfold Send.put sendOf
  split
  · rename_i hgt
    have : w.cells_max.val < min U16.max (w.cells.val + w.increment_cells.val) := by
      rw [← hv]; exact hgt
    simp only [WP.spec_ok]
    rw [if_pos (by omega)]
    exact ⟨rfl, rfl⟩
  · rename_i hle
    have : ¬ w.cells_max.val < min U16.max (w.cells.val + w.increment_cells.val) := by
      rw [← hv]; exact hle
    simp only [WP.spec_ok]
    have hlt : ¬ w.cells_max.val < w.cells.val + w.increment_cells.val := by omega
    rw [if_neg hlt]
    refine ⟨rfl, ?_⟩
    simp only [Send.mk.injEq, and_true]
    rw [hv]; omega

/-- `RecvWindow::data_received` is `Recv.received` for a window with a cell still to count. -/
theorem recv_data_received_spec (w : congestion.fixed.RecvWindow) (h : 0 < w.cells_until_sendme.val) :
    congestion.fixed.RecvWindow.data_received w ⦃ b w' =>
      (b, recvOf w') = (recvOf w).received ⦄ := by
  unfold congestion.fixed.RecvWindow.data_received
  simp only [massert, show w.cells_until_sendme > 0#u16 from by scalar_tac, ite_true, bind_ok]
  step as ⟨i, hi⟩
  unfold Recv.received recvOf
  split
  · rename_i hgt
    rw [if_pos (by scalar_tac)]
    simp [WP.spec_ok, hi]
  · rename_i hle
    rw [if_neg (by scalar_tac)]
    simp [WP.spec_ok]

/-- `RecvWindow::cells` is `Recv.cells` while the cells to the next SENDME stay within an
increment and the increment within the maximum. -/
theorem recv_cells_spec (w : congestion.fixed.RecvWindow)
    (h1 : w.increment_cells.val ≤ w.cells_max.val)
    (h2 : w.cells_until_sendme.val ≤ w.increment_cells.val) :
    congestion.fixed.RecvWindow.cells w ⦃ n => n.val = (recvOf w).cells ⦄ := by
  unfold congestion.fixed.RecvWindow.cells
  step*
  simp [Recv.cells, recvOf]
  omega

theorem send_circuit_spec (start : Std.U16) :
    congestion.fixed.SendWindow.circuit start ⦃ w => sendOf w = circuitSend start.val ⦄ := by
  simp [congestion.fixed.SendWindow.circuit, sendOf, circuitSend, circuitInc, circuitMax,
    congestion.params.CIRCUIT_WINDOW_INCREMENT_CELLS, congestion.params.CIRCUIT_WINDOW_CELLS_MAX]

theorem send_stream_spec :
    congestion.fixed.SendWindow.stream ⦃ w => sendOf w = streamSend ⦄ := by
  simp [congestion.fixed.SendWindow.stream, sendOf, streamSend, streamInc, streamMax,
    congestion.params.STREAM_WINDOW_INCREMENT_CELLS, congestion.params.STREAM_WINDOW_CELLS_MAX]

theorem recv_circuit_spec : congestion.fixed.RecvWindow.circuit ⦃ w => recvOf w = circuitRecv ⦄ := by
  simp [congestion.fixed.RecvWindow.circuit, recvOf, circuitRecv, circuitInc, circuitMax,
    congestion.params.CIRCUIT_WINDOW_INCREMENT_CELLS, congestion.params.CIRCUIT_WINDOW_CELLS_MAX]

theorem recv_stream_spec : congestion.fixed.RecvWindow.stream ⦃ w => recvOf w = streamRecv ⦄ := by
  simp [congestion.fixed.RecvWindow.stream, recvOf, streamRecv, streamInc, streamMax,
    congestion.params.STREAM_WINDOW_INCREMENT_CELLS, congestion.params.STREAM_WINDOW_CELLS_MAX]

/-- `FixedWindow::data_sent`: `Send.take`, then whether to record the tag (prop 289 §3.1). -/
theorem data_sent_spec (f : congestion.fixed.FixedWindow) :
    congestion.fixed.FixedWindow.data_sent f ⦃ r f' => f'.recv = f.recv ∧
      match (sendOf f.send).take with
      | none => r = .Err .SendWindowEmpty ∧ f'.send = f.send
      | some s => r = .Ok s.recordTag ∧ sendOf f'.send = s ⦄ := by
  unfold congestion.fixed.FixedWindow.data_sent
  step with take_spec as ⟨r, sw, h⟩
  revert h
  cases (sendOf f.send).take with
  | none =>
    rintro ⟨rfl, rfl⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | some s =>
    rintro ⟨rfl, hs⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, should_record_tag_spec,
      WP.spec_ok]
    exact ⟨rfl, by rw [hs], hs⟩

/-- `FixedWindow::sendme_received` is `Send.put` (tor-spec §7.3). -/
theorem sendme_received_spec (f : congestion.fixed.FixedWindow)
    (hmax : f.send.cells_max.val < U16.max) :
    congestion.fixed.FixedWindow.sendme_received f ⦃ r f' => f'.recv = f.recv ∧
      match (sendOf f.send).put with
      | none => r = .Err .UnexpectedSendme ∧ f'.send = f.send
      | some s => r = .Ok () ∧ sendOf f'.send = s ⦄ := by
  unfold congestion.fixed.FixedWindow.sendme_received
  step with put_spec as ⟨r, sw, h⟩
  exact h

/-- `FixedWindow::data_received` is `Recv.received` (tor-spec §7.3). -/
theorem data_received_spec (f : congestion.fixed.FixedWindow)
    (h : 0 < f.recv.cells_until_sendme.val) :
    congestion.fixed.FixedWindow.data_received f ⦃ b f' => f'.send = f.send ∧
      (b, recvOf f'.recv) = (recvOf f.recv).received ⦄ := by
  unfold congestion.fixed.FixedWindow.data_received
  step with recv_data_received_spec as ⟨b, rw, hb⟩
  exact hb

/-! `ExpectedSendmes` -/

/-- A tag's octets. -/
def tagOctets : crypt.SendmeTag → List Nat
  | .Digest a => a.val.map (·.val)
  | .Cgo a => a.val.map (·.val)

/-- The expected tags, oldest first, with the times their cells were sent. -/
def tagsOf (q : congestion.sendme.ExpectedSendmes) : List (List Nat × Nat) :=
  q.pending.val.map (fun p => (tagOctets p.1, p.2.val))

theorem as_slice_val (t : crypt.SendmeTag) :
    ∃ s, crypt.SendmeTag.as_slice t = ok s ∧ s.val.map (·.val) = tagOctets t := by
  cases t <;> exact ⟨_, rfl, by simp [tagOctets]⟩

theorem map_val_inj {a b : List Std.U8} : a.map (·.val) = b.map (·.val) ↔ a = b :=
  ⟨fun h => List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h, fun h => h ▸ rfl⟩

/-- `ExpectedSendmes::validate` is `Spec.FlowWindow.validate` (prop 289 §4): the oldest tag is
compared in constant time; a match returns its cell's send time and drops it, and a refusal
leaves the tags as they were. -/
theorem validate_spec (q : congestion.sendme.ExpectedSendmes) (tag : Slice Std.U8) :
    congestion.sendme.ExpectedSendmes.validate q tag ⦃ r q' =>
      match validate (tagsOf q) (tag.val.map (·.val)) with
      | .error .unexpected => r = .Err .Unexpected ∧ q' = q
      | .error .tagMismatch => r = .Err .TagMismatch ∧ q' = q
      | .ok (us, rest) => (∃ u : Std.U64, r = .Ok u ∧ u.val = us) ∧ tagsOf q' = rest ⦄ := by
  obtain ⟨⟨l, hl⟩⟩ := q
  unfold congestion.sendme.ExpectedSendmes.validate
  simp only [alloc.collections.vec_deque.VecDeque.front, bind_ok]
  cases l with
  | nil =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, tagsOf, validate]
  | cons p rest =>
    obtain ⟨t, us⟩ := p
    simp only [List.head?_cons, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok]
    obtain ⟨s, hs, hsv⟩ := as_slice_val t
    show (do
      let i ← crypt.SendmeTag.len t
      _) ⦃ r q' => _ ⦄
    simp only [crypt.SendmeTag.len, hs, bind_ok]
    have hval : tagsOf ⟨⟨(t, us) :: rest, hl⟩⟩ = (tagOctets t, us.val) :: tagsOf ⟨⟨rest, Nat.le_trans (by simp) hl⟩⟩ := rfl
    rw [hval]
    simp only [validate]
    by_cases hlen : s.len = tag.len
    · simp only [hlen, ite_true, AnonRpcTor.Proofs.ct_eq_bind]
      by_cases heq : s = tag
      · subst heq
        simp only [decide_true, ite_true, alloc.collections.vec_deque.VecDeque.pop_front, bind_ok,
          List.head?_cons, List.tail_cons, ← hsv, WP.spec_ok]
        exact (WP.spec_ok _).mpr ⟨⟨us, rfl, rfl⟩, rfl⟩
      · have hne : tagOctets t ≠ tag.val.map (·.val) := by
          rw [← hsv]; intro e; exact heq (Slice.ext _ _ (map_val_inj.mp e))
        simp [heq, hne, WP.spec_ok]
    · have hne : tagOctets t ≠ tag.val.map (·.val) := by
        rw [← hsv]; intro e; apply hlen
        have := congrArg List.length e
        simp at this
        exact UScalar.eq_of_val_eq (by simpa [Slice.len] using this)
      simp [hlen, hne, WP.spec_ok]

theorem push_back_ok {T A : Type} (q : alloc.collections.vec_deque.VecDeque T A) (x : T)
    (h : q.val.length + 1 ≤ Std.Usize.max) :
    ∃ q', alloc.collections.vec_deque.VecDeque.push_back q x = ok q' ∧ q'.val = q.val ++ [x] := by
  unfold alloc.collections.vec_deque.VecDeque.push_back
  rw [dif_pos h]
  exact ⟨_, rfl, rfl⟩

/-- `ExpectedSendmes::record` appends the tag while fewer than `tagsMax` are kept. -/
theorem record_spec (q : congestion.sendme.ExpectedSendmes) (t : crypt.SendmeTag) (us : Std.U64)
    (h : q.pending.val.length < tagsMax) :
    congestion.sendme.ExpectedSendmes.record q t us ⦃ q' =>
      tagsOf q' = tagsOf q ++ [(tagOctets t, us.val)] ⦄ := by
  unfold congestion.sendme.ExpectedSendmes.record congestion.sendme.ExpectedSendmes.is_full
  simp only [alloc.collections.vec_deque.VecDeque.len, bind_ok, congestion.sendme.EXPECTED_SENDMES_MAX]
  have hlt : ∀ p, ¬ (Std.Usize.ofNatCore q.pending.val.length p ≥ 16384#usize) := by
    intro p; simp [tagsMax] at h; scalar_tac
  simp only [hlt, decide_false, Bool.not_false, massert, ite_true, bind_ok, Bool.false_eq_true,
    not_false_eq_true, ite_true]
  obtain ⟨q', hq, hv⟩ := push_back_ok q.pending (t, us) (by simp [tagsMax] at h; scalar_tac)
  simp only [hq, bind_ok, WP.spec_ok, tagsOf, hv, List.map_append, List.map_cons, List.map_nil]

/-! Examples that reach `Ok` -/

example : congestion.fixed.SendWindow.take ⟨5#u16, 5#u16, 10#u16⟩ ⦃ r w' =>
    r = .Ok () ∧ w'.cells.val = 4 ⦄ := by
  apply WP.spec_mono (take_spec _)
  rintro ⟨r, w'⟩ h
  simp [sendOf, Send.take] at h
  exact ⟨h.1, h.2.1⟩

example : congestion.fixed.SendWindow.put ⟨900#u16, 100#u16, 1000#u16⟩ ⦃ r w' =>
    r = .Ok () ∧ w'.cells.val = 1000 ⦄ := by
  apply WP.spec_mono (put_spec _ (by scalar_tac))
  rintro ⟨r, w'⟩ h
  simp [sendOf, Send.put] at h
  exact ⟨h.1, h.2.1⟩

example : congestion.fixed.RecvWindow.data_received ⟨1#u16, 100#u16, 1000#u16⟩ ⦃ b w' =>
    b = true ∧ w'.cells_until_sendme.val = 100 ⦄ := by
  apply WP.spec_mono (recv_data_received_spec _ (by decide))
  rintro ⟨b, w'⟩ h
  simp [recvOf, Recv.received] at h
  exact ⟨h.1, h.2.1⟩

example : congestion.fixed.FixedWindow.data_sent ⟨⟨101#u16, 100#u16, 1000#u16⟩, ⟨100#u16, 100#u16, 1000#u16⟩⟩
    ⦃ r _ => r = .Ok true ⦄ := by
  apply WP.spec_mono (data_sent_spec _)
  rintro ⟨r, f'⟩ ⟨-, h⟩
  simp [sendOf, Send.take, Send.recordTag] at h
  exact h.1

example : congestion.fixed.FixedWindow.sendme_received ⟨⟨900#u16, 100#u16, 1000#u16⟩, ⟨100#u16, 100#u16, 1000#u16⟩⟩
    ⦃ r _ => r = .Ok () ⦄ := by
  apply WP.spec_mono (sendme_received_spec _ (by scalar_tac))
  rintro ⟨r, f'⟩ ⟨-, h⟩
  simp [sendOf, Send.put] at h
  exact h.1

example : congestion.fixed.FixedWindow.data_received ⟨⟨900#u16, 100#u16, 1000#u16⟩, ⟨50#u16, 100#u16, 1000#u16⟩⟩
    ⦃ b _ => b = false ⦄ := by
  apply WP.spec_mono (data_received_spec _ (by decide))
  rintro ⟨b, f'⟩ ⟨-, h⟩
  simp [recvOf, Recv.received] at h
  exact h.1

/-- One expected tag: a 16-octet CGO tag of zeros sent at 7 µs. -/
def sampleTag : crypt.SendmeTag := .Cgo (Array.repeat 16#usize 0#u8)

def sampleQueue : congestion.sendme.ExpectedSendmes := ⟨⟨[(sampleTag, 7#u64)], by scalar_tac⟩⟩

example : congestion.sendme.ExpectedSendmes.validate sampleQueue
    (Array.to_slice (Array.repeat 16#usize 0#u8)) ⦃ r q' => r = .Ok 7#u64 ∧ tagsOf q' = [] ⦄ := by
  apply WP.spec_mono (validate_spec _ _)
  rintro ⟨r, q'⟩ h
  have e : validate (tagsOf sampleQueue) ((Array.to_slice (Array.repeat 16#usize 0#u8)).val.map (·.val))
      = .ok (7, []) := by
    simp [tagsOf, sampleQueue, sampleTag, tagOctets, validate, Array.to_slice]
  rw [e] at h
  obtain ⟨⟨u, hu, hv⟩, hq⟩ := h
  exact ⟨by rw [hu]; congr; exact UScalar.eq_of_val_eq (by simpa using hv), hq⟩

example : congestion.sendme.ExpectedSendmes.record ⟨⟨[], by scalar_tac⟩⟩ sampleTag 7#u64
    ⦃ q' => tagsOf q' = [(tagOctets sampleTag, 7)] ⦄ := by
  apply WP.spec_mono (record_spec _ _ _ (by simp [tagsMax]))
  intro q' h
  simpa [tagsOf] using h

example : congestion.fixed.SendWindow.should_record_tag ⟨900#u16, 100#u16, 1000#u16⟩ = ok true := by
  rw [should_record_tag_spec]; rfl

end AnonRpcTor.Proofs.FlowWindow
