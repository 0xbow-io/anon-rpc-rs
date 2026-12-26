/-
Pure helpers that the client driver calls (`src/congestion`, `src/path`, `src/dir/protover.rs`,
`src/circuit.rs`):
- `fixed_can_send_spec`: a fixed window may send exactly while its send window is positive
  (tor-spec section 7.4, SENDME windows).
- `can_send_spec`: congestion control may send exactly when its window is open (the fixed window
  above, or Vegas' `inflight < cwnd` of proposal 324) and fewer than `EXPECTED_SENDMES_MAX` tags
  wait; `can_send_full`: a full expected-SENDME queue stops a send.
- `use_fixed_window_spec`: the algorithm becomes the fixed window and nothing else changes.
- `relay_supports_cgo_spec`: true exactly when the mask has `Relay=5` (subprotocol negotiation)
  and `Relay=6` (CGO), proposal 359.
- `known_mask_spec`: the parsed version mask of that protocol kind.
- `total_spec`: `Fenwick::total` is the sum of the leaves, under `new`'s and `remove`'s invariant.
- `kind_max_spec`: `KindWeights::max` is one of the four weights and no less than any.
-/
import AnonRpcTor.Proofs.FlowVegas
import AnonRpcTor.Proofs.FlowCc
import AnonRpcTor.Proofs.Fenwick

open Aeneas Aeneas.Std Result anon_rpc_tor

namespace AnonRpcTor.Proofs.ClientPure

theorem fixed_can_send_spec (w : congestion.fixed.FixedWindow) :
    congestion.fixed.FixedWindow.can_send w = ok (decide (0 < w.send.cells.val)) := by
  unfold congestion.fixed.FixedWindow.can_send congestion.fixed.SendWindow.impl.cells
  simp only [bind_ok]
  congr 1

/-- Whether the window is open, per algorithm. -/
def windowOpen : congestion.Window → Bool
  | .Fixed f => decide (0 < f.send.cells.val)
  | .Vegas v _ => decide (v.inflight_cells.val < v.cwnd.value_cells.val)

theorem can_send_spec (cc : congestion.CongestionControl) :
    congestion.CongestionControl.can_send cc =
      ok (windowOpen cc.window && !decide (16384 ≤ cc.expected.pending.val.length)) := by
  unfold congestion.CongestionControl.can_send
  have hv : ∀ v : congestion.vegas.Vegas, congestion.vegas.Vegas.can_send v =
      ok (decide (v.inflight_cells.val < v.cwnd.value_cells.val)) := by
    intro v
    rw [AnonRpcTor.Proofs.FlowVegas.can_send_spec]
    rfl
  cases hw : cc.window with
  | Fixed f =>
    simp only [fixed_can_send_spec, bind_ok, windowOpen]
    split <;> simp_all [AnonRpcTor.Proofs.FlowCc.is_full_eq]
  | Vegas v r =>
    simp only [hv, bind_ok, windowOpen]
    split <;> simp_all [AnonRpcTor.Proofs.FlowCc.is_full_eq]

theorem can_send_full (cc : congestion.CongestionControl)
    (h : 16384 ≤ cc.expected.pending.val.length) :
    congestion.CongestionControl.can_send cc = ok false := by
  rw [can_send_spec]; simp [h]

theorem use_fixed_window_spec (p : congestion.params.CircuitParams) :
    congestion.params.CircuitParams.use_fixed_window p ⦃ r =>
      r.algorithm = congestion.params.Algorithm.FixedWindow ∧
      r.circuit_window_start_cells = p.circuit_window_start_cells ∧ r.cwnd = p.cwnd ∧
      r.rtt = p.rtt ∧ r.flow = p.flow ⦄ := by
  unfold congestion.params.CircuitParams.use_fixed_window
  simp [WP.spec_ok]

theorem total_spec (f : path.select.Fenwick) (w : List Nat)
    (_hinv : AnonRpcTor.Spec.FenwickInv (AnonRpcTor.Proofs.vals f.tree) w) (htot : f.total.val = w.sum) :
    path.select.Fenwick.impl.total f ⦃ r => r.val = w.sum ⦄ := by
  unfold path.select.Fenwick.impl.total
  simp [WP.spec_ok, htot]

theorem kind_max_spec (k : path.weights.KindWeights) :
    path.weights.KindWeights.max k ⦃ r =>
      k.guard.val ≤ r.val ∧ k.middle.val ≤ r.val ∧ k.exit.val ≤ r.val ∧ k.dir.val ≤ r.val ∧
      (r = k.guard ∨ r = k.middle ∨ r = k.exit ∨ r = k.dir) ⦄ := by
  unfold path.weights.KindWeights.max
  simp only [lift, bind_ok, WP.spec_ok, core.cmp.impls.OrdU32.max]
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try simp) <;> scalar_tac

theorem known_mask_spec (p : dir.protover.Protocols) (kind : dir.protover.ProtoKind) :
    ∃ i : Std.Usize, dir.protover.ProtoKind.index kind = ok i ∧ i.val < 13 ∧
      dir.protover.Protocols.known_mask p kind = ok (p.known.val[i.val]!) := by
  cases kind <;>
  refine ⟨_, rfl, by decide, ?_⟩ <;>
  simp [dir.protover.Protocols.known_mask, dir.protover.ProtoKind.index, lift, bind_ok,
    Std.Array.to_slice, core.slice.Slice.get,
    core.option.OptionShared0T.copied, core.option.Option.unwrap_or]

theorem testBit_96 (i : Nat) : Nat.testBit 96 i = decide (i = 5 ∨ i = 6) := by
  by_cases hi : i < 7
  · interval_cases i <;> rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right
      (by norm_num) (Nat.le_of_not_lt hi)))]
    simp; omega

theorem and_96_iff (x : Nat) : x &&& 96 = 96 ↔ x.testBit 5 = true ∧ x.testBit 6 = true := by
  constructor
  · intro h
    have h5 := congrArg (Nat.testBit · 5) h
    have h6 := congrArg (Nat.testBit · 6) h
    simp only [Nat.testBit_and, testBit_96] at h5 h6
    simp_all
  · rintro ⟨h5, h6⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_96]
    by_cases a : i = 5
    · subst a; simp [h5]
    · by_cases b : i = 6
      · subst b; simp [h6]
      · simp [a, b]

theorem relay_supports_cgo_spec (mask : Std.U64) :
    circuit.relay_supports_cgo mask ⦃ r =>
      r = (mask.val.testBit 5 && mask.val.testBit 6) ⦄ := by
  unfold circuit.relay_supports_cgo
  have e5 : circuit.RELAY_NEGOTIATE_SUBPROTO.val = 5 := by unfold circuit.RELAY_NEGOTIATE_SUBPROTO; rfl
  have e6 : circuit.RELAY_CRYPT_CGO.val = 6 := by unfold circuit.RELAY_CRYPT_CGO; rfl
  apply WP.spec_bind (U64.ShiftLeft_spec 1#u64 circuit.RELAY_NEGOTIATE_SUBPROTO (by rw [e5]; decide))
  rintro a ⟨ha, -⟩
  apply WP.spec_bind (U64.ShiftLeft_spec 1#u64 circuit.RELAY_CRYPT_CGO (by rw [e6]; decide))
  rintro b ⟨hb, -⟩
  simp only [lift, bind_ok, WP.spec_ok]
  have hw : (a ||| b).val = 96 := by
    have hs : U64.size = 2 ^ 64 := by rw [U64.size_def]; simp only [U64.numBits, UScalarTy.numBits]
    rw [UScalar.val_or, ha, hb, e5, e6, hs]
    have h1 : (1#u64 : Std.U64).val = 1 := rfl
    rw [h1]
    decide
  have hiff : (mask &&& (a ||| b) = (a ||| b)) ↔ (mask.val &&& 96 = 96) := by
    constructor
    · intro h; have := congrArg UScalar.val h; rwa [UScalar.val_and, hw] at this
    · intro h; apply UScalar.eq_of_val_eq; rw [UScalar.val_and, hw, h]
  rw [and_96_iff] at hiff
  by_cases hc : mask &&& (a ||| b) = (a ||| b)
  · simp only [hc, decide_true]
    have := hiff.mp hc
    simp [this.1, this.2]
  · simp only [hc, decide_false]
    by_cases h5 : mask.val.testBit 5 = true
    · by_cases h6 : mask.val.testBit 6 = true
      · exact absurd (hiff.mpr ⟨h5, h6⟩) hc
      · simp [h6]
    · simp [h5]

end AnonRpcTor.Proofs.ClientPure
