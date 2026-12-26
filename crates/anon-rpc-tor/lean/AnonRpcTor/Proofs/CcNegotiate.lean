/-
`congestion/negotiate.rs` against `Spec.CcNegotiate` (tor-spec's ntor-v3 extension fields and
proposal 324's negotiation): the request is the spec's, and `accept_reply` accepts exactly the
replies `accept` accepts, setting the circuit's `sendme_inc` to the response's.
-/
import AnonRpcTor.Proofs.Wire
import AnonRpcTor.Spec.CcNegotiate

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.CcNegotiate

open AnonRpcTor.Spec.CcNegotiate AnonRpcTor.Proofs

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

/-- Whether the circuit's parameters ask for congestion control: Vegas does, the fixed window
does not. -/
def ccOn (p : congestion.params.CircuitParams) : Bool :=
  match p.algorithm with
  | .FixedWindow => false
  | .Vegas _ => true

theorem congestion_control_eq (p : congestion.params.CircuitParams) :
    congestion.params.CircuitParams.congestion_control p = ok (ccOn p) := by
  unfold congestion.params.CircuitParams.congestion_control ccOn
  cases p.algorithm <;> rfl

/-- The request: `request` of whether the parameters ask for congestion control. -/
theorem request_message_spec (p : congestion.params.CircuitParams) :
    congestion.negotiate.request_message p ⦃ v => nats v.val = request (ccOn p) ⦄ := by
  unfold congestion.negotiate.request_message
  rw [congestion_control_eq, bind_ok]
  cases h : ccOn p
  · simp only [Bool.false_eq_true, if_false]
    unfold alloc.vec.Vec.push
    simp [request, nats]
    split
    · simp
    · rename_i hh; exfalso; apply hh; left; scalar_tac
  · simp only [if_true, lift, bind_ok]
    unfold alloc.vec.Vec.extend_from_slice
    simp [request, nats, CC_FIELD_REQUEST, congestion.negotiate.EXT_CC_REQUEST, Array.to_slice,
      Array.make]
    split
    · step*
      simp_all [congestion.negotiate.EXT_CC_REQUEST]
    · rename_i hh; exfalso; apply hh; scalar_tac

theorem u8_sat_add_val (x y : Std.U8) :
    (core.num.U8.saturating_add x y).val = min (x.val + y.val) 255 := by
  unfold core.num.U8.saturating_add UScalar.saturating_add
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have h1 : UScalar.max UScalarTy.U8 = 255 := by simp only [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
  rw [h1, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
  omega

theorem u8_sat_sub_val (x y : Std.U8) :
    (core.num.U8.saturating_sub x y).val = x.val - y.val := by
  unfold core.num.U8.saturating_sub UScalar.saturating_sub
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  have := x.hBounds
  rw [Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits] at *; omega)]
  omega

/-- "Client checks" on `sendme_inc`: `sendmeIncOk`. -/
theorem sendme_inc_acceptable_eq (a c : Std.U8) :
    congestion.negotiate.sendme_inc_acceptable a c = ok (sendmeIncOk a.val c.val) := by
  unfold congestion.negotiate.sendme_inc_acceptable sendmeIncOk
  have ha : a.val ≤ 255 := by scalar_tac
  simp only [lift, bind_ok]
  by_cases h0 : a.val = 0
  · have : a = 0#u8 := UScalar.eq_of_val_eq (by simp [h0])
    subst this
    simp
  · have hne : (a != 0#u8) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply h0; rw [h]; rfl
    rw [if_pos hne]
    by_cases h1 : a.val ≤ c.val + 1
    · have : a ≤ core.num.U8.saturating_add c 1#u8 := by
        show a.val ≤ _; rw [u8_sat_add_val]; simp; omega
      rw [if_pos this]
      simp only [ok.injEq, ge_iff_le]
      have e : (core.num.U8.saturating_sub c 1#u8 ≤ a) = (c.val - 1 ≤ a.val) := by
        rw [show (core.num.U8.saturating_sub c 1#u8 ≤ a) =
          ((core.num.U8.saturating_sub c 1#u8).val ≤ a.val) from rfl, u8_sat_sub_val]; simp
      simp [e, h0, h1]
    · have : ¬ a ≤ core.num.U8.saturating_add c 1#u8 := by
        show ¬ a.val ≤ _; rw [u8_sat_add_val]; simp; omega
      rw [if_neg this]
      simp [h1]

/-- One field the client takes: its `sendme_inc` and the octets after the field. -/
def oneField (b : List Nat) : Option (Nat × List Nat) :=
  (readField b).bind fun (t, body, rest) => (ccField t body).map (·, rest)

/-- A response read's result: its `sendme_inc` and the reader after it, or a refusal. -/
def resView : core.result.Result Std.U8 congestion.negotiate.NegotiationError → wire.Reader →
    Option (Nat × List Nat)
  | .Ok x, r => some (x.val, nats r.rest.val)
  | .Err _, _ => none

theorem cc_response_spec (rd : wire.Reader) :
    congestion.negotiate.cc_response rd ⦃ x => resView x.1 x.2 = oneField (nats rd.rest.val) ⦄ := by
  unfold congestion.negotiate.cc_response
  simp only [u8_eq, bind_ok]
  by_cases h2 : 2 ≤ rd.rest.val.length
  · obtain ⟨a, b, l, hl⟩ : ∃ a b l, rd.rest.val = a :: b :: l := by
      match hr : rd.rest.val, h2 with
      | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
    simp [hl, take_eq, lift, core.convert.num.FromUsizeU8.from_val_eq, core.result.Result.map_err]
    have hE : (congestion.negotiate.EXT_CC_RESPONSE).val = 2 := by simp [congestion.negotiate.EXT_CC_RESPONSE]
    by_cases hn : b.val ≤ l.length
    · simp only [hn, ite_true]
      simp [oneField, readField, nats]
      by_cases ha : a.val = 2
      · rw [if_pos (by rw [ha, hE])]
        simp [core.array.TryFromArrayCopySlice.try_from, Slice.length,
          congestion.negotiate.cc_response.closure_3.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorNegotiationError.call_once]
        by_cases hb : b.val = 1
        · obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
            cases l with
            | nil => simp [hb] at hn
            | cons x l' => exact ⟨x, l', rfl⟩
          simp [hb, ccField, ha, CC_FIELD_RESPONSE, Array.index_usize, resView, nats]
        · have hmin : ¬ min b.val l.length = 1 := by omega
          have hlen : (List.take b.val (List.map (fun x : Std.U8 => x.val) l)).length ≠ 1 := by
            simp; omega
          simp only [hmin, _root_.dite_false, bind_ok, WP.spec_ok]
          rcases hl2 : (List.take b.val (List.map (fun x : Std.U8 => x.val) l)) with _ | ⟨y, _ | ⟨z, t⟩⟩
          · simp [hl2, ccField, resView, hn]
          · rw [hl2] at hlen; exact absurd rfl hlen
          · simp [hl2, ccField, resView, hn]
      · rw [if_neg (by rw [hE]; exact ha)]
        simp [resView]
        rcases hl2 : (List.take b.val (List.map (fun x : Std.U8 => x.val) l)) with _ | ⟨y, _ | ⟨z, t⟩⟩
        · simp [ccField, hn]
        · simp [ccField, CC_FIELD_RESPONSE, ha, hn]
        · simp [ccField, hn]
    · simp [hn, oneField, readField, nats, resView,
        congestion.negotiate.cc_response.closure_2.Insts.CoreOpsFunctionFnOnceTupleTruncatedNegotiationError.call_once]
  · have hs : rd.rest.val.length = 0 ∨ rd.rest.val.length = 1 := by omega
    rcases hs with h | h
    · rw [List.length_eq_zero_iff] at h
      simp [h, resView, oneField, readField, nats, core.result.Result.map_err,
        congestion.negotiate.cc_response.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedNegotiationError.call_once]
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
      simp [hx, resView, oneField, readField, nats, core.result.Result.map_err,
        congestion.negotiate.cc_response.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedNegotiationError.call_once,
        congestion.negotiate.cc_response.closure_1.Insts.CoreOpsFunctionFnOnceTupleTruncatedNegotiationError.call_once]

theorem readResponses_succ (k : Nat) (b : List Nat) (resp : Option Nat) :
    readResponses (k + 1) b resp = match oneField b, resp with
      | some (x, rest), none => readResponses k rest (some x)
      | _, _ => none := by
  simp only [readResponses, oneField]
  rcases readField b with _ | ⟨t, body, rest⟩
  · rfl
  · simp only [Option.bind_some]
    rcases ccField t body with _ | x <;> rcases resp with _ | y <;> rfl

/-- What the loop leaves, against `readResponses`: a failure where it refuses, else its response
and the octets after the fields. -/
def LoopOut : Option (Option Nat × List Nat) →
    (Slice Std.U8 × Option Std.U8 × Option congestion.negotiate.NegotiationError) → Prop
  | none, y => y.2.2.isSome
  | some (rp, rest), y => y.2.2 = none ∧ y.2.1.map (·.val) = rp ∧ nats y.1.val = rest

/-- The loop over `N_EXTENSIONS` fields reads them as `readResponses` does. -/
theorem accept_loop_spec (it : core.ops.range.Range Std.U8) (rd : wire.Reader)
    (resp : Option Std.U8) (hle : it.start.val ≤ it.end.val) :
    congestion.negotiate.accept_reply_loop it rd resp none ⦃ y =>
      LoopOut (readResponses (it.end.val - it.start.val) (nats rd.rest.val) (resp.map (·.val)))
        y ⦄ := by
  unfold congestion.negotiate.accept_reply_loop
  apply loop.spec_decr_nat
    (fun (s : core.ops.range.Range Std.U8 × wire.Reader × Option Std.U8 ×
      Option congestion.negotiate.NegotiationError) => it.end.val - s.1.start.val)
    (fun s => s.1.end = it.end ∧ s.1.start.val ≤ it.end.val ∧ s.2.2.2 = none ∧
      readResponses (it.end.val - s.1.start.val) (nats s.2.1.rest.val) (s.2.2.1.map (·.val)) =
        readResponses (it.end.val - it.start.val) (nats rd.rest.val) (resp.map (·.val)))
  · rintro ⟨it1, r1, rs1, f1⟩ ⟨hend, hs, hf, hinv⟩
    simp only at hend hs hf hinv ⊢
    subst hf
    unfold congestion.negotiate.accept_reply_loop.body
    step as ⟨o, it2, ho, he2⟩
    by_cases hlt : it1.start.val < it1.end.val
    · rw [if_pos hlt] at ho
      obtain ⟨rfl, hs2⟩ := ho
      have hsucc : it.end.val - it1.start.val = (it.end.val - it2.start.val) + 1 := by
        rw [hend] at hlt; omega
      simp only
      step with cc_response_spec r1 as ⟨res, r2, hres⟩
      rw [hsucc, readResponses_succ, ← hres] at hinv
      have hinv2 : it2.end = it.end ∧ it2.start.val ≤ it.end.val := ⟨by rw [he2, hend], by
        rw [hend] at hlt; omega⟩
      rcases res with x | e
      · simp only [resView] at hinv
        rcases rs1 with _ | y
        · simp only [core.option.Option.replace, bind_ok, core.option.Option.is_some,
            Option.isSome_none, Bool.false_eq_true, if_false, WP.spec_ok,
            Aeneas.Std.uncurry_apply_pair]
          exact ⟨hinv2.1, hinv2.2, trivial, by simpa using hinv, by rw [hend] at hlt; omega⟩
        · simp only [core.option.Option.replace, bind_ok, core.option.Option.is_some,
            Option.isSome_some, if_true, WP.spec_ok, Aeneas.Std.uncurry_apply_pair]
          simp only [Option.map_some] at hinv
          rw [← hinv]
          simp [LoopOut]
      · simp only [resView] at hinv
        simp only [bind_ok, core.option.Option.is_some, Option.isSome_some, if_true, WP.spec_ok,
          Aeneas.Std.uncurry_apply_pair]
        rw [← hinv]
        simp [LoopOut]
    · rw [if_neg hlt] at ho
      obtain ⟨rfl, -⟩ := ho
      have h0 : it.end.val - it1.start.val = 0 := by rw [hend] at hlt; omega
      rw [h0] at hinv
      simp only [WP.spec_ok, ← hinv, readResponses]
      simp [LoopOut]
  · exact ⟨rfl, hle, rfl, rfl⟩

/-- `accept_reply` (tor-spec's extension fields, proposal 324's client checks, Arti's policy):
it accepts exactly the replies `accept` accepts; on refusal and on a plain accept the parameters
stay, and on a response the circuit's `sendme_inc` becomes the response's. -/
theorem accept_reply_spec (params : congestion.params.CircuitParams) (msg : Slice Std.U8) :
    congestion.negotiate.accept_reply params msg ⦃ x =>
      match accept (ccOn params) params.cwnd.sendme_inc_cells.val (nats msg.val) with
      | none => (∃ e, x.1 = .Err e) ∧ x.2 = params
      | some none => x.1 = .Ok () ∧ x.2 = params
      | some (some inc) => x.1 = .Ok () ∧ ∃ s : Std.U8, s.val = inc ∧
          x.2 = { params with cwnd := { params.cwnd with sendme_inc_cells := s } } ⦄ := by
  unfold congestion.negotiate.accept_reply
  simp only [wire.Reader.new, u8_eq, bind_ok]
  by_cases h1 : 1 ≤ msg.val.length
  · obtain ⟨n, rest, hl⟩ : ∃ n rest, msg.val = n :: rest := by
      cases hm : msg.val with
      | nil => simp [hm] at h1
      | cons n rest => exact ⟨n, rest, rfl⟩
    simp only [h1, _root_.dite_true, core.result.Result.map_err, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry_apply_pair]
    simp only [hl, List.getElem_cons_zero, List.drop_one, List.tail_cons]
    step with accept_loop_spec { start := 0#u8, «end» := n } _ none (by simp) as ⟨s, resp, fail, hpost⟩
    simp only [Option.map_none] at hpost
    have hrest : nats (List.drop 1 (n :: rest)) = nats rest := rfl
    simp only [Slice.from_val, Nat.sub_zero] at hpost
    have hacc : nats (n :: rest) = n.val :: nats rest := rfl
    rw [hacc]
    simp only [accept]
    rcases hR : readResponses n.val (nats rest) none with _ | ⟨rp, rest'⟩
    · rw [hR] at hpost
      obtain ⟨e, rfl⟩ := Option.isSome_iff_exists.mp hpost
      simp
    · rw [hR] at hpost
      obtain ⟨rfl, hrp, hs⟩ := hpost
      simp only [wire.Reader.is_empty, core.slice.Slice.is_empty, bind_ok, Slice.length,
        congestion_control_eq, decide_eq_true_eq]
      by_cases hse : s.val.length = 0
      · have hr' : rest' = [] := by
          rw [← hs]; simp [List.length_eq_zero_iff.mp hse]
        subst hr'
        simp only [hse, if_true]
        cases hon : ccOn params <;> rcases resp with _ | y <;> simp at hrp <;> subst hrp
        · simp
        · simp
        · simp
        · simp only [if_true, congestion.params.CircuitParams.impl.cwnd, bind_ok,
            sendme_inc_acceptable_eq]
          by_cases hok : sendmeIncOk y.val params.cwnd.sendme_inc_cells.val
          · have hy : y > 0#u8 := by
              simp only [sendmeIncOk, Bool.and_eq_true, bne_iff_ne] at hok
              show (0#u8).val < y.val
              simp; omega
            simp only [hok, if_true, congestion.params.CircuitParams.set_sendme_inc, massert, hy,
              bind_ok, WP.spec_ok]
            exact ⟨trivial, y, rfl, rfl⟩
          · simp [hok]
      · have hr' : rest' ≠ [] := by
          rw [← hs]; simpa [List.length_eq_zero_iff] using hse
        simp only [hse, if_false, WP.spec_ok]
        rcases rest' with _ | ⟨q, qs⟩
        · exact absurd rfl hr'
        · simp
  · have h0 : msg.val = [] := by
      cases hm : msg.val with
      | nil => rfl
      | cons _ _ => simp [hm] at h1
    simp [h1, h0, accept, nats, core.result.Result.map_err,
      congestion.negotiate.accept_reply.closure.Insts.CoreOpsFunctionFnOnceTupleTruncatedNegotiationError.call_once]

end AnonRpcTor.Proofs.CcNegotiate
