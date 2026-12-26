/-
`circuit::Ntor3Request` and `circuit::hop_format` (`src/circuit.rs`) against
`Spec.Ntor3Request`.

- `message_spec`: each request's message is `encode` of it, the extension list of proposals 324,
  332 and 359.
- `extension_spec`: `extension` reads one field as `CcNegotiate.readField` does.
- `requests_cgo_eq`: a subprotocol body asks for CGO as `asksCgo` reads it.
- `of_spec`: `Ntor3Request::of` reads a message as `classify` does; `of_message` reads each
  request's own message back as that request.
- `hop_format_spec`: a hop uses the CGO relay format (`V1`) exactly when its key is ntor-v3 and
  its request asked for CGO. A hop is only built once `Circuit::finish` accepts the reply, and
  `finish` keys a CGO hop for a CGO request and a tor1 hop otherwise (`finish_cgo` and
  `finish_ntor3_tor1` in `Circuit.lean`), so the format matches the hop's keys.
- `relay_supports_cgo_spec` (in `ClientPure`) reads the relay's `Relay=` mask for 5 and 6.
-/
import AnonRpcTor.Proofs.Wire
import AnonRpcTor.Proofs.OnionNetdocLeaf
import AnonRpcTor.Spec.Ntor3Request

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs.Ntor3Request

open AnonRpcTor.Spec.CcNegotiate AnonRpcTor.Spec.Ntor3Request AnonRpcTor.Proofs

/-- The specification's request for the code's. -/
def reqOf : circuit.Ntor3Request → Request
  | .Plain => .plain
  | .CongestionControl => .congestionControl
  | .Cgo => .cgo

theorem reqOf_injective : Function.Injective reqOf := by
  intro a b h; cases a <;> cases b <;> first | rfl | cases h

theorem message_spec (r : circuit.Ntor3Request) :
    circuit.Ntor3Request.message r ⦃ s => nats s.val = encode (reqOf r) ⦄ := by
  cases r <;>
    simp [circuit.Ntor3Request.message, reqOf, encode, Array.to_slice, Array.make, Slice.from_val,
      congestion.negotiate.EXT_CC_REQUEST, circuit.EXT_SUBPROTOCOL_REQUEST, circuit.PROTOCOL_RELAY,
      circuit.RELAY_CRYPT_CGO, CC_FIELD_REQUEST, SUBPROTOCOL_REQUEST, PROTOCOL_RELAY,
      RELAY_CRYPT_CGO]

/-- A field read's result: its type, body and the octets after it. -/
def fieldView (o : Option (Std.U8 × Slice Std.U8)) (r : wire.Reader) :
    Option (Nat × List Nat × List Nat) :=
  o.map fun (k, b) => (k.val, nats b.val, nats r.rest.val)

theorem extension_spec (r : wire.Reader) :
    circuit.extension r ⦃ o r' => fieldView o r' = readField (nats r.rest.val) ⦄ := by
  unfold circuit.extension
  simp only [u8_eq, bind_ok]
  by_cases h2 : 2 ≤ r.rest.val.length
  · obtain ⟨a, b, l, hl⟩ : ∃ a b l, r.rest.val = a :: b :: l := by
      match hr : r.rest.val, h2 with
      | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
    simp [hl, take_eq, lift, core.convert.num.FromUsizeU8.from_val_eq]
    by_cases hn : b.val ≤ l.length
    · simp [hn, fieldView, readField, nats, List.map_take, List.map_drop]
    · simp [hn, fieldView, readField, nats]
  · have hs : r.rest.val.length = 0 ∨ r.rest.val.length = 1 := by omega
    rcases hs with h | h
    · rw [List.length_eq_zero_iff] at h
      simp [h, fieldView, readField, nats]
    · obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h
      simp [hx, fieldView, readField, nats]

theorem anyM_ok {α : Type} (f : α → Result Bool) (g : α → Bool) (hf : ∀ x, f x = ok (g x))
    (l : List α) : List.anyM f l = ok (l.any g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.anyM, hf, List.any_cons]
    cases g x <;> simp [ih]; rfl

theorem requests_cgo_eq (body : Slice Std.U8) :
    circuit.requests_cgo body = ok (asksCgo (nats body.val)) := by
  unfold circuit.requests_cgo core.slice.Slice.as_chunks
  rw [if_neg (by simp)]
  simp only [bind_ok, Aeneas.Std.uncurry_apply_pair, core.slice.Slice.is_empty, Slice.length]
  simp only [Slice.from_val, List.length_drop, asksCgo, nats, List.length_map]
  by_cases he : body.val.length % 2 = 0
  · have h0 : body.val.length - 2 * (body.val.length / 2) = 0 := by omega
    simp only [he, core.slice.Slice.contains]
    rw [anyM_ok _ _ (fun w => AnonRpcTor.Proofs.OnionNetdoc.array_u8_eq _ w)]
    have h2 : (2#usize : Std.Usize).val = 2 := rfl
    simp only [h2, h0, decide_true, if_true, bind_ok, Slice.from_val]
    congr 2
    have hP : ∀ x : Std.U8, circuit.PROTOCOL_RELAY = x ↔ x.val = 2 := by
      intro x; unfold circuit.PROTOCOL_RELAY
      exact ⟨fun h => by rw [← h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
    have hC : ∀ x : Std.U8, circuit.RELAY_CRYPT_CGO = x ↔ x.val = 6 := by
      intro x; unfold circuit.RELAY_CRYPT_CGO
      exact ⟨fun h => by rw [← h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
    have key : ∀ m (hm : m < body.val.length / 2),
        (body.val.drop (2 * m)).take 2 = [body.val[2 * m]'(by omega), body.val[2 * m + 1]'(by omega)] := by
      intro m hm
      have q1 : 2 * m < body.val.length := by omega
      have q2 : 2 * m + 1 < body.val.length := by omega
      rw [List.drop_eq_getElem_cons q1, List.drop_eq_getElem_cons q2]
      rfl
    have hcv : ∀ x : Fin (body.val.length / (2#usize : Std.Usize).val),
        (chunkOf 2#usize body.val x).val = (body.val.drop (2 * x.val)).take 2 := by
      intro x; simp [chunkOf]
    have hnv : ∀ h, (Array.make 2#usize [circuit.PROTOCOL_RELAY, circuit.RELAY_CRYPT_CGO]
        h).val = [circuit.PROTOCOL_RELAY, circuit.RELAY_CRYPT_CGO] := by
      intro h; simp [Array.make]
    rw [Bool.eq_iff_iff, List.any_map, List.any_eq_true]
    simp only [Function.comp, hcv, hnv, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi⟩
      have hm : i.val < body.val.length / 2 := by simpa [h2] using i.isLt
      refine ⟨i.val, hm, ?_⟩
      rw [key i.val hm] at hi
      simp only [List.cons.injEq, and_true] at hi
      rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
      simp only [List.getElem_map, PROTOCOL_RELAY, RELAY_CRYPT_CGO]
      exact ⟨(hP _).mp hi.1, (hC _).mp hi.2⟩
    · rintro ⟨m, hm, ha, hb⟩
      refine ⟨⟨m, by simpa [h2] using hm⟩, ?_⟩
      simp only
      rw [key m hm]
      rw [getElem!_pos _ _ (by simp; omega)] at ha
      rw [getElem!_pos _ _ (by simp; omega)] at hb
      simp only [List.getElem_map, PROTOCOL_RELAY, RELAY_CRYPT_CGO] at ha hb
      simp only [List.cons.injEq, and_true]
      exact ⟨(hP _).mpr ha, (hC _).mpr hb⟩
  · have h0 : ¬ body.val.length - 2 * (body.val.length / 2) = 0 := by omega
    simp [h0, he]

theorem readRequests_succ (k : Nat) (b : List Nat) (cc cgo : Bool) :
    readRequests (k + 1) b cc cgo = match readField b with
      | none => none
      | some (t, body, rest) =>
        match (if t = SUBPROTOCOL_REQUEST then asksCgo body else some false) with
        | none => none
        | some w => readRequests k rest (cc || decide (t = CC_FIELD_REQUEST)) (cgo || w) := rfl

/-- What the loop leaves, against `readRequests`: not framed where it refuses, else its two
flags and the octets after the fields. -/
def LoopOut : Option (Bool × Bool × List Nat) → wire.Reader × Bool × Bool × Bool → Prop
  | none, y => y.2.2.2 = false
  | some (cc, cgo, rest), y => y.2.2.2 = true ∧ y.2.1 = cc ∧ y.2.2.1 = cgo ∧ nats y.1.rest.val = rest

theorem u8_eq_iff_val (x y : Std.U8) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- The loop over `N_EXTENSIONS` fields reads them as `readRequests` does. -/
theorem of_loop_spec (it : core.ops.range.Range Std.U8) (rd : wire.Reader) (cc cgo : Bool)
    (hle : it.start.val ≤ it.end.val) :
    circuit.Ntor3Request.of_loop it rd cc cgo ⦃ y =>
      LoopOut (readRequests (it.end.val - it.start.val) (nats rd.rest.val) cc cgo) y ⦄ := by
  unfold circuit.Ntor3Request.of_loop
  apply loop.spec_decr_nat
    (fun (s : core.ops.range.Range Std.U8 × wire.Reader × Bool × Bool) =>
      it.end.val - s.1.start.val)
    (fun s => s.1.end = it.end ∧ s.1.start.val ≤ it.end.val ∧
      readRequests (it.end.val - s.1.start.val) (nats s.2.1.rest.val) s.2.2.1 s.2.2.2 =
        readRequests (it.end.val - it.start.val) (nats rd.rest.val) cc cgo)
  · rintro ⟨it1, r1, cc1, cgo1⟩ ⟨hend, hs, hinv⟩
    simp only at hend hs hinv ⊢
    unfold circuit.Ntor3Request.of_loop.body
    step as ⟨o, it2, ho, he2⟩
    by_cases hlt : it1.start.val < it1.end.val
    · rw [if_pos hlt] at ho
      obtain ⟨rfl, hs2⟩ := ho
      have hsucc : it.end.val - it1.start.val = (it.end.val - it2.start.val) + 1 := by
        rw [hend] at hlt; omega
      simp only
      step with extension_spec r1 as ⟨fo, r2, hf⟩
      rw [hsucc, readRequests_succ, ← hf] at hinv
      have hinv2 : it2.end = it.end ∧ it2.start.val ≤ it.end.val := ⟨by rw [he2, hend], by
        rw [hend] at hlt; omega⟩
      rcases fo with _ | ⟨kind, body⟩
      · simp only [fieldView, Option.map_none] at hinv
        simp only [WP.spec_ok, LoopOut, ← hinv]
      · simp only [fieldView, Option.map_some] at hinv
        have hk3 : (kind = circuit.EXT_SUBPROTOCOL_REQUEST) ↔ kind.val = SUBPROTOCOL_REQUEST := by
          rw [u8_eq_iff_val]; unfold circuit.EXT_SUBPROTOCOL_REQUEST; rfl
        have hk1 : (kind = congestion.negotiate.EXT_CC_REQUEST) ↔ kind.val = CC_FIELD_REQUEST := by
          rw [u8_eq_iff_val]; unfold congestion.negotiate.EXT_CC_REQUEST; rfl
        have hw : (if kind = circuit.EXT_SUBPROTOCOL_REQUEST then circuit.requests_cgo body
            else ok (some false)) =
            ok (if kind.val = SUBPROTOCOL_REQUEST then asksCgo (nats body.val) else some false) := by
          by_cases h3 : kind.val = SUBPROTOCOL_REQUEST
          · rw [if_pos (hk3.mpr h3), if_pos h3, requests_cgo_eq]
          · rw [if_neg (fun h => h3 (hk3.mp h)), if_neg h3]
        simp only [Aeneas.Std.uncurry_apply_pair, hw, bind_ok]
        rcases hA : (if kind.val = SUBPROTOCOL_REQUEST then asksCgo (nats body.val) else some false)
          with _ | w
        · rw [hA] at hinv
          simp only [WP.spec_ok, LoopOut, ← hinv]
        · rw [hA] at hinv
          simp only [WP.spec_ok]
          refine ⟨hinv2.1, hinv2.2, ?_, by rw [hend] at hlt; omega⟩
          rw [← hinv]
          congr 2
          exact decide_eq_decide.mpr hk1
    · rw [if_neg hlt] at ho
      obtain ⟨rfl, -⟩ := ho
      have h0 : it.end.val - it1.start.val = 0 := by rw [hend] at hlt; omega
      rw [h0] at hinv
      simp only [WP.spec_ok, ← hinv, readRequests]
      simp [LoopOut]
  · exact ⟨rfl, hle, rfl⟩

/-- `Ntor3Request::of` reads a message as `classify` does. -/
theorem of_spec (m : Slice Std.U8) :
    circuit.Ntor3Request.of m ⦃ o => o.map reqOf = classify (nats m.val) ⦄ := by
  unfold circuit.Ntor3Request.of
  simp only [wire.Reader.new, u8_eq, bind_ok]
  by_cases h1 : 1 ≤ m.val.length
  · obtain ⟨n, rest, hl⟩ : ∃ n rest, m.val = n :: rest := by
      cases hm : m.val with
      | nil => simp [hm] at h1
      | cons n rest => exact ⟨n, rest, rfl⟩
    simp only [h1, _root_.dite_true, core.result.Result.ok, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch, Aeneas.Std.uncurry_apply_pair]
    simp only [hl, List.getElem_cons_zero, List.drop_one, List.tail_cons]
    step with of_loop_spec { start := 0#u8, «end» := n } _ false false (by simp) as
      ⟨r2, cc, cgo, framed, hpost⟩
    simp only [Slice.from_val, Nat.sub_zero] at hpost
    have hacc : nats (n :: rest) = n.val :: nats rest := rfl
    rw [hacc]
    simp only [classify]
    rcases hR : readRequests n.val (nats rest) false false with _ | ⟨cc', cgo', rest'⟩
    · rw [hR] at hpost
      simp only [LoopOut] at hpost
      simp [hpost]
    · rw [hR] at hpost
      obtain ⟨rfl, rfl, rfl, hs⟩ := hpost
      simp only [wire.Reader.is_empty, core.slice.Slice.is_empty, bind_ok, Slice.length,
        if_true, decide_eq_true_eq]
      by_cases hse : r2.rest.val.length = 0
      · have hr' : rest' = [] := by
          rw [← hs]; simp [List.length_eq_zero_iff.mp hse]
        subst hr'
        simp only [hse, if_true]
        cases cc <;> cases cgo <;> simp [reqOf]
      · have hr' : rest' ≠ [] := by
          rw [← hs]; simpa [List.length_eq_zero_iff] using hse
        simp only [hse, if_false, WP.spec_ok]
        rcases rest' with _ | ⟨q, qs⟩
        · exact absurd rfl hr'
        · simp
  · have h0 : m.val = [] := by
      cases hm : m.val with
      | nil => rfl
      | cons _ _ => simp [hm] at h1
    simp [h0, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, classify]

/-- Each request's message reads back as that request. -/
theorem of_message (r : circuit.Ntor3Request) :
    circuit.Ntor3Request.message r ⦃ s => circuit.Ntor3Request.of s ⦃ o => o = some r ⦄ ⦄ := by
  apply WP.spec_mono (message_spec r)
  intro s hs
  apply WP.spec_mono (of_spec s)
  intro o ho
  rw [hs, classify_encode] at ho
  rcases o with _ | o
  · simp at ho
  · simp only [Option.map_some, Option.some.injEq] at ho
    rw [reqOf_injective ho]

/-- A hop uses the CGO relay format exactly when its key is ntor-v3 and its request asked for
CGO; any other hop uses the original format. -/
theorem hop_format_spec (key : circuit.HopKey) (m : Slice Std.U8) :
    circuit.hop_format key m ⦃ f => f = (match key with
      | .Ntor3 _ => if classify (nats m.val) = some .cgo then .V1 else .V0
      | _ => .V0) ⦄ := by
  unfold circuit.hop_format
  apply WP.spec_bind (of_spec m)
  intro o ho
  rw [← ho]
  cases key with
  | Fast => simp [WP.spec_ok]
  | Ntor _ => simp [WP.spec_ok]
  | Ntor3 _ =>
    rcases o with _ | r
    · simp [WP.spec_ok]
    · cases r <;> simp [WP.spec_ok, reqOf]

end AnonRpcTor.Proofs.Ntor3Request
