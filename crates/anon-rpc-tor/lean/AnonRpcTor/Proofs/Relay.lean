/-
`src/relay.rs` against tor-spec's relay cells and relay messages (`Spec.Relay`).

The relay cell header: `RelayCommand::from_u8` and `RelayCell::command` name exactly the commands
the crate implements and refuse every other number, torspec's unimplemented commands included
(`relayCmdOf_none_iff`). `RelayCell::decode` is `Spec.parseRelay` on every body and refuses only a
`Length` over 498 (`relay_decode_spec`). `encode` writes `Spec.encodeRelay`, with four zero octets
and then the generator's octets as padding (`relay_encode_spec`), fails its assertion on `Data`
longer than 498 octets (`relay_encode_too_long`), and decoding what it wrote gives the message back
(`relay_decode_encode`).

The relay messages: `Connected::parse`, `parse_sendme`, `parse_extended2` and `parse_resolved` are
`Spec.parseConnected`, `Spec.parseSendme`, `Spec.parseExtended2` and `Spec.parseResolved` on every
input, refusals included; `end_reason` is `Spec.endReason`; `sendme_v1` writes
`Spec.encodeSendmeV1` and reads back (`sendme_round_trip`). `LinkSpecifier::write` appends the
specifier's `Spec.LinkSpec.encode`, unrecognized types included, and refuses one too long for
`LSLEN` (`link_write_spec`). `extend2` writes `Spec.extend2Body` and fails with `LengthTooLarge`
where that is `none`: more than 255 link specifiers, one too long for `LSLEN`, or an onionskin
too long for `HLEN` (`extend2_spec`). `begin` writes `Spec.encodeBegin`, the port in decimal
from `Nat.toDigits` (`begin_spec`), for a host that leaves room for the body in a `Vec`.
-/
import AnonRpcTor.Proofs.Cell
import AnonRpcTor.Spec.Relay

open Aeneas Aeneas.Std Result
open anon_rpc_tor

namespace AnonRpcTor.Proofs

open AnonRpcTor.Spec

/-- The command's number in torspec's relay command table. -/
def relayCmdNum : relay.RelayCommand → Nat
  | .Begin => 1 | .Data => 2 | .End => 3 | .Connected => 4 | .Sendme => 5 | .Extended => 7
  | .Truncate => 8 | .Truncated => 9 | .Drop => 10 | .Resolve => 11 | .Resolved => 12
  | .BeginDir => 13 | .Extend2 => 14 | .Extended2 => 15 | .EstablishRendezvous => 33
  | .Introduce1 => 34 | .Rendezvous2 => 37 | .RendezvousEstablished => 39 | .IntroduceAck => 40
  | .Xoff => 43 | .Xon => 44

/-- Every relay command, in the order of the table. -/
def relayCommandsImplemented : List relay.RelayCommand :=
  [.Begin, .Data, .End, .Connected, .Sendme, .Extended, .Truncate, .Truncated, .Drop, .Resolve,
    .Resolved, .BeginDir, .Extend2, .Extended2, .EstablishRendezvous, .Introduce1, .Rendezvous2,
    .RendezvousEstablished, .IntroduceAck, .Xoff, .Xon]

/-- The relay command whose number is `n`. -/
def relayCmdOf (n : Nat) : Option relay.RelayCommand :=
  relayCommandsImplemented.find? (fun c => relayCmdNum c == n)

theorem relayCmdNum_mem (c : relay.RelayCommand) : relayCmdNum c ∈ relayCommands := by
  cases c <;> decide

/-- The commands of torspec's table that `RelayCommand::from_u8` doesn't name. -/
theorem relayCmdOf_none_iff (n : Nat) :
    relayCmdOf n = none ↔ n ∉ relayCommands ∨ n ∈ [6, 19, 20, 21, 22, 32, 35, 36, 38, 41, 42] := by
  by_cases hn : n ≤ 44
  · interval_cases n <;> decide
  · have h1 : n ∉ relayCommands := by simp [relayCommands]; omega
    simp only [h1, not_false_eq_true, true_or, iff_true, relayCmdOf, List.find?_eq_none]
    intro c _
    cases c <;> simp [relayCmdNum] <;> omega

theorem relayCmdOf_num {n : Nat} {c : relay.RelayCommand} (h : relayCmdOf n = some c) :
    relayCmdNum c = n := by
  have := List.find?_some h
  simpa using this

theorem relayCmdOf_relayCmdNum (c : relay.RelayCommand) : relayCmdOf (relayCmdNum c) = some c := by
  cases c <;> rfl

theorem relay_from_u8_eq (v : Std.U8) : relay.RelayCommand.from_u8 v = ok (relayCmdOf v.val) := by
  unfold relay.RelayCommand.from_u8
  split
  all_goals try simp (disch := omega) only [u8_lit] at *
  all_goals try rfl
  have : relayCmdOf v.val = none := by
    rw [relayCmdOf_none_iff]
    simp only [UScalar.eq_equiv] at *
    simp (disch := omega) only [u8_lit] at *
    simp only [imp_false] at *
    simp only [relayCommands, List.mem_cons, List.not_mem_nil, or_false]
    omega
  rw [this]


attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual

theorem u16_make_be (l : List Std.U8) (h : l.length = (2#usize : Std.Usize).val) :
    (core.num.U16.from_be_bytes (Array.make 2#usize l h)).val = be (nats l) := by
  rw [u16_from_be]; simp

/-- A relay cell decode's result as the specification's reader: the command, StreamID and `Data`,
or `none` for a refusal. -/
def relayView : core.result.Result relay.RelayCell relay.RelayError → Option (Nat × Nat × List Nat)
  | .Ok c => some (c.command.val, c.stream_id.val, nats c.data.val)
  | .Err _ => none

/-- `RelayCell::decode` reads every 509-octet body as `Spec.parseRelay` does; its only refusal is
`LengthTooLarge`. -/
theorem relay_decode_spec (body : Array Std.U8 509#usize) :
    relay.RelayCell.decode body ⦃ r =>
      relayView r = (parseRelay (nats body.val)).map (fun p => (p.1.cmd, p.1.streamId, p.2)) ∧
      ∀ e, r = .Err e → e = .LengthTooLarge ⦄ := by
  have hl : body.val.length = 509 := by simp
  unfold relay.RelayCell.decode
  simp only [Array.to_slice, lift, bind_ok, wire.Reader.new, u8_eq, Slice.from_val, hl]
  simp only [take_eq, u16_eq, hl]
  simp [relay.RELAY_DATA_MAX, u16_from_be, relayView, parseRelay, relayDataMax,
    relayHeaderLen, cellBodyLen, nats, List.map_take, List.map_drop, hl]
  split_ifs with hb hb'
  · simp
  · simp [u16_make_be, nats, List.map_take, List.map_drop]
  · omega


theorem relay_command_eq (c : relay.RelayCell) :
    relay.RelayCell.impl.command c = ok (match relayCmdOf c.command.val with
      | some x => .Ok x
      | none => .Err (.UnknownCommand c.command)) := by
  unfold relay.RelayCell.impl.command
  rw [relay_from_u8_eq]
  cases relayCmdOf c.command.val <;> simp [core.option.Option.ok_or]

theorem relay_read_discriminant (c : relay.RelayCommand) :
    (UScalar.cast .U8 (read_discriminant c)).val = relayCmdNum c := by
  cases c <;> rfl

/-- The padding octets `encode` draws from the generator for `room` octets of padding, and the
generator after: none when fewer than four octets of padding fit. -/
def paddingDraw (g : rng.Drbg) (room : Nat) : List Std.U8 × rng.Drbg :=
  if 4 ≤ room then ((rng.Drbg.paddingStream g (room - 4)).1.val, (rng.Drbg.paddingStream g (room - 4)).2)
  else ([], g)

/-- `fill_padding` writes the generator's next `n` padding octets over `n` octets. The length is
a parameter so that a caller can name it: the stream's type depends on it. -/
theorem fill_padding_spec (g : rng.Drbg) (out : Slice Std.U8) (n : Nat) (hn : out.length = n) :
    rng.Drbg.fill_padding g out ⦃ g' r =>
      r.val = (rng.Drbg.paddingStream g n).1.val ∧ g' = (rng.Drbg.paddingStream g n).2 ⦄ := by
  subst hn
  simp [rng.Drbg.fill_padding]

theorem list_two {α : Type} (l : List α) (h : l.length = 2) :
    ∃ x0 x1, l = [x0, x1] := by
  match l, h with
  | [x0, x1], _ => exact ⟨x0, x1, rfl⟩

/-- The header `encode` writes, as octets. -/
theorem relay_header_nats (command : relay.RelayCommand) (sid len : Std.U16) (a a1 : Array Std.U8 2#usize)
    (ha : a.val = List.map (UScalar.mk (ty := .U8)) sid.bv.toBEBytes)
    (ha1 : a1.val = List.map (UScalar.mk (ty := .U8)) len.bv.toBEBytes) (h0 h1 h2 h3) :
    nats [UScalar.cast UScalarTy.U8 (read_discriminant command), 0#u8, 0#u8, a.val[0]'h0,
      a.val[1]'h1, 0#u8, 0#u8, 0#u8, 0#u8, a1.val[0]'h2, a1.val[1]'h3] =
      relayHeaderOctets ⟨relayCmdNum command, 0, sid.val, 0, len.val⟩ := by
  have hs : nats a.val = beBytes 2 sid.val := by
    rw [← u16_to_be]; simp [nats, ha, core.num.U16.to_be_bytes]
  have hl : nats a1.val = beBytes 2 len.val := by
    rw [← u16_to_be]; simp [nats, ha1, core.num.U16.to_be_bytes]
  obtain ⟨x0, x1, hx⟩ := list_two a.val (by simp)
  obtain ⟨y0, y1, hy⟩ := list_two a1.val (by simp)
  simp only [hx, hy, nats, List.map_cons, List.map_nil] at hs hl ⊢
  simp only [List.getElem_cons_zero, List.getElem_cons_succ]
  rw [relayHeaderOctets, ← hs, ← hl, relay_read_discriminant]
  simp [beBytes]

theorem relay_encode_spec (command : relay.RelayCommand) (stream_id : Std.U16)
    (data : Slice Std.U8) (g : rng.Drbg) (hd : data.length ≤ relayDataMax) :
    relay.encode command stream_id data g ⦃ body g' =>
      nats body.val = encodeRelay (relayCmdNum command) stream_id.val (nats data.val)
        (nats (paddingDraw g (relayDataMax - data.length)).1) ∧
      g' = (paddingDraw g (relayDataMax - data.length)).2 ⦄ := by
  have hd' : data.len.val ≤ 498 := by simpa [relayDataMax, relayHeaderLen, cellBodyLen] using hd
  unfold relay.encode
  step*
  all_goals try (simp only [relay.RELAY_DATA_MAX]; scalar_tac; done)
  all_goals try omega
  all_goals try (simp only [Slice.length, s_post, Array.repeat_val, List.length_replicate,
    relay.RELAY_HEADER_LEN]; scalar_tac; done)
  all_goals try (rw [head_post, s1_post]; simp [Array.to_slice, relay.RELAY_HEADER_LEN]; done)
  all_goals try (simp only [head_post1, Slice.length, s_post, Array.repeat_val,
    List.length_replicate, relay.RELAY_HEADER_LEN]; scalar_tac; done)
  have hpv : padding.val = List.replicate (498 - data.length) 0#u8 := by
    simp only [payload_post3, head_post3, s_post, relay.RELAY_HEADER_LEN, Array.repeat_val,
      List.drop_replicate]
    congr 1
  have hpl : padding.length = 498 - data.length := by simp [Slice.length, hpv]
  unfold core.slice.Slice.get_mut
  simp only [core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.get_mut, relay.PADDING_ZEROS]
  have hhead := relay_header_nats command stream_id i2 a a1 a_post a1_post (by simp) (by simp)
    (by simp) (by simp)
  have hi2 : i2.val = data.length := by simp [i2_post, r_post, core.result.Result.unwrap_or, r_post1]
  have hs1 : nats s1.val = relayHeaderOctets ⟨relayCmdNum command, 0, stream_id.val, 0,
      data.length⟩ := by
    rw [← hi2, ← hhead, s1_post, i3_post, stream_high_post, stream_low_post, len_high_post,
      len_low_post]
    simp [Array.to_slice]
  have hsl : s.length = 509 := by
    simp only [Slice.length, s_post, Array.repeat_val, List.length_replicate]; rfl
  have hrl : rest.length = 498 := by simp [head_post1, hsl, relay.RELAY_HEADER_LEN]
  have hdl : data.len.val = data.length := by simp [Slice.len]
  have hpl' : padding.val.length = relayDataMax - data.length := by
    simp [relayDataMax, relayHeaderLen, cellBodyLen, ← hpl, Slice.length]
  have hrm : relayDataMax - data.length = 498 - data.length := by
    simp [relayDataMax, relayHeaderLen, cellBodyLen]
  rw [head1_post, payload1_post, to_slice_mut_back_post]
  have hs1l : s1.length = 11 := by simp [s1_post, Array.to_slice]
  have fin : ∀ Y : Slice Std.U8, Y.length = padding.length →
      nats ((Array.repeat 509#usize 0#u8).from_slice (split_at_mut_back (s1,
        split_at_mut_back1 (data, Y)))).val = nats s1.val ++ nats data.val ++ nats Y.val := by
    intro Y hY
    obtain ⟨h1, h1l⟩ := payload_post4 data Y (by simp [Slice.length, Slice.len])
      (by rw [hY, payload_post1])
    obtain ⟨h2, h2l⟩ := head_post4 s1 (split_at_mut_back1 (data, Y))
      (by simp [hs1l, relay.RELAY_HEADER_LEN]) (by rw [h1l, head_post1])
    rw [Array.from_slice_val _ _ (by rw [← Slice.length, h2l, hsl]; rfl), h2, h1]
    simp [nats]
  have henc : ∀ R : List Std.U8, R.length = relayDataMax - data.length - 4 →
      nats s1.val ++ nats data.val ++ nats (List.replicate (min 4 (relayDataMax - data.length))
        0#u8 ++ R) = encodeRelay (relayCmdNum command) stream_id.val (nats data.val) (nats R) := by
    intro R _
    rw [hs1, encodeRelay, relayPadding]
    simp [nats, Slice.length]
  by_cases hp : 4 ≤ padding.length
  · have hc : 4#usize ≤ padding.len ∧ padding.len.val ≤ padding.length :=
      ⟨by scalar_tac, by simp [Slice.len, Slice.length]⟩
    rw [if_pos hc]
    simp only [bind_ok]
    have hout : (List.slice (4#usize : Std.Usize).val padding.len.val padding.val).length =
        relayDataMax - data.length - 4 := by
      simp [List.slice_length, Slice.len, hpl']
    step with fill_padding_spec g (Slice.from (List.slice (4#usize : Std.Usize).val padding.len.val
      padding.val) (by rw [hout]; scalar_tac)) (relayDataMax - data.length - 4)
      (by simp only [Slice.length, Slice.from_val, hout])
      as ⟨g', R, hRv, hg'⟩
    have hRl' : R.val.length = relayDataMax - data.length - 4 := by
      rw [hRv]; exact (g.paddingStream _).1.property
    have hcond : R.length = padding.len.val - (4#usize : Std.Usize).val := by
      simp only [Slice.length, hRl', Slice.len, hpl']; rfl
    have h4 : 4 ≤ 498 - data.length := by omega
    have hX : List.setSlice! padding.val (4#usize : Std.Usize).val R.val =
        List.replicate 4 0#u8 ++ R.val := by
      have h4u : (4#usize : Std.Usize).val = 4 := rfl
      rw [hpv, List.setSlice!]
      simp only [List.length_replicate, List.take_replicate, hRl', hrm, h4u, Nat.min_self,
        List.drop_replicate, Nat.min_eq_left h4]
      rw [List.take_of_length_le (by rw [hRl', hrm])]
      simp only [show 498 - data.length - (4 + (498 - data.length - 4)) = 0 by omega,
        List.replicate_zero, List.append_nil]
    simp only [hcond, ↓reduceDIte]
    generalize hXd : Slice.from (List.setSlice! padding.val _ R.val) _ = X
    have hXv : X.val = List.replicate 4 0#u8 ++ R.val := by rw [← hXd, Slice.from_val, hX]
    have h4' : 4 ≤ relayDataMax - data.length := by omega
    have hXl : X.length = padding.length := by
      rw [Slice.length, hXv, List.length_append, List.length_replicate, hRl']
      show _ = padding.val.length
      rw [hpl']; omega
    rw [fin X hXl, hXv,
      show 4 = min 4 (relayDataMax - data.length) by omega, henc _ hRl']
    simp [paddingDraw, h4', hRv, hg']
    done
  · simp only [Slice.length] at hp
    have hc : ¬ (4#usize ≤ padding.len ∧ padding.len.val ≤ padding.length) := by
      intro h; apply hp; have := h.1; simp [Slice.len] at this; scalar_tac
    rw [if_neg hc]
    step*
    have h4' : ¬ 4 ≤ relayDataMax - data.length := by omega
    have hpz : padding.val = List.replicate (min 4 (relayDataMax - data.length)) 0#u8 ++ [] := by
      rw [hpv, List.append_nil, Nat.min_eq_right (by omega), hrm]
    rw [fin padding rfl, hpz, henc [] (by rw [List.length_nil]; omega)]
    simp [paddingDraw, h4']

/-- `encode` refuses, by a failed assertion, `Data` longer than a relay cell holds. -/
theorem relay_encode_too_long (command : relay.RelayCommand) (stream_id : Std.U16)
    (data : Slice Std.U8) (g : rng.Drbg) (hd : relayDataMax < data.length) :
    relay.encode command stream_id data g = fail .assertionFailure := by
  have : ¬ (data.len ≤ relay.RELAY_DATA_MAX) := by
    simp only [relay.RELAY_DATA_MAX, Slice.len, relayDataMax, relayHeaderLen, cellBodyLen] at *
    scalar_tac
  unfold relay.encode
  simp [massert, this]

/-- Decoding what `encode` wrote gives back its command, StreamID and `Data`. -/
theorem relay_decode_encode (command : relay.RelayCommand) (stream_id : Std.U16)
    (data : Slice Std.U8) (g : rng.Drbg) (hd : data.length ≤ relayDataMax) :
    relay.encode command stream_id data g ⦃ body _ =>
      relay.RelayCell.decode body ⦃ r =>
        relayView r = some (relayCmdNum command, stream_id.val, nats data.val) ⦄ ⦄ := by
  apply WP.spec_mono (relay_encode_spec command stream_id data g hd)
  intro x hx
  rcases x with ⟨body, g'⟩
  obtain ⟨hb, -⟩ := hx
  apply WP.spec_mono (relay_decode_spec body)
  intro r hr
  rw [hr.1, hb, parseRelay_encodeRelay _ _ _ _ stream_id.hBounds (by simpa [Slice.length] using hd)]
  simp [Slice.length]

/-! ## CONNECTED -/

theorem array_eq (N : Std.Usize) (r : wire.Reader) :
    wire.Reader.array N r = ok (if h : N.val ≤ r.rest.val.length then
      (.Ok (Array.make N (r.rest.val.take N.val) (by simp; omega)),
        ⟨Slice.from (r.rest.val.drop N.val) (by scalar_tac)⟩)
      else (.Err (), r)) := by
  unfold wire.Reader.array core.slice.Slice.split_first_chunk
  by_cases h : N.val ≤ r.rest.val.length <;> simp [h, Slice.length]

theorem allM_ne_eq (l1 l2 : List Std.U8) (h : l1.length = l2.length) :
    List.allM (fun (p : Std.U8 × Std.U8) => do
      let b ← core.cmp.PartialEqU8.ne p.1 p.2
      ok (decide ¬ b = true)) (List.zip l1 l2) = ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp_all <;> rfl
  | cons x l1 ih =>
    cases l2 with
    | nil => simp at h
    | cons y l2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih' := ih l2 h
      simp at ih'
      simp only [List.zip_cons_cons, List.allM_cons]
      by_cases hxy : x = y
      · simp [hxy, ih']
      · simp [hxy]; rfl

theorem array_u8_eq {N : Std.Usize} (a b : Array Std.U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok (decide (a.val = b.val)) := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [Array.length]
  rw [if_pos (by simp)]
  exact allM_ne_eq _ _ (by simp)

/-- A CONNECTED parse's result as the specification's, or `none` for an error the specification
has no name for. -/
def connectedView : core.result.Result relay.Connected relay.RelayError → Option ConnectedParse
  | .Ok ⟨none⟩ => some (.ok none)
  | .Ok ⟨some (.V4 a, ttl)⟩ => some (.ok (some (.v4 (nats a.val), ttl.val)))
  | .Ok ⟨some (.V6 a, ttl)⟩ => some (.ok (some (.v6 (nats a.val), ttl.val)))
  | .Err .BadAddressType => some .badType
  | .Err .Truncated => some .short
  | .Err _ => none

theorem nats_eq_zeros (l : List Std.U8) :
    nats l = [0, 0, 0, 0] ↔ l = [0#u8, 0#u8, 0#u8, 0#u8] := by
  constructor
  · intro h
    have hl : l.length = 4 := by simpa [nats] using congrArg List.length h
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, l = [a, b, c, d] := by
      match l, hl with
      | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
    simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    obtain ⟨ha, hb, hc, hd⟩ := h
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UScalar.eq_of_val_eq <;> simp [*]
  · rintro rfl; rfl

attribute [local simp] relay.RelayError.Insts.CoreConvertFromTruncated.from

/-- `Connected::parse` reads every CONNECTED body as `Spec.parseConnected` does. -/
theorem connected_parse_spec (data : Slice Std.U8) :
    relay.Connected.parse data ⦃ r => connectedView r = some (parseConnected (nats data.val)) ⦄ := by
  unfold relay.Connected.parse
  simp only [core.slice.Slice.is_empty, bind_ok, wire.Reader.new, array_eq, u8_eq, u32_eq]
  by_cases h0 : data.length = 0
  · have : data.val = [] := by simpa [Slice.length] using h0
    simp [h0, connectedView, parseConnected, this, nats]
  have hne : nats data.val ≠ [] := by simpa [nats, Slice.length] using h0
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hn : (nats data.val).length = data.val.length := by simp [nats]
  have hg : ∀ i (h : i < data.val.length), (nats data.val).getD i 0 = (data.val[i]'h).val := by
    intro i h; simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  by_cases h4 : 4 ≤ data.val.length
  · simp only [h4, ↓reduceDIte, show ((4#usize : Std.Usize).val) = 4 from rfl,
      core.result.Result.Insts.CoreOpsTry.branch, bind_ok, array_u8_eq, Array.make_val,
      Array.repeat_val]
    by_cases hz : List.take 4 data.val = [0#u8, 0#u8, 0#u8, 0#u8]
    · have hz' : (nats data.val).take 4 = [0, 0, 0, 0] := by
        rw [nats, ← List.map_take, ← nats, nats_eq_zeros]; exact hz
      simp [hz]
      by_cases h5 : 5 ≤ data.val.length
      · simp [show 1 ≤ data.val.length - 4 by omega]
        have h4e := List.getElem?_eq_getElem (show 4 < data.val.length by omega)
        by_cases h6 : (data.val[4]'(by omega)).val = 6
        · by_cases h25 : 25 ≤ data.val.length
          · simp [h6, show 16 ≤ data.val.length - 5 by omega, show 4 ≤ data.val.length - 21 by omega,
              connectedView, parseConnected, hne, hn, hz', h4e, u32_from_be,
              show ¬ data.val.length < 4 by omega, show ¬ data.val.length < 5 by omega,
              show ¬ data.val.length < 25 by omega]
            done
          · by_cases h21 : 21 ≤ data.val.length
            · simp [h6, show 16 ≤ data.val.length - 5 by omega, show ¬ 4 ≤ data.val.length - 21 by omega,
                connectedView, parseConnected, hne, hn, hz', h4e,
                show ¬ data.val.length < 4 by omega, show ¬ data.val.length < 5 by omega,
                show data.val.length < 25 by omega]
            · simp [h6, show ¬ 16 ≤ data.val.length - 5 by omega,
                connectedView, parseConnected, hne, hn, hz', h4e,
                show ¬ data.val.length < 4 by omega, show ¬ data.val.length < 5 by omega,
                show data.val.length < 25 by omega]
        · simp [h6, connectedView, parseConnected, hne, hn, hz', h4e,
            show ¬ data.val.length < 4 by omega, show ¬ data.val.length < 5 by omega]
      · simp [show ¬ 1 ≤ data.val.length - 4 by omega, connectedView, parseConnected, hne, hn, hz',
          show ¬ data.val.length < 4 by omega, show data.val.length < 5 by omega]
    · have hz' : ¬ (nats data.val).take 4 = [0, 0, 0, 0] := by
        rw [nats, ← List.map_take, ← nats, nats_eq_zeros]; exact hz
      simp [hz]
      by_cases h8 : 8 ≤ data.val.length
      · simp [show 4 ≤ data.val.length - 4 by omega, connectedView, parseConnected, hne, hn, hz',
          show ¬ data.val.length < 4 by omega, show ¬ data.val.length < 8 by omega, u32_from_be]
        done
      · simp [show ¬ 4 ≤ data.val.length - 4 by omega, connectedView, parseConnected, hne, hn, hz',
          show ¬ data.val.length < 4 by omega, show data.val.length < 8 by omega]
  · simp [h4, connectedView, parseConnected, hne, hn, show data.val.length < 4 by omega]

/-! ## END, SENDME and EXTENDED2 -/

/-- `end_reason` is `Spec.endReason`: the first octet, or `MISC` for an empty body. -/
theorem end_reason_spec (data : Slice Std.U8) :
    relay.end_reason data ⦃ r => r.val = endReason (nats data.val) ⦄ := by
  unfold relay.end_reason
  cases h : data.val with
  | nil => simp [core.slice.Slice.first, core.option.OptionShared0T.copied, h, endReason, nats,
      relay.END_REASON_MISC, reasonMisc]
  | cons x l => simp [core.slice.Slice.first, core.option.OptionShared0T.copied, h, endReason, nats]

/-- `sendme_v1` writes `Spec.encodeSendmeV1` of the digest. -/
theorem sendme_v1_spec (tag : Array Std.U8 20#usize) :
    relay.sendme_v1 tag ⦃ v => nats v.val = encodeSendmeV1 (nats tag.val) ⦄ := by
  unfold relay.sendme_v1
  step*
  all_goals try (simp_all [Array.to_slice]; done)
  simp_all [encodeSendmeV1, nats, Array.to_slice, beBytes]
  done

/-- A SENDME parse's result as the specification's, or `none` for an error the specification has
no name for. -/
def sendmeView : core.result.Result (Option (Slice Std.U8)) relay.RelayError → Option SendmeParse
  | .Ok none => some .ignore
  | .Ok (some d) => some (.v1 (nats d.val))
  | .Err .Truncated => some .short
  | .Err (.UnknownSendmeVersion v) => some (.unknown v.val)
  | .Err _ => none

/-- `parse_sendme` reads every SENDME body as `Spec.parseSendme` does. -/
theorem parse_sendme_spec (data : Slice Std.U8) :
    relay.parse_sendme data ⦃ r => sendmeView r = some (parseSendme (nats data.val)) ⦄ := by
  unfold relay.parse_sendme
  simp only [wire.Reader.new, wire.Reader.is_empty, core.slice.Slice.is_empty, bind_ok]
  cases h : data.val with
  | nil => simp [Slice.length, h, sendmeView, parseSendme, nats]
  | cons v r =>
    simp [Slice.length, h, u8_eq]
    split
    · simp (disch := omega) only [u8_lit]
      simp [sendmeView, parseSendme]
    · simp (disch := omega) only [u8_lit]
      simp only [bind_ok, u16_eq, Slice.from_val]
      by_cases h2 : 2 ≤ r.length
      · simp [h2, lift, take_eq, u16_make_be]
        by_cases hn : be ((nats r).take 2) ≤ r.length - 2
        · simp only [nats] at hn
          simp [hn, sendmeView, parseSendme, show ¬ r.length ≤ 1 by omega,
            show ¬ r.length < 2 + be (List.take 2 (List.map (fun x : Std.U8 => x.val) r)) by omega]
        · simp only [nats] at hn
          simp [hn, sendmeView, parseSendme, List.map_take, List.map_drop]
          omega
      · simp [h2, sendmeView, parseSendme, nats]
        omega
    · rename_i hv0 hv1
      have h0 : v.val ≠ 0 := fun e => hv0 (UScalar.eq_of_val_eq (by
        simp (disch := omega) only [u8_lit]; exact e))
      have h1 : v.val ≠ 1 := fun e => hv1 (UScalar.eq_of_val_eq (by
        simp (disch := omega) only [u8_lit]; exact e))
      simp [sendmeView, parseSendme, h0, h1]

/-- An EXTENDED2 parse's result as the specification's: `HDATA`, or `none` for a short body. -/
def extended2View : core.result.Result (Slice Std.U8) relay.RelayError → Option (Option (List Nat))
  | .Ok d => some (some (nats d.val))
  | .Err .Truncated => some none
  | .Err _ => none

/-- `parse_extended2` reads every EXTENDED2 body as `Spec.parseExtended2` does. -/
theorem parse_extended2_spec (data : Slice Std.U8) :
    relay.parse_extended2 data ⦃ r => extended2View r = some (parseExtended2 (nats data.val)) ⦄ := by
  unfold relay.parse_extended2
  simp only [wire.Reader.new, u16_eq, bind_ok]
  by_cases h2 : 2 ≤ data.val.length
  · simp [h2, take_eq, u16_make_be, lift]
    by_cases hn : be ((nats data.val).take 2) ≤ data.val.length - 2
    · simp only [nats] at hn
      simp [hn, extended2View, parseExtended2, nats, List.map_take, List.map_drop]
      omega
    · simp only [nats] at hn
      simp [hn, extended2View, parseExtended2, nats, List.map_take, List.map_drop]
      omega
  · simp [h2, extended2View, parseExtended2, nats]
    omega

/-! ## RESOLVED -/

/-- An extracted answer as the specification's. -/
def answerView : relay.Answer → Answer
  | .Hostname v => .hostname (nats v.val)
  | .V4 a => .v4 (nats a.val)
  | .V6 a => .v6 (nats a.val)
  | .TransientError => .transientError
  | .NontransientError => .nontransientError
  | .Unknown => .unknown

/-- Extracted answers as the specification's. -/
def answersView (l : List (relay.Answer × Std.U32)) : List (Answer × Nat) :=
  l.map (fun p => (answerView p.1, p.2.val))

/-- A RESOLVED parse's result as the specification's, or `none` for an error the specification
has no name for. -/
def resolvedView :
    core.result.Result (alloc.vec.Vec (relay.Answer × Std.U32)) relay.RelayError →
      Option ResolvedParse
  | .Ok l => some (.ok (answersView l.val))
  | .Err .Truncated => some .short
  | .Err .BadAddressType => some .badAddress
  | .Err _ => none

/-- The answers already read, put in front of what the rest of the body gives. -/
def prependAnswers (acc : List (Answer × Nat)) : ResolvedParse → ResolvedParse
  | .ok l => .ok (acc ++ l)
  | e => e

theorem prependAnswers_snoc (acc : List (Answer × Nat)) (p : Answer × Nat) (x : ResolvedParse) :
    prependAnswers (acc ++ [p]) x =
      prependAnswers acc (match x with | .ok l => .ok (p :: l) | e => e) := by
  cases x <;> simp [prependAnswers]

theorem answersView_snoc (l : List (relay.Answer × Std.U32)) (p : relay.Answer × Std.U32) :
    answersView (l ++ [p]) = answersView l ++ [(answerView p.1, p.2.val)] := by
  simp [answersView]

theorem parseResolved_cons (t n : Nat) (r : List Nat) (h : n + 4 ≤ r.length) :
    parseResolved (t :: n :: r) = match answerOf t (r.take n) with
      | none => .badAddress
      | some a => match parseResolved (r.drop (n + 4)) with
        | .ok l => .ok ((a, be ((r.drop n).take 4)) :: l)
        | e => e := by
  rw [parseResolved]; simp only [show ¬ r.length < n + 4 by omega, if_false]; rfl

/-- One pass of `parse_resolved`'s loop: it ends with the specification's result, or reads one
answer and leaves a shorter body that gives the same result. -/
theorem resolved_body_spec (reader : wire.Reader) (answers : alloc.vec.Vec (relay.Answer × Std.U32))
    (hlen : answers.length + reader.rest.length ≤ Usize.max) :
    relay.parse_resolved_loop.body reader answers ⦃ r => match r with
      | .done res => resolvedView res =
          some (prependAnswers (answersView answers.val) (parseResolved (nats reader.rest.val)))
      | .cont (reader', answers') =>
          prependAnswers (answersView answers'.val) (parseResolved (nats reader'.rest.val)) =
            prependAnswers (answersView answers.val) (parseResolved (nats reader.rest.val)) ∧
          reader'.rest.length < reader.rest.length ∧
          answers'.length + reader'.rest.length ≤ answers.length + reader.rest.length ⦄ := by
  unfold relay.parse_resolved_loop.body
  simp only [wire.Reader.is_empty, core.slice.Slice.is_empty, bind_ok]
  cases h : reader.rest.val with
  | nil => simp [Slice.length, h, resolvedView, parseResolved, nats, prependAnswers]
  | cons t r =>
    simp [Slice.length, h, u8_eq]
    cases r with
    | nil => simp [resolvedView, parseResolved, nats, prependAnswers]
    | cons n r =>
      have hm := core.convert.num.FromUsizeU8.from_val_eq n
      generalize core.convert.num.FromUsizeU8.from n = m at hm
      simp [take_eq, u32_eq, lift, hm]
      by_cases hl : r.length < n.val + 4
      · by_cases hn : n.val ≤ r.length
        · simp [hn, show ¬ 4 ≤ r.length - n.val by omega, resolvedView, parseResolved, nats, hl,
            prependAnswers]
        · simp [hn, resolvedView, parseResolved, nats, hl, prependAnswers]
      · simp [show n.val ≤ r.length by omega, show 4 ≤ r.length - n.val by omega]
        have key := parseResolved_cons t.val n.val (nats r) (by simp [nats]; omega)
        simp only [nats, List.map_take, List.map_drop] at key
        simp only [key]
        have hpush : answers.val.length < Usize.max := by
          have := reader.rest.property; simp [Slice.length, alloc.vec.Vec.length, h] at hlen ⊢; omega
        have hdone : ∀ l : List U8, l = List.take n.val r → (nats l).length = n.val := by
          rintro l rfl; simp [nats]; omega
        split
        · step with alloc.vec.Vec.push_spec as ⟨a1, ha1⟩
          simp (disch := omega) only [u8_lit]
          simp [ha1, answersView_snoc, answerView, answerOf, prependAnswers_snoc, u32_from_be, nats,
            List.map_take, List.map_drop, alloc.vec.Vec.length]
          omega
        · split
          · rename_i hn4
            simp [core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err, hn4,
              show 4 ≤ r.length by omega]
            step with alloc.vec.Vec.push_spec as ⟨a1, ha1⟩
            simp (disch := omega) only [u8_lit]
            simp [ha1, answersView_snoc, answerView, answerOf, prependAnswers_snoc, u32_from_be, nats,
            List.map_take, List.map_drop, alloc.vec.Vec.length]
            simp [show 4 ≤ r.length by omega]
            omega
          · rename_i hn4
            simp (disch := omega) only [u8_lit]
            simp [resolvedView, answerOf, prependAnswers, show min n.val r.length = n.val by omega,
              show n.val ≠ 4 from hn4]
        · split
          · rename_i hn4
            simp [core.array.TryFromArrayCopySlice.try_from, core.result.Result.map_err, hn4,
              show 16 ≤ r.length by omega]
            step with alloc.vec.Vec.push_spec as ⟨a1, ha1⟩
            simp (disch := omega) only [u8_lit]
            simp [ha1, answersView_snoc, answerView, answerOf, prependAnswers_snoc, u32_from_be, nats,
            List.map_take, List.map_drop, alloc.vec.Vec.length]
            simp [show 16 ≤ r.length by omega]
            omega
          · rename_i hn4
            simp (disch := omega) only [u8_lit]
            simp [resolvedView, answerOf, prependAnswers, show min n.val r.length = n.val by omega,
              show n.val ≠ 16 from hn4]
        · step with alloc.vec.Vec.push_spec as ⟨a1, ha1⟩
          simp (disch := omega) only [u8_lit]
          simp [ha1, answersView_snoc, answerView, answerOf, prependAnswers_snoc, u32_from_be, nats,
            List.map_take, List.map_drop, alloc.vec.Vec.length]
          omega
        · step with alloc.vec.Vec.push_spec as ⟨a1, ha1⟩
          simp (disch := omega) only [u8_lit]
          simp [ha1, answersView_snoc, answerView, answerOf, prependAnswers_snoc, u32_from_be, nats,
            List.map_take, List.map_drop, alloc.vec.Vec.length]
          omega
        · step with alloc.vec.Vec.push_spec as ⟨a1, ha1⟩
          rename_i h0 h4 h6 h240 h241
          have hne : ∀ k, k < 256 → (t = UScalar.mk (ty := .U8) (BitVec.ofNat 8 k) → False) →
              t.val ≠ k := fun k hk ht e => ht (UScalar.eq_of_val_eq (by
                simp (disch := omega) only [u8_lit]; exact e))
          have h0' := hne 0 (by omega) h0
          have h4' := hne 4 (by omega) h4
          have h6' := hne 6 (by omega) h6
          have h240' := hne 240 (by omega) h240
          have h241' := hne 241 (by omega) h241
          simp [ha1, answersView_snoc, answerView, answerOf, prependAnswers_snoc, u32_from_be, nats,
            List.map_take, List.map_drop, alloc.vec.Vec.length, h0', h4', h6', h240', h241']
          omega

/-- `parse_resolved`'s loop gives the answers already read followed by `Spec.parseResolved` of the
rest. -/
theorem resolved_loop_spec (reader : wire.Reader) (answers : alloc.vec.Vec (relay.Answer × Std.U32))
    (hlen : answers.length + reader.rest.length ≤ Usize.max) :
    relay.parse_resolved_loop reader answers ⦃ r => resolvedView r =
      some (prependAnswers (answersView answers.val) (parseResolved (nats reader.rest.val))) ⦄ := by
  unfold relay.parse_resolved_loop
  apply loop.spec_decr_nat (fun p => p.1.rest.length)
    (fun p => p.2.length + p.1.rest.length ≤ answers.length + reader.rest.length ∧
      prependAnswers (answersView p.2.val) (parseResolved (nats p.1.rest.val)) =
        prependAnswers (answersView answers.val) (parseResolved (nats reader.rest.val)))
  · rintro ⟨rd, acc⟩ ⟨hl, hp⟩
    dsimp only at hl hp ⊢
    apply WP.spec_mono (resolved_body_spec rd acc (by omega))
    rintro (⟨rd', acc'⟩ | res) hr
    · obtain ⟨h1, h2, h3⟩ := hr
      dsimp only
      exact ⟨⟨by omega, h1.trans hp⟩, h2⟩
    · simpa [hp] using hr
  · exact ⟨le_refl _, rfl⟩

/-- `parse_resolved` reads a RESOLVED body as the specification does: every answer in order, or
the same refusal. -/
theorem parse_resolved_spec (data : Slice Std.U8) :
    relay.parse_resolved data ⦃ r => resolvedView r = some (parseResolved (nats data.val)) ⦄ := by
  unfold relay.parse_resolved
  simp only [wire.Reader.new, bind_ok]
  apply WP.spec_mono (resolved_loop_spec _ _ (by
    simp [alloc.vec.Vec.new, alloc.vec.Vec.length]))
  intro r hr
  rw [hr]
  cases parseResolved (nats data.val) <;> simp [prependAnswers, answersView, alloc.vec.Vec.new]

/-! ## EXTEND2 -/

/-- An extracted link specifier as the specification's. -/
def linkSpecView : relay.LinkSpecifier → LinkSpec
  | .Ipv4 a p => .ipv4 (nats a.val) p.val
  | .Ipv6 a p => .ipv6 (nats a.val) p.val
  | .RsaId i => .rsaId (nats i.val)
  | .Ed25519Id i => .ed25519Id (nats i.val)
  | .Unrecognized k b => .unrecognized k.val (nats b.val)

theorem set_after_kind {α : Type _} (l body : List α) (k z y : α) :
    (l ++ k :: z :: body).set_opt (l.length + 1) (some y) = l ++ k :: y :: body := by
  induction l with
  | nil => simp [List.set_opt]
  | cons x l ih => simp_all [List.set_opt]

theorem u16_be_map (p : Std.U16) :
    List.map ((fun x : Std.U8 => x.val) ∘ UScalar.mk) p.bv.toBEBytes = beBytes 2 p.val := by
  have := u16_to_be p
  simpa [nats, core.num.U16.to_be_bytes] using this

/-- `u8::try_from` and `u16::try_from` of a `usize`: `Ok` of the value when it fits. -/
theorem u8_try_from_eq (x : Std.Usize) :
    U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x =
      ok (if x.val ≤ 255 then .Ok (UScalar.cast .U8 x) else .Err ()) := by
  simp [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    U8.max_eq]
  split <;> rfl

theorem u16_try_from_eq (x : Std.Usize) :
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x =
      ok (if x.val ≤ 65535 then .Ok (UScalar.cast .U16 x) else .Err ()) := by
  simp [U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
    U16.max_eq]
  split <;> rfl

/-- The octets `LinkSpecifier::write` appends after the type and length octets. -/
def writeBody (spec : relay.LinkSpecifier) (out1 : alloc.vec.Vec Std.U8) :
    Result (alloc.vec.Vec Std.U8) :=
  match spec with
  | relay.LinkSpecifier.Ipv4 address port => do
    let s1 ← lift (Array.to_slice address)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let a ← lift (core.num.U16.to_be_bytes port)
    let s2 ← lift (Array.to_slice a)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
  | relay.LinkSpecifier.Ipv6 address port => do
    let s1 ← lift (Array.to_slice address)
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    let a ← lift (core.num.U16.to_be_bytes port)
    let s2 ← lift (Array.to_slice a)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
  | relay.LinkSpecifier.RsaId id => do
    let s1 ← lift (Array.to_slice id)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  | relay.LinkSpecifier.Ed25519Id id => do
    let s1 ← lift (Array.to_slice id)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  | relay.LinkSpecifier.Unrecognized _ body =>
    let s1 := alloc.vec.Vec.deref body
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1

theorem writeBody_spec (spec : relay.LinkSpecifier) (out1 : alloc.vec.Vec Std.U8)
    (h : out1.length + (linkSpecView spec).body.length ≤ Usize.max) :
    writeBody spec out1 ⦃ o => nats o.val = nats out1.val ++ (linkSpecView spec).body ⦄ := by
  cases spec <;>
    simp only [writeBody, lift, bind_ok, linkSpecView, LinkSpec.body, List.length_append,
      List.length_map, length_beBytes, Array.length_eq] at h ⊢ <;> step* <;>
    simp_all [nats, Array.to_slice, alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length]
      <;> first | omega | simpa [nats] using u16_to_be _

theorem relay_nats_inj {l m : List Std.U8} : nats l = nats m ↔ l = m :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem link_kind_spec (spec : relay.LinkSpecifier) :
    relay.LinkSpecifier.kind spec ⦃ k => k.val = (linkSpecView spec).type ⦄ := by
  cases spec <;> simp [relay.LinkSpecifier.kind, linkSpecView, LinkSpec.type]

/-- `LinkSpecifier::write` appends the specifier's `Spec.LinkSpec.encode`, and refuses one of
more than 255 octets, whose length doesn't fit `LSLEN`. -/
theorem link_write_spec (spec : relay.LinkSpecifier) (out : alloc.vec.Vec Std.U8)
    (h : out.length + 2 + (linkSpecView spec).body.length ≤ Usize.max) :
    relay.LinkSpecifier.write spec out ⦃ r =>
      if (linkSpecView spec).body.length < 256 then
        r.1 = .Ok () ∧ nats r.2.val = nats out.val ++ (linkSpecView spec).encode
      else r.1 = .Err .LengthTooLarge ⦄ := by
  have hw : relay.LinkSpecifier.write spec out = (do
      let i ← relay.LinkSpecifier.kind spec
      let s ← lift (Array.to_slice (Array.make 2#usize [i, 0#u8]))
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      let out2 ← writeBody spec out1
      let i1 := alloc.vec.Vec.len out2
      let i2 ← i1 - alloc.vec.Vec.len out
      let i3 ← i2 - 2#usize
      let r ← U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i3
      let r1 ← core.result.Result.map_err
        relay.LinkSpecifier.write.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRelayError
        r ()
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out2)
        let i4 ← alloc.vec.Vec.len out + 1#usize
        let (o, get_mut_back) ←
          core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) s1 i4
        match o with
        | none => ok (core.result.Result.Ok (), deref_mut_back (get_mut_back none))
        | some _ => ok (core.result.Result.Ok (), deref_mut_back (get_mut_back (some val)))
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame relay.RelayError) residual
        ok (r2, out2)) := rfl
  rw [hw]
  apply WP.spec_bind (link_kind_spec spec)
  intro k hk
  simp only [lift, bind_ok]
  step*
  apply WP.spec_bind (writeBody_spec spec out1 (by
    simp_all [Array.to_slice, alloc.vec.Vec.length]))
  intro out2 h2
  have ho1 : out1.val = out.val ++ [k, 0#u8] := by simp_all [Array.to_slice]
  have hl1 : out1.val.length = out.val.length + 2 := by simp [ho1]
  have hl2 : out2.val.length = out.val.length + 2 + (linkSpecView spec).body.length := by
    have := congrArg List.length h2; simp [nats] at this; omega
  step*
  have hi3 : i3.val = (linkSpecView spec).body.length := by
    simp_all [alloc.vec.Vec.len, alloc.vec.Vec.length]; omega
  rw [u8_try_from_eq]
  by_cases hb : (linkSpecView spec).body.length < 256
  · have hb' : i3.val ≤ 255 := by omega
    simp only [hb', ↓reduceIte, bind_ok, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.deref_mut]
    step*
    have hpre : out2.val = out.val ++ k :: 0#u8 :: out2.val.drop (out.val.length + 2) := by
      have ht : nats (out2.val.take out1.val.length) = nats out1.val := by
        have := congrArg (List.take out1.val.length) h2
        rw [List.take_left' (by simp [nats])] at this
        simpa [nats, List.map_take] using this
      rw [relay_nats_inj] at ht
      conv => lhs; rw [← List.take_append_drop out1.val.length out2.val]
      rw [ht, hl1, ho1]; simp
    have hb2 : nats (out2.val.drop (out.val.length + 2)) = (linkSpecView spec).body := by
      have := congrArg (List.drop (out.val.length + 2)) h2
      simpa [nats, hl1, List.map_drop] using this
    have hi4 : i4.val = out.val.length + 1 := by
      rw [i4_post]; simp [alloc.vec.Vec.len]
    simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
    have hget : out2.slice[i4]? = some 0#u8 := by
      rw [Slice.getElem?_Usize_eq]
      show out2.val[i4.val]? = _
      rw [hpre, hi4]; simp
    simp [hget]
    refine ⟨hb, ?_⟩
    simp only [alloc.vec.Vec.val, Slice.set_opt_val_eq]
    change nats (out2.val.set_opt i4.val (some (UScalar.cast .U8 i3))) = _
    rw [hpre, hi4, set_after_kind]
    have hc : (UScalar.cast UScalarTy.U8 i3).val = i3.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    simp [nats, LinkSpec.encode, hk, hc, hi3, ← hb2, alloc.vec.Vec.val]
  · have hb' : ¬ i3.val ≤ 255 := by omega
    simp [hb', hb, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      relay.LinkSpecifier.write.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRelayError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The octets of the link specifiers from the `k`-th on. -/
def specsOctets (specs : List relay.LinkSpecifier) (k : Nat) : List Nat :=
  ((specs.drop k).map linkSpecView).flatMap LinkSpec.encode

/-- Every link specifier fits `LSLEN`. -/
def allShort (specs : List relay.LinkSpecifier) : Bool :=
  specs.all (fun s => decide ((linkSpecView s).body.length < 256))

theorem specsOctets_cons (specs : List relay.LinkSpecifier) (i : Nat) (h : i < specs.length) :
    specsOctets specs i = (linkSpecView specs[i]).encode ++ specsOctets specs (i + 1) := by
  unfold specsOctets
  rw [List.drop_eq_getElem_cons h]
  simp only [List.map_cons, List.flatMap_cons]

theorem allShort_take_succ (specs : List relay.LinkSpecifier) (i : Nat) (h : i < specs.length) :
    allShort (specs.take (i + 1)) =
      (allShort (specs.take i) && decide ((linkSpecView specs[i]).body.length < 256)) := by
  unfold allShort
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.all_append]
  simp only [Option.toList_some, List.all_cons, List.all_nil, Bool.and_true]

/-- `extend2`'s loop appends every link specifier's encoding in order, then `HTYPE`, `HLEN` and
`HDATA`; it stops with `LengthTooLarge` at the first link specifier too long for `LSLEN`. -/
theorem extend2_loop_spec (specs : Slice relay.LinkSpecifier) (handshake_type len : Std.U16)
    (onionskin : Slice Std.U8) (data : alloc.vec.Vec Std.U8)
    (hd : data.length + (specsOctets specs.val 0).length + 4 + onionskin.length ≤ Usize.max) :
    relay.extend2_loop ⟨specs, 0⟩ handshake_type onionskin len data ⦃ r =>
      if allShort specs.val then
        ∃ d, r = .Ok d ∧ nats d.val = nats data.val ++ specsOctets specs.val 0 ++
          beBytes 2 handshake_type.val ++ beBytes 2 len.val ++ nats onionskin.val
      else r = .Err .LengthTooLarge ⦄ := by
  unfold relay.extend2_loop
  apply loop.spec_decr_nat (fun p => specs.length - p.1.i)
    (fun p => p.1.slice = specs ∧ p.1.i ≤ specs.length ∧ allShort (specs.val.take p.1.i) ∧
      nats p.2.val ++ specsOctets specs.val p.1.i = nats data.val ++ specsOctets specs.val 0 ∧
      p.2.length + (specsOctets specs.val p.1.i).length =
        data.length + (specsOctets specs.val 0).length)
  · rintro ⟨it, d⟩ ⟨hs, hi, ha, hn, hl⟩
    dsimp only at hs hi ha hn hl ⊢
    subst hs
    unfold relay.extend2_loop.body core.slice.iter.IteratorSliceIter.next
    by_cases hlt : it.i < it.slice.length
    · have hlt' : it.i < it.slice.val.length := by simpa [Slice.length] using hlt
      have hc := specsOctets_cons it.slice.val it.i hlt'
      have he : (linkSpecView it.slice.val[it.i]).encode.length =
          2 + (linkSpecView it.slice.val[it.i]).body.length := by
        simp [LinkSpec.encode]; omega
      simp only [Slice.len_val, hlt, ↓reduceDIte, bind_ok]
      apply WP.spec_bind (link_write_spec _ d (by
        show d.length + 2 + (linkSpecView it.slice.val[it.i]).body.length ≤ Usize.max
        have := congrArg List.length hc
        simp only [List.length_append] at this
        omega))
      rintro ⟨r, d'⟩ hw
      change (if (linkSpecView it.slice.val[it.i]).body.length < 256 then
        r = .Ok () ∧ nats d'.val = nats d.val ++ (linkSpecView it.slice.val[it.i]).encode
        else r = .Err .LengthTooLarge) at hw
      by_cases hb : (linkSpecView it.slice.val[it.i]).body.length < 256
      · simp only [hb, ↓reduceIte] at hw
        obtain ⟨hr, hd'⟩ := hw
        subst hr
        simp only [core.result.Result.Insts.CoreOpsTry.branch]
        simp
        refine ⟨hlt', ?_, ?_, ?_, by omega⟩
        · rw [allShort_take_succ _ _ hlt']; simp [ha]; exact hb
        · rw [← hn, hd', hc]; simp
        · have := congrArg List.length hd'
          simp only [nats, List.length_append, List.length_map] at this
          rw [hc, List.length_append] at hl
          simp only [alloc.vec.Vec.length] at hl
          omega
      · simp only [hb, ↓reduceIte] at hw
        subst hw
        have hns : allShort it.slice.val = false := by
          simp only [allShort, List.all_eq_false]
          exact ⟨_, List.getElem_mem hlt', by simpa using hb⟩
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, hns]
    · rw [dite_eq_right_of_eq_false (by simpa [Slice.len_val] using hlt)]
      simp only [bind_ok]
      have hdrop : it.slice.val.drop it.i = [] := by simp [Slice.length] at hlt; simp; omega
      have hall : allShort it.slice.val = allShort (it.slice.val.take it.i) := by
        rw [List.take_of_length_le (by simp [Slice.length] at hlt; omega)]
      have hn' : nats d.val = nats data.val ++ specsOctets it.slice.val 0 := by
        simpa [specsOctets, hdrop] using hn
      have hl' : d.val.length + 4 + onionskin.val.length ≤ Usize.max := by
        rw [show specsOctets it.slice.val it.i = [] by simp [specsOctets, hdrop]] at hl
        simp [alloc.vec.Vec.length, Slice.length] at hl hd ⊢; omega
      clear hl hn hd
      step*
      all_goals try (simp [alloc.vec.Vec.length, Array.to_slice, Slice.length, data2_post,
        data1_post, s_post, s1_post] at hl' ⊢; omega)
      rw [hall, ha]
      simp only [↓reduceIte, core.result.Result.Ok.injEq, exists_eq_left']
      rw [data3_post, data2_post, data1_post, s_post, s1_post]
      have hh := u16_be_map handshake_type
      have hl := u16_be_map len
      simp only [nats] at hn' ⊢
      simp [Array.to_slice, a_post, a1_post, hn', hh, hl]
  · exact ⟨rfl, Nat.zero_le _, by simp [allShort], rfl, rfl⟩

theorem allShort_iff (specs : List relay.LinkSpecifier) :
    allShort specs = (specs.map linkSpecView).all (fun s => decide (s.body.length < 256)) := by
  simp [allShort, List.all_map, Function.comp_def]

/-- `extend2` writes `Spec.extend2Body`, and fails with `LengthTooLarge` where that is `none`:
more than 255 link specifiers, a link specifier too long for `LSLEN`, or an onionskin too long
for `HLEN`. -/
theorem extend2_spec (specifiers : Slice relay.LinkSpecifier) (handshake_type : Std.U16)
    (onionskin : Slice Std.U8)
    (h : (specsOctets specifiers.val 0).length + onionskin.length + 5 ≤ Usize.max) :
    relay.extend2 specifiers handshake_type onionskin ⦃ r =>
      match extend2Body (specifiers.val.map linkSpecView) handshake_type.val
        (nats onionskin.val) with
      | some b => ∃ d, r = .Ok d ∧ nats d.val = b
      | none => r = .Err .LengthTooLarge ⦄ := by
  unfold relay.extend2
  simp only
  by_cases hs : specifiers.val.length ≤ 255
  swap
  · have hb : extend2Body (specifiers.val.map linkSpecView) handshake_type.val
        (nats onionskin.val) = none := by
      simp [extend2Body]; omega
    have ht : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from specifiers.len =
        ok (.Err ()) := by
      rw [u8_try_from_eq]; simp [hs]
    simp [ht, hb, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      relay.extend2.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRelayError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have ht : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from specifiers.len =
      ok (.Ok (UScalar.cast .U8 specifiers.len)) := by
    rw [u8_try_from_eq]; simp [hs]
  simp only [ht, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  by_cases ho : onionskin.val.length ≤ 65535
  swap
  · have hb : extend2Body (specifiers.val.map linkSpecView) handshake_type.val
        (nats onionskin.val) = none := by
      simp [extend2Body, nats]; omega
    have ht2 : U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from onionskin.len =
        ok (.Err ()) := by
      rw [u16_try_from_eq]; simp [ho]
    simp [ht2, hb,
      relay.extend2.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRelayError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  have ht2 : U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from onionskin.len =
      ok (.Ok (UScalar.cast .U16 onionskin.len)) := by
    rw [u16_try_from_eq]; simp [ho]
  simp only [ht2, bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  have hr : alloc.vec.Vec.reserve_exact alloc.alloc.Global (alloc.vec.Vec.new Std.U8)
      relay.RELAY_DATA_MAX = ok (alloc.vec.Vec.new Std.U8) := by
    simp [alloc.vec.Vec.reserve_exact] <;> scalar_tac
  simp only [hr, bind_ok]
  step as ⟨data, hdata⟩
  have hcount : nats data.val = [specifiers.val.length] := by
    simp only [nats, alloc.vec.Vec.val] at hdata ⊢
    rw [hdata]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.from, Slice.from_val, UScalar.cast_val_eq]
    omega
  have hlen : (UScalar.cast .U16 onionskin.len).val = onionskin.val.length := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  apply WP.spec_mono (extend2_loop_spec specifiers handshake_type _ onionskin data (by
    have := congrArg List.length hcount
    simp [nats] at this
    simp [alloc.vec.Vec.length, Slice.length, this] at h ⊢; omega))
  intro r hr
  have hb : extend2Body (specifiers.val.map linkSpecView) handshake_type.val
      (nats onionskin.val) =
      if allShort specifiers.val then
        some (encodeExtend2 (specifiers.val.map linkSpecView) handshake_type.val
          (nats onionskin.val))
      else none := by
    have hs' : specifiers.val.length < 256 := by omega
    have ho' : onionskin.val.length < 65536 := by omega
    simp [extend2Body, allShort_iff, nats, hs', ho']
  rw [hb]
  by_cases ha : allShort specifiers.val
  · simp only [ha, ↓reduceIte] at hr ⊢
    obtain ⟨d, hr, hd⟩ := hr
    refine ⟨d, hr, ?_⟩
    rw [hd, hcount, hlen]
    simp [encodeExtend2, specsOctets, nats]
  · simp only [ha] at hr ⊢
    exact hr

/-- A SENDME body from `sendme_v1` reads back as version 1 with the same digest. -/
theorem sendme_round_trip (tag : Array Std.U8 20#usize) :
    relay.sendme_v1 tag ⦃ v =>
      relay.parse_sendme v.slice ⦃ r => sendmeView r = some (.v1 (nats tag.val)) ⦄ ⦄ := by
  apply WP.spec_mono (sendme_v1_spec tag)
  intro v hv
  apply WP.spec_mono (parse_sendme_spec v.slice)
  intro r hr
  rw [hr]
  have : nats v.slice.val = encodeSendmeV1 (nats tag.val) ++ [] := by
    rw [List.append_nil]; exact hv
  rw [this, parseSendme_encode _ _ (by simp [nats])]

/-! ## BEGIN -/

/-- A decimal digit's character is its ASCII code. -/
theorem digitChar_toNat {d : Nat} (h : d < 10) : d.digitChar.toNat = 48 + d := by
  interval_cases d <;> rfl

/-- A number below ten is one digit. -/
theorem decimal_lt {n : Nat} (h : n < 10) : decimal n = [48 + n] := by
  simp [decimal, Nat.toDigits_of_lt_base h, digitChar_toNat h]

/-- From ten up, the digits are those of the tenth, then the last digit. -/
theorem decimal_ge {n : Nat} (h : 10 ≤ n) : decimal n = decimal (n / 10) ++ [48 + n % 10] := by
  simp [decimal, Nat.toDigits_of_base_le (by norm_num) h,
    digitChar_toNat (Nat.mod_lt n (by norm_num))]

/-- The first little-endian octet of a `u16` is its value modulo 256. -/
theorem u16_to_le_low (x : Std.U16) (a : Std.Array Std.U8 2#usize)
    (ha : a.val = List.map (UScalar.mk (ty := .U8)) x.bv.toLEBytes) :
    (a.val[0]!).val = x.val % 256 := by
  have hv := fromLEBytes_toNat x.bv.toLEBytes
  rw [BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast] at hv
  have hlen : x.bv.toLEBytes.length = 2 := by simp
  obtain ⟨b0, b1, hb⟩ := List.length_eq_two.mp hlen
  rw [ha, hb]
  rw [hb] at hv
  simp only [leNat] at hv
  have h0 := b0.isLt
  have h1 := b1.isLt
  simp only [List.map_cons, List.getElem!_cons_zero]
  show b0.toNat = x.bv.toNat % 256
  omega

/-- `decimal_digit` is the ASCII digit of `value` at `place`. -/
@[step] theorem decimal_digit_spec (v place : Std.U16) (hp : 0 < place.val) :
    relay.decimal_digit v place ⦃ d => d.val = 48 + v.val / place.val % 10 ⦄ := by
  unfold relay.decimal_digit
  step*
  all_goals have hd : digit.val = i1.val % 256 :=
    (by rw [digit_post, ← getElem!_pos a.val 0 (by simp)]; exact u16_to_le_low i1 a a_post)
  all_goals have h10 : i1.val < 10 := by rw [i1_post]; exact Nat.mod_lt _ (by norm_num)
  · scalar_tac
  · rw [d_post, hd, Nat.mod_eq_of_lt (by omega), i1_post, i_post]

/-- `port_digits` writes five digits and the index of the first significant one: from there
on they are `Spec.decimal port`. -/
@[step] theorem port_digits_spec (port : Std.U16) :
    relay.port_digits port ⦃ r => r.2.val ≤ 5 ∧
      (r.1.val.drop r.2.val).map (·.val) = decimal port.val ⦄ := by
  unfold relay.port_digits
  have hp : port.val < 65536 := by scalar_tac
  step*
  all_goals refine ⟨by simp, ?_⟩
  all_goals simp [Array.make, i_post, i1_post, i2_post, i3_post, i4_post]
  all_goals simp (disch := scalar_tac) only [decimal_ge, decimal_lt, Nat.div_div_eq_div_mul]
  all_goals norm_num
  all_goals scalar_tac

/-- `begin` writes the BEGIN body `Spec.encodeBegin` gives. -/
theorem begin_spec (host : Slice Std.U8) (port : Std.U16) (flags : Std.U32)
    (hh : host.length + 11 ≤ Usize.max) :
    relay.begin host port flags ⦃ v =>
      nats v.val = encodeBegin (nats host.val) port.val flags.val ⦄ := by
  have hm : relay.RELAY_DATA_MAX.val = 498 := by simp [relay.RELAY_DATA_MAX]
  have hr (n : Std.Usize) : alloc.vec.Vec.reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new Std.U8) n = ok (alloc.vec.Vec.new Std.U8) := by
    simp [alloc.vec.Vec.reserve_exact] <;> scalar_tac
  unfold relay.begin relay.BEGIN_TAIL_LEN_MAX relay.end_begin
  simp only [hr]
  step*
  · simp_all [Slice.length, Array.to_slice, alloc.vec.Vec.new]
    scalar_tac
  · simp_all [Slice.length, Array.to_slice, alloc.vec.Vec.new]
    scalar_tac
  · rename_i hf _ _
    have hhost := ‹(_ : List Std.U8) = (alloc.vec.Vec.new Std.U8).val ++ host.val›
    have hf' : flags.val ≠ 0 := by
      intro h; simp only [bne_iff_ne, ne_eq] at hf; exact hf (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have h4 : nats a.val = beBytes 4 flags.val := by
      rw [a_post, ← u32_to_be flags]; simp only [core.num.U32.to_be_bytes, Array.from_val]
    have hd : nats significant.val = decimal port.val := by
      rw [__post3, s_post, ← digits_post1]; simp [nats, Array.to_slice]
    simp only [nats] at h4 hd
    simp [v_post, data3_post, data2_post, data1_post, hhost, s1_post, Array.to_slice, nats,
      encodeBegin, hf', h4, hd]
  · rename_i hf
    have hhost := ‹(_ : List Std.U8) = (alloc.vec.Vec.new Std.U8).val ++ host.val›
    have hf' : flags.val = 0 := by
      simp only [bne_iff_ne, ne_eq, not_not] at hf; rw [hf]; rfl
    have hd : nats significant.val = decimal port.val := by
      rw [__post3, s_post, ← digits_post1]; simp [nats, Array.to_slice]
    simp only [nats] at hd
    simp [data3_post, data2_post, data1_post, hhost, nats, encodeBegin, hf', hd]

end AnonRpcTor.Proofs
