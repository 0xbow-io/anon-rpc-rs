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
`Spec.encodeSendmeV1` and reads back (`sendme_round_trip`). `extend2` writes `Spec.encodeExtend2`
for an onionskin of at most 65535 octets (`extend2_encode`); past that it writes `HLEN` as 65535
(`extend2_spec`), and it fails its assertion on more than eight link specifiers
(`extend2_too_many`).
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

theorem linkSpecView_valid (s : relay.LinkSpecifier) : (linkSpecView s).Valid := by
  cases s <;> simp [linkSpecView, LinkSpec.Valid, nats] <;> scalar_tac

theorem set_after_kind {α : Type _} (l body : List α) (k z y : α) :
    (l ++ k :: z :: body).set_opt (l.length + 1) (some y) = l ++ k :: y :: body := by
  induction l with
  | nil => simp [List.set_opt]
  | cons x l ih => simp_all [List.set_opt]

theorem u16_be_map (p : Std.U16) :
    List.map ((fun x : Std.U8 => x.val) ∘ UScalar.mk) p.bv.toBEBytes = beBytes 2 p.val := by
  have := u16_to_be p
  simpa [nats, core.num.U16.to_be_bytes] using this

theorem link_kind_eq (spec : relay.LinkSpecifier) :
    relay.LinkSpecifier.kind spec = ok ⟨BitVec.ofNat 8 (linkSpecView spec).type⟩ := by
  cases spec <;> rfl

/-- `LinkSpecifier::write` appends the specifier's `Spec.LinkSpec.encode`. -/
theorem link_write_spec (spec : relay.LinkSpecifier) (out : alloc.vec.Vec Std.U8)
    (h : out.length + 34 ≤ Usize.max) :
    relay.LinkSpecifier.write spec out ⦃ o =>
      nats o.val = nats out.val ++ (linkSpecView spec).encode ∧
      o.length ≤ out.length + 34 ⦄ := by
  unfold relay.LinkSpecifier.write
  cases spec <;> simp [relay.LinkSpecifier.kind] <;> step* <;>
  first
  | (simp_all [alloc.vec.Vec.length, Slice.length, Array.to_slice, alloc.vec.Vec.val]; omega)
  | (simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
     step*
     simp [core.slice.Slice.get_mut]
     have hi : i4.val < out2.slice.val.length := by
       simp_all [Array.to_slice, Slice.length, alloc.vec.Vec.length, alloc.vec.Vec.val]
     rw [List.getElem?_eq_getElem hi]
     simp only [Slice.set_opt]
     simp_all [Array.to_slice, alloc.vec.Vec.length, Slice.length, alloc.vec.Vec.val]
     rw [set_after_kind]
     simp [nats, linkSpecView, LinkSpec.encode, LinkSpec.type, LinkSpec.body, length_beBytes]
     first | omega | exact ⟨by omega, u16_be_map _⟩)

/-- The octets of the link specifiers from the `k`-th on. -/
def specsOctets (specs : List relay.LinkSpecifier) (k : Nat) : List Nat :=
  ((specs.drop k).map linkSpecView).flatMap LinkSpec.encode

/-- `extend2`'s loop appends every link specifier's encoding in order. -/
theorem extend2_loop_spec (specs : Slice relay.LinkSpecifier) (data : alloc.vec.Vec Std.U8)
    (hd : data.length + 34 * specs.length ≤ Usize.max) :
    relay.extend2_loop ⟨specs, 0⟩ data ⦃ d =>
      nats d.val = nats data.val ++ specsOctets specs.val 0 ∧
      d.length ≤ data.length + 34 * specs.length ⦄ := by
  unfold relay.extend2_loop
  apply loop.spec_decr_nat (fun p => specs.length - p.1.i)
    (fun p => p.1.slice = specs ∧ p.1.i ≤ specs.length ∧
      nats p.2.val ++ specsOctets specs.val p.1.i = nats data.val ++ specsOctets specs.val 0 ∧
      p.2.length + 34 * (specs.length - p.1.i) ≤ data.length + 34 * specs.length)
  · rintro ⟨it, d⟩ ⟨hs, hi, hn, hl⟩
    dsimp only at hs hi hn hl ⊢
    subst hs
    unfold relay.extend2_loop.body core.slice.iter.IteratorSliceIter.next
    by_cases hlt : it.i < it.slice.length
    · simp only [Slice.len_val, hlt, ↓reduceDIte, bind_ok]
      apply WP.spec_bind (link_write_spec _ d (by
        have : 34 ≤ 34 * (it.slice.length - it.i) := by
          have : 1 ≤ it.slice.length - it.i := by omega
          omega
        omega))
      rintro d' ⟨hd', hl'⟩
      simp only [WP.spec_ok]
      refine ⟨⟨?_, by omega, ?_, ?_⟩, by omega⟩
      · trivial
      · rw [← hn, hd']
        have specs_drop : it.slice.val.drop it.i = it.slice[it.i] :: it.slice.val.drop (it.i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt)]; rfl
        simp only [specsOctets, specs_drop, List.map_cons, List.flatMap_cons, List.append_assoc]
        rfl
      · have : it.slice.length - it.i = (it.slice.length - (it.i + 1)) + 1 := by omega
        omega
    · rw [dite_eq_right_of_eq_false (by simpa [Slice.len_val] using hlt)]
      simp only [bind_ok]
      show (ok (ControlFlow.done d) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hdrop : it.slice.val.drop it.i = [] := by simp [Slice.length] at hlt; simp; omega
      refine ⟨?_, ?_⟩
      · simpa [specsOctets, hdrop] using hn
      · omega
  · exact ⟨rfl, Nat.zero_le _, rfl, by simp⟩

/-- `u16::try_from(len).unwrap_or(u16::MAX)` is `len` capped at 65535. -/
theorem try_from_unwrap_or (x : Std.Usize) :
    U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x ⦃ r =>
      (core.result.Result.unwrap_or r core.num.U16.MAX).val = min x.val 65535 ⦄ := by
  unfold U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
  by_cases h : x.val ≤ 65535
  · have hc := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U16) x (by scalar_tac)
    simp only [lift, WP.spec_ok] at hc
    simp [show x.val ≤ U16.max by scalar_tac, hc, core.result.Result.unwrap_or]
    omega
  · simp [show ¬ x.val ≤ U16.max by scalar_tac, core.result.Result.unwrap_or, core.num.U16.MAX,
      U16.rMax]
    omega

/-- `extend2` writes the EXTEND2 body of `Spec.encodeExtend2`, except that `HLEN` is capped at
65535 where the onionskin is longer. -/
theorem extend2_spec (specifiers : Slice relay.LinkSpecifier) (handshake_type : Std.U16)
    (onionskin : Slice Std.U8) (hn : specifiers.length ≤ 8)
    (ho : onionskin.length + 300 ≤ Usize.max) :
    relay.extend2 specifiers handshake_type onionskin ⦃ d =>
      nats d.val = [specifiers.length] ++ specsOctets specifiers.val 0 ++
        beBytes 2 handshake_type.val ++ beBytes 2 (min onionskin.length 65535) ++
        nats onionskin.val ⦄ := by
  unfold relay.extend2
  simp only [Slice.len, relay.LINK_SPECIFIERS_MAX]
  step*
  have hit : iter = ⟨specifiers, 0⟩ := by cases iter; simp_all
  subst hit
  step with extend2_loop_spec as ⟨data1, h1, h2⟩
  have hdl : data.length = 1 := by
    simp [alloc.vec.Vec.length, alloc.vec.Vec.val] at data_post ⊢; simp [data_post, alloc.vec.Vec.new, alloc.vec.Vec.from]
  step as ⟨a, ha⟩
  step as ⟨s, hs⟩
  step as ⟨data2, hd2⟩
  step with try_from_unwrap_or as ⟨r, hr⟩
  step*
  · simp_all [alloc.vec.Vec.length, Slice.length, Array.to_slice, alloc.vec.Vec.val]; omega
  have hlen : len.val = min onionskin.length 65535 := by
    rw [len_post, hr]; simp [Slice.length]
  have hdata : nats data.val = [specifiers.length] := by
    rw [data_post, i2_post]
    simp [alloc.vec.Vec.new, alloc.vec.Vec.from, UScalar.cast_val_eq, alloc.vec.Vec.val]
    scalar_tac
  have hh := u16_be_map handshake_type
  have hl := u16_be_map len
  rw [hlen] at hl
  rw [d_post, data3_post, s1_post, hd2, hs]
  simp only [nats] at h1 hdata ⊢
  simp [Array.to_slice, List.map_append, h1, hdata, a1_post, ha, hh, hl]

/-- With an onionskin of at most 65535 octets, `extend2` writes exactly `Spec.encodeExtend2`. -/
theorem extend2_encode (specifiers : Slice relay.LinkSpecifier) (handshake_type : Std.U16)
    (onionskin : Slice Std.U8) (hn : specifiers.length ≤ 8) (ho : onionskin.length ≤ 65535) :
    relay.extend2 specifiers handshake_type onionskin ⦃ d =>
      nats d.val = encodeExtend2 (specifiers.val.map linkSpecView) handshake_type.val
        (nats onionskin.val) ⦄ := by
  apply WP.spec_mono (extend2_spec specifiers handshake_type onionskin hn (by
    simp [Slice.length] at ho ⊢; scalar_tac))
  intro d hd
  rw [hd]
  simp [encodeExtend2, specsOctets, nats, Slice.length, show min onionskin.val.length 65535 =
    onionskin.val.length by simp [Slice.length] at ho; omega]

/-- More than `LINK_SPECIFIERS_MAX` link specifiers fail the assertion. -/
theorem extend2_too_many (specifiers : Slice relay.LinkSpecifier) (handshake_type : Std.U16)
    (onionskin : Slice Std.U8) (hn : 8 < specifiers.length) :
    relay.extend2 specifiers handshake_type onionskin = fail .assertionFailure := by
  unfold relay.extend2
  simp only [Slice.len, relay.LINK_SPECIFIERS_MAX]
  have : ¬ (Usize.ofNatCore specifiers.val.length (by scalar_tac) ≤ 8#usize) := by
    intro h; have := UScalar.le_equiv _ _ |>.mp h; simp [Slice.length] at this hn; omega
  simp [massert, this]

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

end AnonRpcTor.Proofs
