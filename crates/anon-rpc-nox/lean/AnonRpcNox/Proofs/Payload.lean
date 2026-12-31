import AnonRpcNox.Proofs.Bincode
open Aeneas Aeneas.Std Result ControlFlow

/-!
The payload messages. Each `enc…` here is the upstream Nox wire layout of one message in the
bincode format of `Bincode`: a version octet 1, the enum variant as a `u32`, then the fields in
declaration order.
-/

namespace AnonRpcNox.Payload
open anon_rpc_nox Bincode

theorem payload_version : bincode.PAYLOAD_VERSION = 1#u8 := by unfold bincode.PAYLOAD_VERSION; rfl
theorem service_tunnel_v1 : payload.SERVICE_TUNNEL_V1 = 8#u32 := by
  unfold payload.SERVICE_TUNNEL_V1; rfl
theorem service_variants : payload.SERVICE_VARIANTS = 9#u32 := by
  unfold payload.SERVICE_VARIANTS; rfl

/-- The `open` field: an `Option` of the host string and the port. -/
def encOpen : Option (Str × Std.U16) → List Std.U8
  | none => encBool false
  | some (host, port) => encBool true ++ (encBytes host.val ++ le port)

/-- `ServiceRequest::TunnelV1`, variant 8: tunnel id, sequence, open, acknowledged offset, data,
close and hold time. -/
def encRequest (q : payload.TunnelRequest) : List Std.U8 :=
  1#u8 :: (le (8#u32 : Std.U32) ++ (q.tunnel_id.val ++ (le q.seq ++ (encOpen q.open ++
    (le q.ack_offset ++ (encBytes q.data.val ++ (encBool q.close ++ le q.hold_ms)))))))

/-- The string whose UTF-8 octets a `str` holds. -/
def strOf (h : Str) : String :=
  if hv : (anon_rpc_nox.octets h).IsValidUTF8 then String.ofByteArray _ hv else ""

/-- What decoding gives back for a request. -/
def decodedOf (q : payload.TunnelRequest) : payload.DecodedTunnelRequest :=
  { tunnel_id := q.tunnel_id, seq := q.seq, «open» := q.open.map (fun p => (strOf p.1, p.2)),
    ack_offset := q.ack_offset, data := ⟨q.data⟩, close := q.close, hold_ms := q.hold_ms }

/-- A `str` holds UTF-8: Rust guarantees it of every `&str`. -/
def HostUtf8 (q : payload.TunnelRequest) : Prop :=
  ∀ h p, q.open = some (h, p) → (anon_rpc_nox.octets h).IsValidUTF8

theorem stringOctets_strOf (h : Str) (hv : (anon_rpc_nox.octets h).IsValidUTF8) :
    anon_rpc_nox.stringOctets (strOf h) = h.val := by
  unfold strOf
  rw [dif_pos hv]
  unfold anon_rpc_nox.stringOctets anon_rpc_nox.octets
  have : ((fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) ∘ fun b : Std.U8 => UInt8.ofBitVec b.bv) = id := by
    funext b; rfl
  show List.map _ (List.map _ (Slice.val h)).toArray.toList = _
  rw [List.toList_toArray, List.map_map, this, List.map_id]

theorem decode_request (q : payload.TunnelRequest) (hu : HostUtf8 q) (b : Slice Std.U8)
    (hb : b.val = encRequest q) :
    payload.decode_tunnel_request b = ok (.Ok (decodedOf q)) := by
  simp only [encRequest] at hb
  obtain ⟨r1, hr1, e1⟩ := read_versioned b _ hb
  obtain ⟨r2, hr2, e2⟩ := read_variant r1 9#u32 8#u32 _ hr1 (by decide)
  obtain ⟨r3, hr3, e3⟩ := read_array 16#usize r2 q.tunnel_id _ hr2
  obtain ⟨r4, hr4, e4⟩ := read_u32 r3 q.seq _ hr3
  unfold payload.decode_tunnel_request
  rcases ho : q.open with _ | ⟨host, port⟩
  · rw [ho] at hr4
    simp only [encOpen] at hr4
    obtain ⟨r5, hr5, e5⟩ := read_option r4 false _ hr4
    obtain ⟨r6, hr6, e6⟩ := read_u64 r5 q.ack_offset _ hr5
    obtain ⟨s7, r7, hs7, hr7, e7⟩ := read_bytes r6 q.data.val _ hr6
    obtain ⟨r8, hr8, e8⟩ := read_bool r7 q.close _ hr7
    obtain ⟨r9, hr9, e9⟩ := read_u32 r8 q.hold_ms [] (by rw [hr8, List.append_nil])
    have e10 := read_finish r9 hr9
    have hs : s7 = q.data := Slice.ext _ _ hs7
    subst hs
    simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, service_variants, service_tunnel_v1,
      to_vec_eq, decodedOf, ho]
  · rw [ho] at hr4
    simp only [encOpen, List.append_assoc] at hr4
    have hv := hu host port ho
    obtain ⟨r5, hr5, e5⟩ := read_option r4 true _ hr4
    obtain ⟨r6, hr6, e6⟩ := read_string r5 (strOf host) _
      (by rw [hr5, encString, stringOctets_strOf host hv])
    obtain ⟨r7, hr7, e7⟩ := read_u16 r6 port _ hr6
    obtain ⟨r8, hr8, e8⟩ := read_u64 r7 q.ack_offset _ hr7
    obtain ⟨s9, r9, hs9, hr9, e9⟩ := read_bytes r8 q.data.val _ hr8
    obtain ⟨r10, hr10, e10⟩ := read_bool r9 q.close _ hr9
    obtain ⟨r11, hr11, e11⟩ := read_u32 r10 q.hold_ms [] (by rw [hr10, List.append_nil])
    have e12 := read_finish r11 hr11
    have hs : s9 = q.data := Slice.ext _ _ hs9
    subst hs
    simp [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, service_variants, service_tunnel_v1,
      to_vec_eq, decodedOf, ho]

/-! The tunnel reply. -/

/-- `Fin`'s variant index, in declaration order. -/
def finIdx : payload.Fin → Std.U32
  | .Eof => 0#u32 | .NeedSurbs => 1#u32 | .Expired => 2#u32

/-- `RejectCode`'s variant index, in declaration order. -/
def codeIdx : payload.RejectCode → Std.U32
  | .Malformed => 0#u32 | .Disabled => 1#u32 | .PortNotAllowed => 2#u32
  | .HostNotAllowed => 3#u32 | .NotTls => 4#u32 | .DestinationBlocked => 5#u32
  | .DnsFailed => 6#u32 | .ConnectFailed => 7#u32 | .SessionLimit => 8#u32
  | .RateLimited => 9#u32 | .UnknownSession => 10#u32 | .OutOfOrder => 11#u32
  | .ByteLimit => 12#u32 | .UpstreamClosed => 13#u32 | .Expired => 14#u32

/-- The `fin` field: an `Option` of a `Fin`. -/
def encFin : Option payload.Fin → List Std.U8
  | none => encBool false
  | some f => encBool true ++ le (finIdx f)

/-- `TunnelReply`: variant 0 `Data` (sequence, offset, data, fin) or variant 1 `Rejected`
(sequence, code, retryable, detail). -/
def encReply : payload.TunnelReply → List Std.U8
  | .Data seq off data fin =>
    1#u8 :: (le (0#u32 : Std.U32) ++ (le seq ++ (le off ++ (encBytes data.val ++ encFin fin))))
  | .Rejected seq code retry detail =>
    1#u8 :: (le (1#u32 : Std.U32) ++ (le seq ++ (le (codeIdx code) ++ (encBool retry ++
      encString detail))))

theorem le_len_u8 (x : Std.U8) : (le x).length = 1 := by rw [le_length]; rfl
theorem le_len_u16 (x : Std.U16) : (le x).length = 2 := by rw [le_length]; rfl
theorem le_len_u32 (x : Std.U32) : (le x).length = 4 := by rw [le_length]; rfl
theorem le_len_u64 (x : Std.U64) : (le x).length = 8 := by rw [le_length]; rfl

/-- Lengths of the pieces, for the writers' capacity side conditions. -/
macro "bnd" : tactic => `(tactic| (simp_all [List.length_append, le_len_u16, le_len_u32,
  le_len_u64, encBytes, encLen_length, encBool, encOpen, encRequest, encReply, encFin, encString,
  Slice.len_val,
  Slice.length, Std.Array.to_slice]; try omega))

theorem as_bytes_bind {β : Type} (h : Str) (f : Slice Std.U8 → Result β) :
    (do let x ← core.str.Str.as_bytes h; f x) = f h := by
  unfold core.str.Str.as_bytes; exact bind_tc_ok (α := Slice Std.U8) h f

theorem put_str_spec (out : alloc.vec.Vec Std.U8) (h : Str)
    (hb : out.val.length + 8 + (Slice.val (α := Std.U8) h).length ≤ Std.Usize.max) :
    bincode.put_bytes out h ⦃ o => o.val = out.val ++ encBytes (Slice.val (α := Std.U8) h) ⦄ :=
  put_bytes_spec out h hb

theorem encode_request_spec (q : payload.TunnelRequest) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (encRequest q).length ≤ Std.Usize.max) :
    payload.encode_request q out ⦃ o => o.val = out.val ++ encRequest q ⦄ := by
  unfold payload.encode_request
  rw [payload_version, service_tunnel_v1]
  step with put_u8_spec
  · bnd
  step with put_u32_spec
  · bnd
  simp only [lift, bind_ok]
  step with extend_spec
  · bnd
  step with put_u32_spec
  · bnd
  rcases ho : q.open with _ | ⟨host, port⟩
  · simp only
    step with put_u8_spec
    · bnd
    step with put_u64_spec
    · bnd
    step with put_bytes_spec
    · bnd
    step with put_bool_spec
    · bnd
    step with put_u32_spec
    · bnd
    bnd
  · simp only
    step with put_u8_spec
    · bnd
    rw [as_bytes_bind]
    step with put_str_spec
    · bnd
    step with put_u16_spec
    · bnd
    step with put_u64_spec
    · bnd
    step with put_bytes_spec
    · bnd
    step with put_bool_spec
    · bnd
    step with put_u32_spec
    · bnd
    bnd

/-- The empty output buffer. -/
def empty : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from [] (by simp)

/-- Encoding a tunnel request and decoding the octets gives the request back: the same fields,
the host as the string its UTF-8 octets spell and the data as an owned copy. -/
theorem request_roundtrip (q : payload.TunnelRequest) (hu : HostUtf8 q)
    (h : (encRequest q).length ≤ Std.Usize.max) :
    payload.encode_request q empty ⦃ o =>
      payload.decode_tunnel_request (alloc.vec.Vec.deref o) = ok (.Ok (decodedOf q)) ⦄ :=
  WP.spec_mono (encode_request_spec q empty (by simpa [empty] using h)) fun o ho =>
    decode_request q hu _ (by simp [alloc.vec.Vec.deref, ho, empty])

theorem index_code (c : payload.RejectCode) : payload.RejectCode.index c = ok (codeIdx c) := by
  cases c <;> simp only [payload.RejectCode.index, read_discriminant, codeIdx] <;> congr 1 <;>
    rw [UScalar.eq_equiv, IScalar.hcast_val_eq] <;> simp [payload.RejectCode.read_discriminant]

theorem of_index_code (c : payload.RejectCode) :
    payload.RejectCode.of_index (codeIdx c) = ok (some c) := by
  unfold payload.RejectCode.of_index payload.RejectCode.ALL
  cases c <;> simp [codeIdx, Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from,
    core.num.tryFromUScalar, core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    Basic.get_usize, Std.Array.to_slice, Array.make, Basic.le_usize_max]

theorem fin_get (f : payload.Fin) :
    (do
      let r8 ← Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (finIdx f)
      let r9 ← core.result.Result.map_err
        payload.decode_tunnel_reply.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorDecodeError
        r8 ()
      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r9
      match cf7 with
      | core.ops.control_flow.ControlFlow.Continue val6 => do
        let s ← lift (Std.Array.to_slice payload.Fin.ALL)
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice payload.Fin) s val6
        core.option.Option.ok_or o bincode.DecodeError.Tag
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          payload.Fin (core.convert.FromSame bincode.DecodeError) residual) =
    ok (.Ok f) := by
  cases f <;> simp [finIdx, Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from,
    core.num.tryFromUScalar, core.result.Result.map_err, Basic.get_usize, Std.Array.to_slice,
    payload.Fin.ALL, Array.make, core.option.Option.ok_or, Basic.le_usize_max, lift, bind_ok]

theorem decode_reply (rp : payload.TunnelReply) (b : Slice Std.U8) (hb : b.val = encReply rp) :
    payload.decode_tunnel_reply b = ok (.Ok rp) := by
  unfold payload.decode_tunnel_reply
  cases rp with
  | Data seq off data fin =>
    simp only [encReply] at hb
    obtain ⟨r1, hr1, e1⟩ := read_versioned b _ hb
    obtain ⟨r2, hr2, e2⟩ := read_variant r1 2#u32 0#u32 _ hr1 (by decide)
    obtain ⟨r3, hr3, e3⟩ := read_u32 r2 seq _ hr2
    obtain ⟨r4, hr4, e4⟩ := read_u64 r3 off _ hr3
    obtain ⟨s5, r5, hs5, hr5, e5⟩ := read_bytes r4 data.val _ hr4
    have hs : s5 = data := Slice.ext _ _ hs5
    subst hs
    rcases fin with _ | f
    · simp only [encFin] at hr5
      obtain ⟨r6, hr6, e6⟩ := read_option r5 false [] (by rw [hr5, List.append_nil])
      have e7 := read_finish r6 hr6
      simp [e1, e2, e3, e4, e5, e6, e7]
    · simp only [encFin] at hr5
      obtain ⟨r6, hr6, e6⟩ := read_option r5 true _ hr5
      obtain ⟨r7, hr7, e7⟩ := read_variant r6 3#u32 (finIdx f) [] (by rw [hr6, List.append_nil])
        (by cases f <;> decide)
      have e8 := read_finish r7 hr7
      cases f <;> simp [e1, e2, e3, e4, e5, e6, e7, e8, finIdx,
        Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar,
        core.result.Result.map_err, Basic.get_usize, Std.Array.to_slice, payload.Fin.ALL,
        Array.make, core.option.Option.ok_or, Basic.le_usize_max, lift, bind_ok]
  | Rejected seq code retry detail =>
    simp only [encReply] at hb
    obtain ⟨r1, hr1, e1⟩ := read_versioned b _ hb
    obtain ⟨r2, hr2, e2⟩ := read_variant r1 2#u32 1#u32 _ hr1 (by decide)
    obtain ⟨r3, hr3, e3⟩ := read_u32 r2 seq _ hr2
    obtain ⟨r4, hr4, e4⟩ := read_u32 r3 (codeIdx code) _ hr3
    obtain ⟨r5, hr5, e5⟩ := read_bool r4 retry _ hr4
    obtain ⟨r6, hr6, e6⟩ := read_string r5 detail [] (by rw [hr5, List.append_nil])
    have e7 := read_finish r6 hr6
    simp [e1, e2, e3, e4, e5, e6, e7, of_index_code, core.option.Option.ok_or]

theorem encode_reply_spec (rp : payload.TunnelReply) (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (encReply rp).length ≤ Std.Usize.max) :
    payload.encode_reply rp out ⦃ o => o.val = out.val ++ encReply rp ⦄ := by
  unfold payload.encode_reply
  rw [payload_version]
  step with put_u8_spec
  · cases rp <;> bnd
  cases rp with
  | Data seq off data fin =>
    simp only
    step with put_u32_spec
    · bnd
    step with put_u32_spec
    · bnd
    step with put_u64_spec
    · bnd
    step with put_bytes_spec
    · bnd
    rcases fin with _ | f
    · simp only
      step with put_u8_spec
      · bnd
      simp_all [encReply, encFin, encBool]
    · simp only
      step with put_u8_spec
      · bnd
      cases f <;> simp only <;> step with put_u32_spec <;> bnd <;> rfl
  | Rejected seq code retry detail =>
    simp only
    step with put_u32_spec
    · bnd
    step with put_u32_spec
    · bnd
    rw [index_code, bind_ok]
    step with put_u32_spec
    · bnd
    step with put_bool_spec
    · bnd
    have hd : (anon_rpc_nox.stringOctets detail).length ≤ Std.Usize.max := by
      simp [encReply, encString, encBytes, encLen_length, le_len_u32, encBool] at h; omega
    simp only [alloc.string.String.as_bytes, hd, _root_.dite_true, bind_ok]
    step with put_bytes_spec
    · simp_all [encReply, encString, encBytes, encLen_length, le_len_u32, encBool]; omega
    simp_all [encReply, encString, encBool]

theorem reply_roundtrip (rp : payload.TunnelReply) (h : (encReply rp).length ≤ Std.Usize.max) :
    payload.encode_reply rp empty ⦃ o =>
      payload.decode_tunnel_reply (alloc.vec.Vec.deref o) = ok (.Ok rp) ⦄ :=
  WP.spec_mono (encode_reply_spec rp empty (by simpa [empty] using h)) fun o ho =>
    decode_reply rp _ (by simp [alloc.vec.Vec.deref, ho, empty])

/-! The forward fragment and the service response. -/

theorem relayer_fragment : payload.RELAYER_FRAGMENT = 3#u32 := by
  unfold payload.RELAYER_FRAGMENT; rfl
theorem relayer_variants : payload.RELAYER_VARIANTS = 7#u32 := by
  unfold payload.RELAYER_VARIANTS; rfl
theorem relayer_service_response : payload.RELAYER_SERVICE_RESPONSE = 5#u32 := by
  unfold payload.RELAYER_SERVICE_RESPONSE; rfl

/-- `Fragment`: message id, total, sequence, data and an `Option` of the FEC parameters. -/
def encFragment (f : payload.Fragment) : List Std.U8 :=
  le f.message_id ++ (le f.total ++ (le f.sequence ++ (encBytes f.data.val ++
    match f.fec with
    | none => encBool false
    | some fec => encBool true ++ (le fec.data_shards ++ le fec.original_len))))

/-- `RelayerMessage::Fragment`, variant 3, of a fragment without FEC. -/
def encForward (id : Std.U64) (total seq : Std.U32) (data : Slice Std.U8) : List Std.U8 :=
  1#u8 :: (le (3#u32 : Std.U32) ++
    encFragment { message_id := id, total := total, sequence := seq, data := data, fec := none })

/-- `RelayerMessage::ServiceResponse`, variant 5: the request id, then a single fragment
(total 1, sequence 0) without FEC. -/
def encService (req msg : Std.U64) (data : Slice Std.U8) : List Std.U8 :=
  1#u8 :: (le (5#u32 : Std.U32) ++ (le req ++
    encFragment { message_id := msg, total := 1#u32, sequence := 0#u32, data := data, fec := none }))

theorem read_fragment_eq (r : bincode.Reader) (f : payload.Fragment) (t : List Std.U8)
    (h : r.rest.val = encFragment f ++ t) :
    ∃ r', r'.rest.val = t ∧ payload.read_fragment r = ok (.Ok f, r') := by
  obtain ⟨id, total, seq, data, fec⟩ := f
  simp only [encFragment, List.append_assoc] at h
  obtain ⟨r1, hr1, e1⟩ := read_u64 r id _ h
  obtain ⟨r2, hr2, e2⟩ := read_u32 r1 total _ hr1
  obtain ⟨r3, hr3, e3⟩ := read_u32 r2 seq _ hr2
  obtain ⟨s4, r4, hs4, hr4, e4⟩ := read_bytes r3 data.val _ hr3
  have hs : s4 = data := Slice.ext _ _ hs4
  subst hs
  unfold payload.read_fragment
  rcases fec with _ | ⟨shards, len⟩
  · simp only [List.append_assoc] at hr4
    obtain ⟨r5, hr5, e5⟩ := read_option r4 false _ hr4
    exact ⟨r5, hr5, by simp [e1, e2, e3, e4, e5]⟩
  · simp only [List.append_assoc] at hr4
    obtain ⟨r5, hr5, e5⟩ := read_option r4 true _ hr4
    obtain ⟨r6, hr6, e6⟩ := read_u32 r5 shards _ hr5
    obtain ⟨r7, hr7, e7⟩ := read_u64 r6 len _ hr6
    exact ⟨r7, hr7, by simp [e1, e2, e3, e4, e5, e6, e7]⟩

/-- A forward fragment, zero-padded up to any length within `max`, decodes to the fragment. -/
theorem decode_forward (id : Std.U64) (total seq : Std.U32) (data : Slice Std.U8)
    (b : Slice Std.U8) (max : Std.Usize) (pad : Nat)
    (hb : b.val = encForward id total seq data ++ List.replicate pad 0#u8)
    (hmax : b.val.length ≤ max.val) :
    payload.decode_padded_relayer b max = ok (.Ok (.Fragment
      { message_id := id, total := total, sequence := seq, data := data, fec := none })) := by
  simp only [encForward, List.cons_append, List.append_assoc] at hb
  obtain ⟨r1, hr1, e1⟩ := read_versioned b _ hb
  obtain ⟨r2, hr2, e2⟩ := read_variant r1 7#u32 3#u32 _ hr1 (by decide)
  obtain ⟨r3, hr3, e3⟩ := read_fragment_eq r2 _ _ hr2
  obtain ⟨res, e4, hres⟩ := exists_of_spec (finish_zero_padded_spec r3)
  have hz : res = .Ok () := hres.mpr (by
    rw [hr3]; intro x hx; exact (List.mem_replicate.mp hx).2)
  subst hz
  unfold payload.decode_padded_relayer
  have hn : ¬ b.len > max := by
    have := Slice.len_val b; scalar_tac
  simp [hn, e1, e2, e3, e4, relayer_variants]
  split
  · rename_i hc; exact absurd hc (by decide)
  · simp [e3, e4]
  · rename_i _ h3; exact absurd rfl h3

theorem decode_service (req msg : Std.U64) (data : Slice Std.U8) (b : Slice Std.U8)
    (hb : b.val = encService req msg data) :
    payload.decode_service_response b = ok (.Ok (req,
      { message_id := msg, total := 1#u32, sequence := 0#u32, data := data, fec := none })) := by
  simp only [encService] at hb
  obtain ⟨r1, hr1, e1⟩ := read_versioned b _ hb
  obtain ⟨r2, hr2, e2⟩ := read_variant r1 7#u32 5#u32 _ hr1 (by decide)
  obtain ⟨r3, hr3, e3⟩ := read_u64 r2 req _ hr2
  obtain ⟨r4, hr4, e4⟩ := read_fragment_eq r3 _ [] (by rw [hr3, List.append_nil])
  have e5 := read_finish r4 hr4
  unfold payload.decode_service_response
  simp [e1, e2, e3, e4, e5, relayer_variants, relayer_service_response]

macro "bnd2" : tactic => `(tactic| (simp_all [List.length_append, le_len_u32, le_len_u64,
  encBytes, encLen_length, encBool, encForward, encService, encFragment, Slice.len_val,
  Slice.length] <;> omega))

theorem encode_forward_spec (id : Std.U64) (total seq : Std.U32) (data : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (encForward id total seq data).length ≤ Std.Usize.max) :
    payload.encode_forward_fragment id total seq data out ⦃ o =>
      o.val = out.val ++ encForward id total seq data ⦄ := by
  unfold payload.encode_forward_fragment
  rw [payload_version, relayer_fragment]
  step with put_u8_spec
  · bnd2
  step with put_u32_spec
  · bnd2
  step with put_u64_spec
  · bnd2
  step with put_u32_spec
  · bnd2
  step with put_u32_spec
  · bnd2
  step with put_bytes_spec
  · bnd2
  step with put_u8_spec
  · bnd2
  bnd2

theorem encode_service_spec (req msg : Std.U64) (data : Slice Std.U8)
    (out : alloc.vec.Vec Std.U8)
    (h : out.val.length + (encService req msg data).length ≤ Std.Usize.max) :
    payload.encode_service_response req msg data out ⦃ o =>
      o.val = out.val ++ encService req msg data ⦄ := by
  unfold payload.encode_service_response
  rw [payload_version, relayer_service_response]
  step with put_u8_spec
  · bnd2
  step with put_u32_spec
  · bnd2
  step with put_u64_spec
  · bnd2
  step with put_u64_spec
  · bnd2
  step with put_u32_spec
  · bnd2
  step with put_u32_spec
  · bnd2
  step with put_bytes_spec
  · bnd2
  step with put_u8_spec
  · bnd2
  bnd2

/-- Encoding a forward fragment and decoding it, after any zero padding that stays within the
decoder's limit, gives the fragment back. -/
theorem forward_roundtrip (id : Std.U64) (total seq : Std.U32) (data : Slice Std.U8)
    (max : Std.Usize) (pad : Nat)
    (h : (encForward id total seq data).length + pad ≤ max.val) :
    payload.encode_forward_fragment id total seq data empty ⦃ o =>
      ∀ b : Slice Std.U8, b.val = o.val ++ List.replicate pad 0#u8 →
        payload.decode_padded_relayer b max = ok (.Ok (.Fragment
          { message_id := id, total := total, sequence := seq, data := data, fec := none })) ⦄ :=
  WP.spec_mono (encode_forward_spec id total seq data empty (by
      have := max.hBounds; simp [empty]; scalar_tac)) fun o ho b hb =>
    decode_forward id total seq data b max pad (by simp [hb, ho, empty])
      (by simp [hb, ho, empty]; omega)

/-- Encoding a service response and decoding it gives the request id and the single fragment. -/
theorem service_roundtrip (req msg : Std.U64) (data : Slice Std.U8)
    (h : (encService req msg data).length ≤ Std.Usize.max) :
    payload.encode_service_response req msg data empty ⦃ o =>
      payload.decode_service_response (alloc.vec.Vec.deref o) = ok (.Ok (req,
        { message_id := msg, total := 1#u32, sequence := 0#u32, data := data, fec := none })) ⦄ :=
  WP.spec_mono (encode_service_spec req msg data empty (by simpa [empty] using h)) fun o ho =>
    decode_service req msg data _ (by simp [alloc.vec.Vec.deref, ho, empty])

/-! Every decoder is total: on any input it returns `Ok` or `Err` and never panics, so no read
goes past the input. -/

attribute [local step] versioned_spec variant_spec array_spec u32_spec u16_spec u64_spec
  option_spec bool_spec string_spec bytes_spec finish_spec

theorem decode_request_total (b : Slice Std.U8) :
    payload.decode_tunnel_request b ⦃ _ => True ⦄ := by
  unfold payload.decode_tunnel_request
  step*

theorem try_from_u32_spec (x : Std.U32) :
    Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from x ⦃ r =>
      ∃ k : Std.Usize, r = .Ok k ∧ k.val = x.val ⦄ := by
  have : x.val ≤ UScalar.max UScalarTy.Usize := by
    have := x.hBounds
    rw [Basic.le_usize_max] <;> scalar_tac
  simp only [Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from, core.num.tryFromUScalar,
    this, ite_true, WP.spec_ok]
  exact ⟨_, rfl, by simp⟩

theorem map_err_total {T E F O : Type} (fn : core.ops.function.FnOnce O E F)
    (x : core.result.Result T E) (o : O) (h : ∀ e, ∃ v, fn.call_once o e = ok v) :
    core.result.Result.map_err fn x o ⦃ _ => True ⦄ := by
  cases x with
  | Ok v => simp [core.result.Result.map_err]
  | Err e =>
    obtain ⟨v, hv⟩ := h e
    simp [core.result.Result.map_err, hv]

theorem result_ok_total {T E : Type} (x : core.result.Result T E) :
    core.result.Result.ok x ⦃ _ => True ⦄ := by
  cases x <;> simp [core.result.Result.ok]

theorem option_branch_total {T : Type} (x : Option T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch x ⦃ r =>
      ∀ v, r = .Continue v → x = some v ⦄ := by
  cases x <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch]

theorem option_residual_total {T : Type} (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r ⦃ _ => True ⦄ := by
  simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem get_total {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ _ => True ⦄ := by
  rw [Basic.get_usize]; split <;> simp

theorem ok_or_total {T E : Type} (x : Option T) (e : E) :
    core.option.Option.ok_or x e ⦃ _ => True ⦄ := by
  cases x <;> simp [core.option.Option.ok_or]

attribute [local step] try_from_u32_spec map_err_total result_ok_total option_branch_total
  option_residual_total get_total ok_or_total

theorem read_fragment_total (r : bincode.Reader) :
    payload.read_fragment r ⦃ _ => True ⦄ := by
  unfold payload.read_fragment
  step*

attribute [local step] read_fragment_total

theorem of_index_total (v : Std.U32) : payload.RejectCode.of_index v ⦃ _ => True ⦄ := by
  unfold payload.RejectCode.of_index
  step*

attribute [local step] of_index_total

theorem decode_reply_total (b : Slice Std.U8) :
    payload.decode_tunnel_reply b ⦃ _ => True ⦄ := by
  unfold payload.decode_tunnel_reply
  step*
  all_goals first | (intro e; exact ⟨_, rfl⟩) | simp_all

theorem decode_service_total (b : Slice Std.U8) :
    payload.decode_service_response b ⦃ _ => True ⦄ := by
  unfold payload.decode_service_response
  step*

/-- `surbs_len` counts octets that are there: the SURBs it measures lie within the input, so the
split after it is in range. -/
theorem surbs_len_spec (surbs : Slice Std.U8) (count : Std.Usize) :
    payload.surbs_len surbs count ⦃ r => ∀ used, r = .Ok used → used.val ≤ surbs.length ⦄ := by
  unfold payload.surbs_len payload.surbs_len_loop
  apply WP.spec_bind (Pₘ := fun p => p.1.val ≤ surbs.length)
  · apply loop.spec_decr_nat (fun p : Std.Usize × Std.Usize × Bool => count.val - p.2.1.val)
      (fun p => p.1.val ≤ surbs.length)
    · rintro ⟨used, taken, short⟩ hu
      simp only at hu ⊢
      unfold payload.surbs_len_loop.body
      split
      · split
        · simp [hu]
        · rename_i hlt hs
          rw [Basic.get_from]
          by_cases hle : used.val ≤ surbs.length
          · simp only [hle, ite_true, bind_ok]
            unfold surb.node.Surb.decode
            rcases hd : surbDecoded (surbs.drop used) with _ | ⟨sb, n, hn⟩
            · simp only [bind_ok]
              step
              refine ⟨hu, ?_⟩
              scalar_tac
            · simp only [bind_ok]
              have hn' : n ≤ surbs.length - used.val := by
                simpa [Slice.length] using hn
              have hlen : (Std.Usize.ofNatCore n (by have := hn; scalar_tac)).val = n := by
                simp only [Std.Usize.ofNatCore, UScalar.ofNatCore_val_eq]
              step*
              all_goals (simp only [Std.Usize.ofNatCore, UScalar.ofNatCore_val_eq] at *; scalar_tac)
          · simp only [hle, ite_false, bind_ok]
            step*
            all_goals first | exact ⟨hu, by scalar_tac⟩ | scalar_tac
      · simp [hu]
    · simp
  · rintro ⟨used, short⟩ hu
    simp only at hu
    cases short <;> simp_all

theorem impl_rest_total (r : bincode.Reader) : bincode.Reader.impl.rest r ⦃ s => s = r.rest ⦄ := by
  simp [bincode.Reader.impl.rest]

theorem try_from_u64_total (x : Std.U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ _ => True ⦄ := by
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  split <;> simp

theorem all_zero_total (b : Slice Std.U8) : bincode.all_zero b ⦃ _ => True ⦄ :=
  WP.spec_mono (all_zero_spec b) (fun _ _ => trivial)

attribute [local step] surbs_len_spec impl_rest_total try_from_u64_total all_zero_total
  finish_zero_padded_spec

theorem relayer_anonymous_total (r : bincode.Reader) :
    (do
      let (r3, reader1) ← bincode.Reader.bytes r
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 => do
        let (r4, reader2) ← bincode.Reader.u64 reader1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 => do
          let r5 ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from val2
          let r6 ← core.result.Result.map_err
            payload.decode_padded_relayer.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorDecodeError
            r5 ()
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 => do
            let surbs ← bincode.Reader.impl.rest reader2
            let r7 ← payload.surbs_len surbs val3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 => do
              let (surbs1, padding) ← core.slice.Slice.split_at surbs val4
              let b ← bincode.all_zero padding
              if b then ok (core.result.Result.Ok (payload.Relayer.AnonymousRequest val1 surbs1 val3))
              else ok (core.result.Result.Err bincode.DecodeError.Trailing)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                payload.Relayer (core.convert.FromSame bincode.DecodeError) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              payload.Relayer (core.convert.FromSame bincode.DecodeError) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            payload.Relayer (core.convert.FromSame bincode.DecodeError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          payload.Relayer (core.convert.FromSame bincode.DecodeError) residual :
      Result (core.result.Result payload.Relayer bincode.DecodeError)) ⦃ _ => True ⦄ := by
  step*
  all_goals first | (intro e; exact ⟨_, rfl⟩) | (simp_all; done) | (cases r7 <;> simp_all)

/-- The relayer decoder is total: on any input and limit it returns `Ok` or `Err`, never panics,
so every read and the split after the SURBs stay within the input. -/
theorem decode_relayer_total (b : Slice Std.U8) (max : Std.Usize) :
    payload.decode_padded_relayer b max ⦃ _ => True ⦄ := by
  unfold payload.decode_padded_relayer
  dsimp only
  split
  · simp
  · step
    cases r with
    | Err e => simp
    | Ok r1 =>
      simp only [Basic.branch_ok, bind_ok]
      step
      cases r2 with
      | Err e => simp
      | Ok v =>
        simp only [Basic.branch_ok, bind_ok]
        split
        · exact relayer_anonymous_total _
        · step*
        · simp

end AnonRpcNox.Payload
