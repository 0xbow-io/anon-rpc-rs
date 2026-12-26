import TlsClient.Proofs.Authentic

/-!
# The client that the caller holds

`Client` is `Connection` with the configuration and the server's name that every call runs under.
`Runs` relates it to the specification's client, and each operation keeps that relation. The main
theorem is `connected_spec`: `Client::is_connected` returns `true` only when the specification's
client is connected after the same octets. The client then has the specification's keys, and the
server is authenticated. `client_input_spec` says what a refusal is: the specification refuses the
same octets, and the queued alert is the specification's.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP TlsClient.MachineP
  TlsClient.HkdfP

variable {P V H K E D Pk : Type}

/-! ## The configuration and the name -/

theorem protocols_spec (alpn : Slice (Slice Std.U8)) :
    client.protocols_are_valid (Shared0T.Insts.CoreConvertAsRef
      (Slice.Insts.CoreConvertAsRefSlice Std.U8)) alpn ⦃ b => b = true →
        alpn.val.length ≤ 8 ∧ ∀ s ∈ alpn.val, 1 ≤ s.val.length ∧ s.val.length ≤ 255 ⦄ := by
  have h8 : client.MAX_ALPN_PROTOCOLS.val = 8 := by simp [client.MAX_ALPN_PROTOCOLS]
  have hlv : (Slice.len alpn).val = alpn.val.length := by rw [Slice.len_val]
  unfold client.protocols_are_valid
  by_cases hm : Slice.len alpn > client.MAX_ALPN_PROTOCOLS
  · rw [ite_of_pos hm, WP.spec_ok]; intro h; cases h
  rw [ite_of_neg hm]
  have hm : ¬ client.MAX_ALPN_PROTOCOLS.val < (Slice.len alpn).val := hm
  unfold client.protocols_are_valid_loop
  apply WP.spec_bind (Pₘ := fun i : Std.Usize => i.val ≤ alpn.val.length ∧
    ∀ s ∈ alpn.val.take i.val, 1 ≤ s.val.length ∧ s.val.length ≤ 255)
  · apply loop.spec_decr_nat (fun i : Std.Usize => alpn.val.length - i.val)
      (fun i : Std.Usize => i.val ≤ alpn.val.length ∧
        ∀ s ∈ alpn.val.take i.val, 1 ≤ s.val.length ∧ s.val.length ≤ 255)
    · rintro i ⟨hi, hall⟩
      unfold client.protocols_are_valid_loop.body
      by_cases hlt : i < Slice.len alpn
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]; exact ⟨hi, hall⟩
      rw [ite_of_pos hlt]
      have hlt : i.val < (Slice.len alpn).val := hlt
      step as ⟨t, ht⟩
      simp only [Shared0T.Insts.CoreConvertAsRef, Shared0T.Insts.CoreConvertAsRef.as_ref,
        Slice.Insts.CoreConvertAsRefSlice, Slice.Insts.CoreConvertAsRefSlice.as_ref, bind_ok,
        core.slice.Slice.is_empty]
      by_cases he : t.val = []
      · rw [ite_of_pos (by simp [he]), WP.spec_ok]
        exact ⟨hi, hall⟩
      rw [ite_of_neg (by simpa [Slice.length] using he)]
      by_cases h255 : Slice.len t ≤ 255#usize
      swap
      · rw [ite_of_neg h255, WP.spec_ok]; exact ⟨hi, hall⟩
      rw [ite_of_pos h255]
      have h255 : (Slice.len t).val ≤ 255 := h255
      rw [Slice.len_val] at h255
      have h255 : t.val.length ≤ 255 := h255
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega⟩
      intro s hs
      rw [hi3, List.take_succ, List.mem_append] at hs
      rcases hs with hs | hs
      · exact hall s hs
      · rw [List.getElem?_eq_getElem (by omega)] at hs
        simp only [Option.toList_some, List.mem_singleton] at hs
        have : s = t := by rw [hs, ht]
        subst this
        exact ⟨List.length_pos_iff.mpr he, h255⟩
    · exact ⟨Nat.zero_le _, by simp⟩
  rintro i ⟨hi, hall⟩
  rw [WP.spec_ok]
  intro h
  have h : i = Slice.len alpn := by simpa using h
  rw [h, hlv, List.take_length] at hall
  exact ⟨by omega, hall⟩

theorem name_valid_spec (n : client.ServerName) :
    client.ServerName.is_valid n ⦃ b => b = true → (∀ d, n = .Dns d → 1 ≤ d.val.length ∧
      d.val.length ≤ 253) ∧ ∀ a, n = .Ip a → a.val.length ≤ 253 ⦄ := by
  have h253 : cache.MAX_NAME_LEN.val = 253 := by simp [cache.MAX_NAME_LEN]
  unfold client.ServerName.is_valid
  cases n with
  | Dns d =>
    simp only [core.slice.Slice.is_empty, bind_ok]
    by_cases he : d.val = []
    · rw [ite_of_pos (by simp [he]), WP.spec_ok]; intro h; cases h
    rw [ite_of_neg (by simpa [Slice.length] using he), WP.spec_ok]
    intro h
    have h : (Slice.len d).val ≤ cache.MAX_NAME_LEN.val := by simpa using h
    rw [Slice.len_val] at h
    have h : d.val.length ≤ _ := h
    refine ⟨?_, fun _ h => by cases h⟩
    rintro _ ⟨⟩
    exact ⟨List.length_pos_iff.mpr he, by omega⟩
  | Ip a =>
    have key : (Slice.len a).val = 4 ∨ (Slice.len a).val = 16 →
        ((∀ d, client.ServerName.Ip a = .Dns d → 1 ≤ d.val.length ∧ d.val.length ≤ 253) ∧
          ∀ b, client.ServerName.Ip a = .Ip b → b.val.length ≤ 253) := by
      intro h
      rw [Slice.len_val] at h
      refine ⟨fun _ h => (by cases h), ?_⟩
      rintro _ ⟨⟩
      have h : a.val.length = 4 ∨ a.val.length = 16 := h
      omega
    dsimp only
    by_cases h4 : Slice.len a = 4#usize
    · rw [ite_of_pos h4, WP.spec_ok]
      exact fun _ => key (Or.inl (by rw [h4]; rfl))
    · rw [ite_of_neg h4, WP.spec_ok]
      intro h
      have h : Slice.len a = 16#usize := by simpa using h
      exact key (Or.inr (by rw [h]; rfl))

/-- `OwnedName::new` keeps the name: `get` returns it. -/
theorem owned_name_spec (n : client.ServerName) (hd : ∀ d, n = .Dns d → d.val.length ≤ 253)
    (hi : ∀ a, n = .Ip a → a.val.length ≤ 253) :
    client.OwnedName.new n ⦃ o => client.OwnedName.get o = ok n ⦄ := by
  have main : ∀ (src : Slice Std.U8), src.val.length ≤ 253 → ∀ b : Bool,
      (do
        let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
          (Array.repeat 253#usize 0#u8) { «end» := Slice.len src }
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s src
        ok ({ octets := index_mut_back s1, len := Slice.len src, ip := b } : client.OwnedName)) ⦃ o =>
          client.OwnedName.get o = ok (if b then .Ip src else .Dns src) ⦄ := by
    intro src hl b
    have hlv : (Slice.len src).val = src.val.length := by rw [Slice.len_val]
    step as ⟨s, back, hs, hsl, hback⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s src
      (by rw [hsl, hlv]) as ⟨s1, hs1⟩
    unfold client.OwnedName.get
    have hidx : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) (back s1)
        { «end» := Slice.len src } ⦃ r => r = src ⦄ := by
      step as ⟨r, hr, _⟩
      apply Slice.ext
      have hts : (Array.to_slice (back s1)).val = (back s1).val := by simp [Array.to_slice]
      rw [hr, hts, hback, hs1]
      have := setSlice_mid [] (List.replicate src.val.length 0#u8)
        (List.replicate (253 - src.val.length) 0#u8) src.val 0 rfl (by simp)
      rw [List.nil_append, List.nil_append, ← List.replicate_add, Nat.add_sub_cancel' hl] at this
      rw [show (Array.repeat 253#usize 0#u8).val = List.replicate 253 0#u8 from by simp, this, hlv]
      simp [List.slice]
    obtain ⟨r, h1, rfl⟩ := ok_of_spec hidx
    rw [h1]
    cases b <;> simp
  unfold client.OwnedName.new
  cases n with
  | Dns d =>
    simp only [client.ServerName.octets, client.ServerName.dns, bind_ok, core.option.Option.is_none,
      Option.isNone_some]
    exact main d (hd d rfl) false
  | Ip a =>
    simp only [client.ServerName.octets, client.ServerName.dns, bind_ok, core.option.Option.is_none,
      Option.isNone_none]
    exact main a (hi a rfl) true

/-! ## The client and the specification's -/

section
variable {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
  {Abs : suite.HashAlg → List Std.U8 → H → Prop}
  {cfg : Tls.Spec.ClientConfig Pk} {h : Tls.Spec.Hello}
  {x : client.Client P V H K E D} {c : Tls.Spec.Connection} {rcv dlv : ByteArray}

/-- `x` is the specification's client `c` after the server's octets `rcv`, of which the caller has
read the application data `dlv`. -/
def Runs (inst : provider.Provider P H K E D) (vinst : verify.Authenticator V P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop)
    (cfg : Tls.Spec.ClientConfig Pk) (h : Tls.Spec.Hello)
    (x : client.Client P V H K E D) (c : Tls.Spec.Connection) (rcv dlv : ByteArray) : Prop :=
  ∃ sn, client.OwnedName.get x.server = ok sn ∧
    Laws inst vinst Abs ⟨x.provider, x.config, sn, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg ∧
    Driven inst Abs ⟨x.provider, x.config, sn, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg h x.connection c rcv dlv

/-- `Client::new`: a client that has queued its ClientHello, or an error of the caller's
configuration or of the provider. -/
theorem new_spec (p : P) (config : client.Config V) (server : client.ServerName)
    (cached : Option group.NamedGroup)
    (law : EnvOk ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ → Laws inst vinst Abs ⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ cfg)
    (glaw : GenLaw inst p) :
    client.Client.new inst vinst p config server cached ⦃ r => match r with
      | .Ok x => ∃ h c ch, FirstHello config h ∧ h.messages = [ch] ∧
          Runs inst vinst Abs cfg h x c ByteArray.empty ByteArray.empty ∧
          PlainRecords 0x0301 ch (bs x.connection.io.out.val)
      | .Err e => LocalErr e ⦄ := by
  have hconf : LocalErr .Config := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  unfold client.Client.new
  step with protocols_spec config.alpn as ⟨b, hb⟩
  by_cases hb1 : b = true
  swap
  · rw [ite_of_neg hb1, WP.spec_ok]; exact hconf
  rw [ite_of_pos hb1]
  step with name_valid_spec server as ⟨b', hb'⟩
  by_cases hb2 : b' = true
  swap
  · rw [ite_of_neg hb2, WP.spec_ok]; exact hconf
  rw [ite_of_pos hb2]
  obtain ⟨h1, h2⟩ := hb hb1
  obtain ⟨h3, h4⟩ := hb' hb2
  have henv : EnvOk (⟨p, config, server, Array.to_slice _root_.tls_client.verify.OFFERED_SCHEMES⟩ : handshake.Env P V) :=
    ⟨fun n hn => ⟨(h3 n hn).1, (h3 n hn).2.trans (by norm_num)⟩, h1, h2⟩
  simp only [lift, bind_ok]
  step with start_connection_spec (vinst := vinst) (Abs := Abs) cfg henv glaw cached as ⟨r, hr⟩
  cases r with
  | Err e => question; exact hr
  | Ok y =>
    question
    step with owned_name_spec server (fun d hd => (h3 d hd).2) h4 as ⟨o, ho⟩
    obtain ⟨h, c, ch, k1, k2, k3, k4⟩ := hr
    exact ⟨h, c, ch, k1, k2, ⟨server, ho, law henv, k3⟩, k4⟩

/-- `Client::input`: the server's octets in pieces of any length. The client after them is the
specification's. When it fails, the specification refuses the octets taken, or the server ended
the connection, or the error is the client's own (`Failed`). -/
theorem client_input_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv) (data : Slice Std.U8) :
    client.Client.input inst vinst x data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧
          (n.val = data.val.length ∨ y.2.connection.plain_at ≠ y.2.connection.plain_end) ∧
          (∃ c', Runs inst vinst Abs cfg h y.2 c' (rcv ++ bs (data.val.take n.val)) dlv) ∧
          ∃ o, bs y.2.connection.io.out.val = bs x.connection.io.out.val ++ o
      | .Err e => y.2.connection.phase = .Failed e ∧ ∃ sn n, client.OwnedName.get x.server = ok sn ∧
          n ≤ data.val.length ∧
          Failed inst vinst ⟨x.provider, x.config, sn, Array.to_slice verify.OFFERED_SCHEMES⟩ cfg h
            (rcv ++ bs (data.val.take n)) (bs x.connection.io.out.val) y.2.connection.io e ⦄ := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  unfold client.Client.input
  rw [h1]
  simp only [lift, bind_ok]
  step with input_spec law x.connection hd data as ⟨r, y, hy⟩
  cases r with
  | Err e =>
    obtain ⟨k1, n, k2, k3⟩ := hy
    exact ⟨k1, sn, n, rfl, k2, k3⟩
  | Ok n =>
    obtain ⟨k1, k2, ⟨c', k3⟩, k4⟩ := hy
    exact ⟨k1, k2, ⟨c', sn, h1, law, k3⟩, k4⟩

/-- `Client::write`. -/
theorem client_write_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv) (data : Slice Std.U8) :
    client.Client.write inst vinst x data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          ∃ e e' ws o, c.session = .connected e ∧
            Runs inst vinst Abs cfg h y.2 { c with session := .connected e' } rcv dlv ∧
            ws ≤ keyUpdateAfter ∧ SentData e e' ws (bs (data.val.take n.val)) o ∧
            bs y.2.connection.io.out.val = bs x.connection.io.out.val ++ o
      | .Err err => (err = .Closed ∧ y.2 = x ∧ c.session.handshaking = true) ∨
          (err = .BufferFull ∧ ∃ e' o,
            Runs inst vinst Abs cfg h y.2 { c with session := .connected e' } rcv dlv ∧
            bs y.2.connection.io.out.val = bs x.connection.io.out.val ++ o) ∨
          (∃ e ws, c.session = .connected e ∧ WriteWhy inst x.provider e ws err ∧
            y.2.connection.phase = .Failed err ∧ y.2.connection.io.out.val.length ≤ outCap) ⦄ := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  unfold client.Client.write
  step with write_spec law.hmac law.key hd data as ⟨r, y, hy⟩
  cases r with
  | Ok n =>
    obtain ⟨k1, k2, e, e', ws, o, k3, k4, k5⟩ := hy
    exact ⟨k1, k2, e, e', ws, o, k3, ⟨sn, h1, law, k4⟩, k5⟩
  | Err err =>
    rcases hy with ⟨rfl, rfl, k⟩ | ⟨rfl, e', o, k1, k2⟩ | k
    · exact Or.inl ⟨rfl, rfl, k⟩
    · exact Or.inr (Or.inl ⟨rfl, e', o, ⟨sn, h1, law, k1⟩, k2⟩)
    · exact Or.inr (Or.inr k)

/-- `Client::write`: the records of `client_write_spec`, at the sequence number of the client's write
state, which the record moves one on (RFC 8446 section 5.3); for want of room, what `Queued` says. -/
theorem client_write_seq_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv) (data : Slice Std.U8) :
    client.Client.write inst vinst x data ⦃ y => match y.1 with
      | .Ok n => n.val ≤ data.val.length ∧ (0 < data.val.length → 0 < n.val) ∧
          ∃ e e' ws seq o, c.session = .connected e ∧
            Runs inst vinst Abs cfg h y.2 { c with session := .connected e' } rcv dlv ∧
            ws ≤ keyUpdateAfter ∧ SentAt e e' ws seq (bs (data.val.take n.val)) o ∧
            bs y.2.connection.io.out.val = bs x.connection.io.out.val ++ o ∧
            (∃ p, x.connection.io.write = some p ∧ DirRep inst e.suite e.clientApp ws p) ∧
            ∃ p', y.2.connection.io.write = some p' ∧ DirRep inst e'.suite e'.clientApp (seq + 1) p'
      | .Err err => (err = .Closed ∧ y.2 = x ∧ c.session.handshaking = true) ∨
          (err = .BufferFull ∧ ∃ e, c.session = .connected e ∧ ∃ e' ws u,
            (∃ p, x.connection.io.write = some p ∧ DirRep inst e.suite e.clientApp ws p) ∧
            Queued e e' ws u ∧
            Runs inst vinst Abs cfg h y.2 { c with session := .connected e' } rcv dlv ∧
            bs y.2.connection.io.out.val = bs x.connection.io.out.val ++ u) ∨
          (∃ e ws, c.session = .connected e ∧ WriteWhy inst x.provider e ws err ∧
            y.2.connection.phase = .Failed err ∧ y.2.connection.io.out.val.length ≤ outCap) ⦄ := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  unfold client.Client.write
  step with write_seq_spec law.hmac law.key hd data as ⟨r, y, hy⟩
  cases r with
  | Ok n =>
    obtain ⟨k1, k2, e, e', ws, sq, o, k3, k4, k5, k6, k7, k8, k9⟩ := hy
    exact ⟨k1, k2, e, e', ws, sq, o, k3, ⟨sn, h1, law, k4⟩, k5, k6, k7, k8, k9⟩
  | Err err =>
    rcases hy with ⟨rfl, rfl, k⟩ | ⟨rfl, e, k0, e', ws, u, k1, k2, k3, k4⟩ | k
    · exact Or.inl ⟨rfl, rfl, k⟩
    · exact Or.inr (Or.inl ⟨rfl, e, k0, e', ws, u, k1, k2, ⟨sn, h1, law, k3⟩, k4⟩)
    · exact Or.inr (Or.inr k)

/-- `Client::read`: the server's application data, in order. -/
theorem client_read_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv) (out : Slice Std.U8) :
    client.Client.read inst vinst x out ⦃ r y out' => ∃ n : Std.Usize, r = .Ok n ∧
      n.val ≤ out.val.length ∧ out'.val.length = out.val.length ∧
      out'.val.drop n.val = out.val.drop n.val ∧
      (n.val = 0 → out.val.length = 0 ∨ x.connection.plain_at = x.connection.plain_end) ∧
      Runs inst vinst Abs cfg h y c rcv (dlv ++ bs (out'.val.take n.val)) ⦄ := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  unfold client.Client.read
  step with read_spec hd out as ⟨r, y, out', n, k1, k2, k3, k4, k5, k6, k7⟩
  exact ⟨n, k1, k2, k3, k4, k5, sn, h1, law, k7⟩

/-- `Client::consume_output` drops the octets sent. -/
theorem client_consume_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv) (n : Std.Usize)
    (hn : n.val ≤ x.connection.io.out.val.length) :
    client.Client.consume_output inst vinst x n ⦃ y => Runs inst vinst Abs cfg h y c rcv dlv ∧
      y.connection.io.out.val = x.connection.io.out.val.drop n.val ⦄ := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  unfold client.Client.consume_output
  step with consume_output_spec hd n hn as ⟨y, k1, k2⟩
  exact ⟨⟨sn, h1, law, k1⟩, k2⟩

/-- `Client::close`: the `close_notify` alert of section 6.1. -/
theorem client_close_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv) :
    client.Client.close inst vinst x ⦃ y => y.connection.phase = .Closed ∧
      y.connection.io.out.val.length ≤ outCap ∧ ∃ ws, ws ≤ keyUpdateAfter ∧
        Alerted c.session ws .closeNotify (bs x.connection.io.out.val)
          (bs y.connection.io.out.val) ⦄ := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  unfold client.Client.close
  step with close_spec hd as ⟨y, k1, k2, k3, k4, k5⟩
  exact ⟨k1, k2, k3, k4, k5⟩

/-- A failed client stays failed: every call returns the first error and changes nothing. -/
theorem failed_spec {e : error.Error} (hf : x.connection.phase = .Failed e)
    (data : Slice Std.U8) {sn : client.ServerName} (hn : client.OwnedName.get x.server = ok sn) :
    client.Client.input inst vinst x data = ok (.Err e, x) ∧
    client.Client.write inst vinst x data = ok (.Err e, x) ∧
    client.Client.close inst vinst x = ok x ∧
    client.Client.is_connected inst vinst x = ok false := by
  obtain ⟨p, cf, sv, cn⟩ := x
  dsimp only at hf hn ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold client.Client.input connection.Connection.input connection.Connection.live
    dsimp only
    rw [hn, hf]
    simp [lift, branch_err, residual_err]
  · unfold client.Client.write connection.Connection.write connection.Connection.live
    dsimp only
    rw [hf]
    simp [branch_err, residual_err]
  · unfold client.Client.close connection.Connection.close
    dsimp only
    rw [hf]
    simp [← hf]
  · unfold client.Client.is_connected connection.Connection.is_connected
      connection.Connection.status
    dsimp only
    rw [hf]
    simp [client.Status.Insts.CoreCmpPartialEqStatus.eq, client.Status.read_discriminant]

/-! ## The connected client -/

/-- `Client::is_connected` answers for the specification's client. -/
theorem connected_iff (hx : Runs inst vinst Abs cfg h x c rcv dlv) :
    client.Client.is_connected inst vinst x = ok (!c.session.handshaking) := by
  obtain ⟨sn, -, -, hd⟩ := hx
  obtain ⟨st, ws, hph, -, hh⟩ := hd.between.live
  obtain ⟨b, hb, rfl⟩ := ok_of_spec (is_connected_spec inst x.connection hph)
  unfold client.Client.is_connected
  rw [hb, handshaking_spec hh, Bool.not_not]

/-- The main theorem. When `Client::is_connected` returns `true`, the specification's client is
connected after the same octets, so the server is authenticated (`Authentic`). The client reads
under the specification's `server_application_traffic_secret_N` and writes under its
`client_application_traffic_secret_N`, and the suite, the group and the application protocol that
it reports are the specification's. -/
theorem connected_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv)
    (hc : client.Client.is_connected inst vinst x = ok true) :
    ∃ e, c.session = .connected e ∧ Authentic cfg h e ∧
      (∃ b rest, rcv = b ++ rest ∧ Tls.Spec.Run cfg h b c) ∧
      (∃ r w ws, x.connection.io.read = some r ∧ DirRep inst e.suite e.serverApp c.seq r ∧
        x.connection.io.write = some w ∧ DirRep inst e.suite e.clientApp ws w) ∧
      (∃ cs, client.Client.cipher_suite inst vinst x = ok (some cs) ∧ specSuite cs = e.suite) ∧
      (∃ g, client.Client.negotiated_group inst vinst x = ok (some g) ∧ specGroup g = e.group) ∧
      ∃ a, client.Client.alpn_protocol inst vinst x = ok a ∧ a.map (fun s => bs s.val) = e.alpn := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  obtain ⟨st, ws, hph, hws, hh⟩ := hd.between.live
  have hcon : isConnected st = true := by
    unfold client.Client.is_connected at hc
    have := is_connected_spec inst x.connection hph
    rw [hc, WP.spec_ok] at this
    exact this.symm
  obtain ⟨e, hs⟩ : ∃ e, c.session = .connected e := by
    have := handshaking_spec hh
    rw [hcon] at this
    cases hc : c.session <;> rw [hc] at this <;>
      first | exact ⟨_, rfl⟩ | (simp [Tls.Spec.Session.handshaking] at this)
  obtain ⟨b, rest, hb, hrun⟩ : ∃ b rest, rcv = b ++ rest ∧ Tls.Spec.Run cfg h b c := by
    rcases hd.run with ⟨-, -, -, -, b, k1, k2⟩ | ⟨k1, -⟩
    · exact ⟨b, _, k2, k1.run⟩
    · exact ⟨rcv, ByteArray.empty, by simp, k1.run⟩
  rw [hs] at hh
  obtain ⟨cn, rfl, he, hl⟩ := hh
  obtain ⟨r, r1, r2⟩ := hl.read
  obtain ⟨w, w1, w2⟩ := hl.write
  refine ⟨e, hs, run_authentic hrun hs, ⟨b, rest, hb, hrun⟩, ⟨r, w, ws, r1, r2, w1, w2⟩,
    ⟨cn.suite, ?_, he.suite⟩, ⟨cn.group, ?_, he.group⟩, ?_⟩
  · unfold client.Client.cipher_suite connection.Connection.connected
    rw [hph]; simp [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  · unfold client.Client.negotiated_group connection.Connection.connected
    rw [hph]; simp [tls_client.core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  · unfold client.Client.alpn_protocol connection.Connection.connected
    rw [hph]
    have ha := he.alpn
    cases hal : cn.alpn with
    | none => rw [hal] at ha; exact ⟨none, by simp [hal], ha.symm⟩
    | some i =>
      rw [hal] at ha
      obtain ⟨a, k1, k2⟩ := ha
      obtain ⟨hi, k1⟩ := List.getElem?_eq_some_iff.mp k1
      have hidx : Slice.index_usize x.config.alpn i ⦃ s => s = a ⦄ := by
        step as ⟨s, hs⟩
        rw [hs]; exact k1
      obtain ⟨s, k3, rfl⟩ := ok_of_spec hidx
      exact ⟨some s, by simp [hal, k3], k2.symm⟩

/-- Until the client is connected, the caller reads no application data. -/
theorem unconnected_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv)
    (hc : c.session.handshaking = true) : dlv = ByteArray.empty := by
  obtain ⟨sn, -, -, hd⟩ := hx
  have none : ∀ b, Tls.Spec.Run cfg h b c → c.received = ByteArray.empty := by
    intro b hb
    rcases run_received hb with h | ⟨e, he⟩
    · exact h
    · rw [he] at hc; cases hc
  have empty : ∀ {a b : ByteArray}, a ++ b = ByteArray.empty → a = ByteArray.empty := by
    intro a b hab
    have := congrArg ByteArray.size hab
    simp only [ByteArray.size_append, ByteArray.size_empty] at this
    exact ByteArray.size_eq_zero_iff.mp (by omega)
  rcases hd.run with ⟨-, -, -, k1, b, k2, -⟩ | ⟨k1, data, k2, -⟩
  · rw [← k1]; exact none b k2.run
  · exact empty (by rw [← k2]; exact none _ k1.run)

/-- `Client::export`: section 7.5's exporter over `exporter_master_secret`. -/
theorem export_spec (hx : Runs inst vinst Abs cfg h x c rcv dlv) {e : Tls.Spec.Established}
    (hs : c.session = .connected e) (label context out : Slice Std.U8)
    (hl : label.length + 6 ≤ Usize.max) :
    client.Client.export inst vinst x label context out ⦃ r out' => match r with
      | .Ok _ => Tls.Spec.exporter e.suite.hash e.exporter (bs label.val) (bs context.val)
          out.length = some (bs out'.val)
      | .Err err => err = .Config ∧ out' = out ∧
          Tls.Spec.exporter e.suite.hash e.exporter (bs label.val) (bs context.val)
            out.length = none ⦄ := by
  obtain ⟨sn, h1, law, hd⟩ := hx
  obtain ⟨st, ws, hph, hws, hh⟩ := hd.between.live
  rw [hs] at hh
  obtain ⟨cn, rfl, he, hl'⟩ := hh
  unfold client.Client.export connection.Connection.connected
  rw [hph]
  simp only [bind_ok]
  step with hash_spec cn.suite as ⟨ha, hha⟩
  step with exporter_spec law.hmac law.hash ha cn.exporter he.exporterW label context out hl
    as ⟨r, out', hy⟩
  rw [he.exporter, hha, he.suite] at hy
  cases r with
  | Ok u => simp only [WP.spec_ok, uncurry_apply_pair]; exact hy.2
  | Err u => simp only [WP.spec_ok, uncurry_apply_pair]; exact ⟨rfl, hy.1, hy.2⟩

end

end TlsClient.SessionP
