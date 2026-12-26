import TlsClient.Proofs.Io
import TlsClient.Proofs.Steps

/-!
# The server's Finished and the client's flight

`finished` against `Tls.Spec.onFinished`: the client connects only when the server's Finished
verifies, with the application secrets and the exporter secret of section 7.1, and it has sent the
messages that section 4.5 asks for, sealed under its handshake key.
-/

open Aeneas Aeneas.Std Result
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.SuiteP TlsClient.ScheduleP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ChecksP TlsClient.HkdfP

variable {P V H K E D : Type}

/-! ## Installed keys -/

/-- The provider's `record_key` computes the suite's AEAD under the key it was given. -/
structure KeyLaw (inst : provider.Provider P H K E D) (p : P) : Prop where
  key : ∀ cs a (key : Slice Std.U8), suite.CipherSuite.aead cs = ok a →
    key.val.length = (specSuite cs).keyLength →
    inst.record_key p a key ⦃ r => ∀ k, r = .Ok k →
      KeyRep inst.RecordKeyInst (specSuite cs) (bs key.val) k ⦄

/-- `p` protects one direction under the traffic keys that section 7.3 derives from `secret`. -/
def DirRep (inst : provider.Provider P H K E D) (s : Tls.Spec.CipherSuite) (secret : ByteArray)
    (seq : Nat) (p : record.Protection K) : Prop :=
  ∃ k, Tls.Spec.trafficKeys s secret = some k ∧ k.iv.size = s.ivLength ∧
    ProtRep inst.RecordKeyInst s k.key k.iv seq p

theorem protection_spec {inst : provider.Provider P H K E D} {p : P} (law : HmacLaw inst p)
    (klaw : KeyLaw inst p) (cs : suite.CipherSuite) (secret : schedule.Secret) (hw : Wf secret) :
    handshake.protection inst p cs secret ⦃ r => match r with
      | .Ok pr => DirRep inst (specSuite cs) (sec secret) 0 pr
      | .Err e => e = .Provider ∧ ProviderFails inst p ⦄ := by
  unfold handshake.protection
  step with traffic_keys_spec law cs secret hw as ⟨keys, hkl, hkeys⟩
  unfold record.Protection.new
  have hk32 := keyLength_le cs
  obtain ⟨a, ha⟩ : ∃ a, suite.CipherSuite.aead cs = ok a := by cases cs <;> exact ⟨_, rfl⟩
  rw [ha]; simp only [bind_ok]
  step as ⟨s, hs, hsl⟩
  step with self_spec (klaw.key cs a s ha (by rw [← hkl, ← hsl])) as ⟨r, hr, hcall⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.map_err,
      record.Protection.new.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError,
      record.Protection.new.closure.Insts.CoreOpsFunctionFnOnceTupleProviderErrorError.call_once,
      bind_ok]
    question
    exact ⟨by first | trivial | rfl, Or.inl ⟨_, _, _, hcall⟩⟩
  | Ok k =>
    have hr := hr k rfl
    simp only [core.result.Result.map_err, bind_ok]
    question
    refine ⟨_, hkeys, ?_, ?_, rfl, ?_⟩
    · rw [ivLength_eq]; simp
    · have hs : s.val = keys.key.val.take keys.key_len.val := by simpa using hs
      rw [← hs]; exact hr
    · simp

/-- The connection's two directions: what the server protects, under `server`, with sequence
number `rs` next, and what the client protects, under `client`, with `ws` next. -/
structure Live (inst : provider.Provider P H K E D) (s : Tls.Spec.CipherSuite)
    (io : connection.Io P H K E D) (server client : ByteArray) (rs ws : Nat) : Prop where
  cap : io.out.val.length ≤ outCap
  read : ∃ p, io.read = some p ∧ DirRep inst s server rs p
  write : ∃ p, io.write = some p ∧ DirRep inst s client ws p

/-! ## The application secrets -/

/-- The Rust's connected state holds the specification's. -/
structure EstRep (env : handshake.Env P V) (c : handshake.Connected) (e : Tls.Spec.Established) :
    Prop where
  suite : specSuite c.suite = e.suite
  group : specGroup c.group = e.group
  clientW : Wf c.client_app
  client : sec c.client_app = e.clientApp
  serverW : Wf c.server_app
  server : sec c.server_app = e.serverApp
  exporterW : Wf c.exporter
  exporter : sec c.exporter = e.exporter
  alpn : match c.alpn with
    | none => e.alpn = none
    | some i => ∃ a, env.config.alpn.val[i.val]? = some a ∧ e.alpn = some (bs a.val)
  updates : c.key_updates_sent.val = e.keyUpdatesSent

theorem label_c_ap : Label (Array.to_slice (Array.make 12#usize [99#u8, 32#u8, 97#u8, 112#u8, 32#u8,
    116#u8, 114#u8, 97#u8, 102#u8, 102#u8, 105#u8, 99#u8])) "c ap traffic" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem label_s_ap : Label (Array.to_slice (Array.make 12#usize [115#u8, 32#u8, 97#u8, 112#u8, 32#u8,
    116#u8, 114#u8, 97#u8, 102#u8, 102#u8, 105#u8, 99#u8])) "s ap traffic" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

theorem label_exp : Label (Array.to_slice (Array.make 10#usize [101#u8, 120#u8, 112#u8, 32#u8,
    109#u8, 97#u8, 115#u8, 116#u8, 101#u8, 114#u8])) "exp master" :=
  ⟨by decide, by simp [Slice.length, Array.to_slice, Array.make],
    by simp [Slice.length, Array.to_slice, Array.make]⟩

/-- `application_secrets`: section 7.1's master secret and the three secrets that cover
`ClientHello...server Finished`. -/
theorem application_secrets_spec {inst : provider.Provider P H K E D} {env : handshake.Env P V}
    (law : HmacLaw inst env.p) {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw inst env.p Abs) {k : handshake.Keys P H K E D} {n : Tls.Spec.Negotiated}
    (hr : NegRep Abs env k n) :
    handshake.application_secrets inst env.p k ⦃ c => ∃ ms ca sa ex,
      Tls.Spec.masterSecret n.suite.hash n.handshakeSecret = some ms ∧
      Tls.Spec.clientApplicationTrafficSecret0 n.suite.hash ms n.messages = some ca ∧
      Tls.Spec.serverApplicationTrafficSecret0 n.suite.hash ms n.messages = some sa ∧
      Tls.Spec.exporterMasterSecret n.suite.hash ms n.messages = some ex ∧
      c.suite = k.suite ∧
      EstRep env c ⟨n.suite, n.group, ca, sa, ex, n.alpn, 0⟩ ⦄ := by
  unfold handshake.application_secrets
  step with hash_spec k.suite as ⟨alg, halg⟩
  have halg : specHash alg = n.suite.hash := by rw [halg, hr.suite]
  step with current_spec hlaw hr.trans as ⟨d, hdl, hd48, hdb⟩
  step with master_secret_spec law hlaw alg k.handshake_secret hr.hsW as ⟨m, hmw, _, hm⟩
  simp only [lift, bind_ok]
  step with digest_bytes hd48 as ⟨th, hthl, hth⟩
  rw [← hth] at hdb
  step with derive_secret_from_hash_spec law alg m _ th _ label_c_ap hmw (by omega) as ⟨ca, hcw, _, hca⟩
  step with derive_secret_from_hash_spec law alg m _ th _ label_s_ap hmw (by omega) as ⟨sa, hsw, _, hsa⟩
  step with derive_secret_from_hash_spec law alg m _ th _ label_exp hmw (by omega) as ⟨ex, hew, _, hex⟩
  rw [halg, hr.hs] at hm
  rw [halg, hdb] at hca hsa hex
  exact ⟨_, _, _, _, hm, hca, hsa, hex,
    hr.suite, hr.group, hcw, rfl, hsw, rfl, hew, rfl, hr.alpn, rfl⟩

/-! ## The client's flight -/

/-- The records that carry the handshake messages `ms`, one each, from sequence number `seq`. -/
def flight (s : Tls.Spec.CipherSuite) (k : Tls.Spec.TrafficKeys) :
    Nat → List ByteArray → Option ByteArray
  | _, [] => some ByteArray.empty
  | seq, m :: ms => do
    let r ← Tls.Spec.protectRecord s k.key k.iv seq .handshake m 0
    let rs ← flight s k (seq + 1) ms
    pure (r ++ rs)

/-- Appendix E.4's `change_cipher_spec` record, sent at most once. -/
def ccsRecord (sent : Bool) : ByteArray :=
  if sent then ByteArray.empty else Tls.Spec.encodeRecord 20 0x0303 ⟨#[1]⟩

/-- The client's Finished: section 4.5.3's message, in the first octets of a 52-octet buffer. -/
def finishedMessage (verify : ByteArray) : ByteArray :=
  Tls.Spec.u8 20 ++ Tls.Spec.u24 verify.size ++ verify

theorem finished_octets (alg : suite.HashAlg) (v : List Std.U8) (h : v.length = (specHash alg).L)
    (i1 : Std.U8) (hi : suite.HashAlg.len_u8 alg = ok i1) :
    bs ([messages.handshake_type.FINISHED, 0#u8, 0#u8, i1] ++ v) = finishedMessage (bs v) := by
  unfold finishedMessage
  rw [bs_append, bs_size, h]
  congr 1
  cases alg <;> (simp only [suite.HashAlg.len_u8, Result.ok.injEq] at hi; subst hi; decide +kernel)

set_option maxHeartbeats 1000000 in
/-- The end of the client's flight: its Finished under the handshake key, then the application
key. -/
theorem flight_end_spec {inst : provider.Provider P H K E D} {env : handshake.Env P V}
    (law : HmacLaw inst env.p) {Abs : suite.HashAlg → List Std.U8 → H → Prop}
    (hlaw : HashLaw inst env.p Abs) {t : transcript.Transcript H} {Hs : Sha2.Spec.HashFunction}
    {ms : List ByteArray} (ht : TransRep Abs t Hs ms) {alg : suite.HashAlg}
    (halg : specHash alg = Hs) {base : schedule.Secret} (hbw : Wf base) {i : Std.Usize}
    (hi : i.val = Hs.L) {s : Tls.Spec.CipherSuite} {key iv : ByteArray} {seq : Nat}
    (io : connection.Io P H K E D) {w : record.Protection K}
    (hcap : io.out.val.length ≤ outCap) (hwr : io.write = some w)
    (hp : ProtRep inst.RecordKeyInst s key iv seq w) (hiv : iv.size = s.ivLength)
    (hseq : seq ≤ Tls.Spec.maxSequenceNumber) (val2 : record.Protection K)
    (connected : handshake.Connected) :
    (do
      let h1 ← transcript.Transcript.current inst.TranscriptHashInst t
      let s3 ← transcript.Digest.as_bytes h1
      let verify_data ← schedule.verify_data_from_hash inst env.p alg base s3
      let fin := Array.repeat 52#usize 0#u8
      let fin1 ← Array.update fin 0#usize messages.handshake_type.FINISHED
      let i1 ← suite.HashAlg.len_u8 alg
      let fin2 ← Array.update fin1 3#usize i1
      let i2 ← 4#usize + i
      let (s4, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) fin2
          { start := 4#usize, «end» := i2 }
      let s5 ← schedule.Secret.as_bytes verify_data
      let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
      let fin3 := index_mut_back s6
      let i3 ← 4#usize + i
      let s7 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) fin3
          { «end» := i3 }
      let (r4, io3) ← connection.Io.send_handshake inst io s7
      let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf4 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let io4 ← connection.Io.install_write inst io3 val2
        ok (core.result.Result.Ok (handshake.State.Connected connected), io4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
        ok (r5, io3)) ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ match x.1 with
      | .Ok st => st = .Connected connected ∧ x.2.read = io.read ∧ x.2.write = some val2 ∧
          ∃ vd r, Tls.Spec.verifyData Hs (sec base) ms = some vd ∧
            Tls.Spec.protectRecord s key iv seq .handshake (finishedMessage vd) 0 = some r ∧
            bs x.2.out.val = bs io.out.val ++ r
      | .Err e => x.2.out = io.out ∧ Keyed inst x.2 ∧
          ((e = .BufferFull ∧ outCap < io.out.val.length + 74) ∨
          (e = .Provider ∧ ∃ c : ByteArray, c.size ≤ 2 ^ 14 ∧
            Tls.Spec.protectRecord s key iv seq .handshake c 0 = none)) ⦄ := by
  have hL : Hs.L ≤ 48 := by rw [← halg]; exact (specHash_L alg).1
  step with current_spec hlaw ht as ⟨d, hdl, hd48, hdb⟩
  step with digest_bytes hd48 as ⟨th, hthl, hth⟩
  rw [← hth] at hdb
  step with verify_data_from_hash_spec law alg base hbw th (by omega) as ⟨vd, hvw, hvl, hvd⟩
  rw [halg] at hvd hvl
  rw [hdb] at hvd
  step as ⟨fin1, hf1⟩
  obtain ⟨i1, hi1⟩ : ∃ i1, suite.HashAlg.len_u8 alg = ok i1 := by cases alg <;> exact ⟨_, rfl⟩
  rw [hi1]; simp only [bind_ok]
  step as ⟨fin2, hf2⟩
  have hf2 : fin2.val = [messages.handshake_type.FINISHED, 0#u8, 0#u8, i1] ++
      List.replicate i.val 0#u8 ++ List.replicate (48 - i.val) 0#u8 := by
    rw [hf2, hf1, List.append_assoc, ← List.replicate_add, show i.val + (48 - i.val) = 48 from by
      omega]
    rfl
  step as ⟨i2, hi2⟩
  step as ⟨s4, back, hs4, hs4l, hback⟩
  step with as_bytes_spec vd hvw as ⟨s5, hs5, hs5l⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s4 s5
    (by rw [hs4l, hs5l, hvl, hi2, hi]; simp) as ⟨s6, hs6⟩
  have hvd' : s5.val.length = i.val := by rw [hi, ← hvl, ← hs5l]
  have hf3 : (back s6).val = [messages.handshake_type.FINISHED, 0#u8, 0#u8, i1] ++ s5.val ++
      List.replicate (48 - i.val) 0#u8 := by
    rw [hback, hf2, hs6]
    exact setSlice_mid _ _ _ _ _ (by simp) (by simp [hvd'])
  step as ⟨i3, hi3⟩
  step as ⟨s7, hs7, hs7l⟩
  have hs7 : s7.val = [messages.handshake_type.FINISHED, 0#u8, 0#u8, i1] ++ s5.val := by
    rw [hs7, show (Array.to_slice (back s6)).val = (back s6).val from by simp [Array.to_slice],
      hf3, show i3.val = ([messages.handshake_type.FINISHED, 0#u8, 0#u8, i1] ++
      s5.val).length from by simp [hi3, hvd']; omega]
    simp [List.slice]
  have hmsg : bs s7.val = finishedMessage (sec vd) := by
    rw [hs7, finished_octets alg s5.val (by rw [hvd', hi, halg]) i1 hi1, sec_as_bytes vd s5 hs5]
  step with send_handshake_spec io hcap hwr hp hiv hseq s7 (by rw [hs7]; simp)
    (by rw [hs7]; simp; omega) as ⟨r, io', q1, q2, q3, q4⟩
  cases r with
  | Err e =>
    question
    have hm52 : s7.val.length ≤ 52 := by rw [hs7]; simp; omega
    refine ⟨q1, q4.1, q4.2.1, q4.2.2.imp (fun h => ⟨h.1, by omega⟩) (fun h => ⟨h.1, bs s7.val, ?_, h.2⟩)⟩
    rw [bs_size]; omega
  | Ok u =>
    obtain ⟨r, hr, hb, -⟩ := q4
    question
    simp only [connection.Io.install_write, bind_ok, WP.spec_ok]
    rw [hmsg] at hr
    exact ⟨q1, trivial, q2, trivial, _, r, hvd, hr, hb⟩

theorem ccs_spec (inst : provider.Provider P H K E D) (io : connection.Io P H K E D)
    (h : io.out.val.length ≤ outCap) :
    connection.Io.send_change_cipher_spec inst io ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.write = io.write ∧ match x.1 with
      | .Ok _ => bs x.2.out.val = bs io.out.val ++ ccsRecord io.ccs_sent
      | .Err e => e = .BufferFull ∧ x.2.out = io.out ∧ outCap < io.out.val.length + 6 ⦄ := by
  unfold connection.Io.send_change_cipher_spec
  cases hs : io.ccs_sent with
  | true =>
    simp only [ite_true, WP.spec_ok]
    exact ⟨h, trivial, trivial, by simp [ccsRecord]⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, lift, bind_ok]
    apply WP.spec_mono (plaintext_record_spec inst { io with ccs_sent := true } h .ChangeCipherSpec
      messages.TLS12 _ (by simp [Array.to_slice, Array.make]))
    rintro ⟨r, io'⟩ ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, q3, ?_⟩
    cases r with
    | Err e => exact ⟨q5.1, by rw [q5.2.1], by simpa using q5.2.2⟩
    | Ok u =>
      rw [show bs io'.out.val = _ from q5]
      rw [show messages.TLS12.val = 0x0303 from by simp [messages.TLS12]]
      rfl

theorem checkFinished_some {H : Sha2.Spec.HashFunction} {b th r vd : ByteArray}
    (h : Tls.Spec.verifyDataFromHash H b th = some vd) :
    Tls.Spec.checkFinished H b th r = Tls.Spec.ensure (Tls.Spec.bytesEq vd r) .decryptError := by
  unfold Tls.Spec.checkFinished; rw [h]

theorem except_bind {α β ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem onFinished_refused (n : Tls.Spec.Negotiated) (m received exp : ByteArray)
    (he : Tls.Spec.verifyDataFromHash n.suite.hash n.serverHs
      (Tls.Spec.transcriptHash n.suite.hash n.messages) = some exp)
    (hb : Tls.Spec.bytesEq exp received = false) :
    Tls.Spec.onFinished n m received = .error .decryptError := by
  unfold Tls.Spec.onFinished
  simp only [checkFinished_some he, hb]
  rfl

/-- `onFinished` when the Finished verifies and the key schedule computes, which it does for every
hash of a suite. -/
theorem onFinished_ok (n : Tls.Spec.Negotiated) (m received exp ms ca sa ex vd : ByteArray)
    (he : Tls.Spec.verifyDataFromHash n.suite.hash n.serverHs
      (Tls.Spec.transcriptHash n.suite.hash n.messages) = some exp)
    (hb : Tls.Spec.bytesEq exp received = true)
    (h1 : Tls.Spec.masterSecret n.suite.hash n.handshakeSecret = some ms)
    (h2 : Tls.Spec.clientApplicationTrafficSecret0 n.suite.hash ms (n.messages ++ [m]) = some ca)
    (h3 : Tls.Spec.serverApplicationTrafficSecret0 n.suite.hash ms (n.messages ++ [m]) = some sa)
    (h4 : Tls.Spec.exporterMasterSecret n.suite.hash ms (n.messages ++ [m]) = some ex)
    (h5 : Tls.Spec.verifyData n.suite.hash n.clientHs (n.messages ++ [m] ++
      if n.certificateRequested then [Tls.Spec.emptyCertificate] else []) = some vd) :
    Tls.Spec.onFinished n m received =
      .ok (⟨n.suite, n.group, ca, sa, ex, n.alpn, 0⟩,
        (if n.certificateRequested then [Tls.Spec.emptyCertificate] else []) ++
          [finishedMessage vd]) := by
  unfold Tls.Spec.onFinished
  simp only [checkFinished_some he, hb, h1, h5, Tls.Spec.computed, Tls.Spec.ensure, ite_true,
    except_bind, h2, h3, h4]
  rfl

theorem empty_certificate : bs (Array.to_slice handshake.EMPTY_CERTIFICATE).val =
    Tls.Spec.emptyCertificate := by
  simp only [handshake.EMPTY_CERTIFICATE]; decide +kernel

/-- A flight's end that fails: no room for the Finished, or the specification's protection of
it under the client's handshake keys fails. -/
theorem flight_why {inst : provider.Provider P H K E D} {vinst : verify.Authenticator V P H K E D}
    {env : handshake.Env P V}
    {n : Tls.Spec.Negotiated} {k : Tls.Spec.TrafficKeys}
    (hhk : Tls.Spec.trafficKeys n.suite n.clientHs = some k) {msg : ByteArray}
    (ht : msg[0]!.toNat = 20) {seq : Nat} (hseq : seq ≤ Tls.Spec.maxSequenceNumber)
    {io : connection.Io P H K E D} {e : error.Error}
    {io0 : connection.Io P H K E D}
    (h : io.out = io0.out ∧ Keyed inst io ∧ ((e = .BufferFull ∧ outCap < io0.out.val.length + 74) ∨
      (e = .Provider ∧ ∃ c : ByteArray, c.size ≤ 2 ^ 14 ∧
        Tls.Spec.protectRecord n.suite k.key k.iv seq .handshake c 0 = none))) :
    MsgWhy inst vinst env io.out.val.length (.waitFinished n) msg e ∧ Keyed inst io := by
  obtain ⟨ho, hk, h⟩ := h
  refine ⟨?_, hk⟩
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, c, hc, hn⟩
  · exact .full (by rw [ho]; exact hf) (.finished ⟨n, rfl⟩ ht)
  · exact .unsealed rfl hhk hseq hc hn

set_option maxHeartbeats 2000000 in
/-- `finished`: section 4.5.3 in `WAIT_FINISHED`, and the client's flight. -/
theorem finished_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V}
    (law : HmacLaw inst env.p) (klaw : KeyLaw inst env.p)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    {k : handshake.Keys P H K E D} {n : Tls.Spec.Negotiated} (hr : NegRep Abs env k n)
    {io : connection.Io P H K E D} {rs : Nat} (hl : Live inst n.suite io n.serverHs n.clientHs rs 0)
    (hfew : n.messages.length ≤ 14) (msg : Slice Std.U8) (hw : Whole msg.val) (ht : (bs msg.val)[0]!.toNat = 20) :
    handshake.finished inst vinst k env io msg ⦃ x => x.2.out.val.length ≤ outCap ∧
      StepsIoW (fun e i => MsgWhy inst vinst env i.out.val.length (.waitFinished n) (bs msg.val) e ∧
          Keyed inst i) (fun st (y : Tls.Spec.Established × List ByteArray) =>
          ∃ c, st = .Connected c ∧ EstRep env c y.1 ∧
            Live inst y.1.suite x.2 y.1.serverApp y.1.clientApp 0 0 ∧
            ∃ hk sealed, Tls.Spec.trafficKeys n.suite n.clientHs = some hk ∧
              flight n.suite hk 0 y.2 = some sealed ∧
              bs x.2.out.val = bs io.out.val ++ ccsRecord io.ccs_sent ++ sealed)
        ((Tls.Spec.decoded (Tls.Spec.decodeMessage 20 (Tls.Spec.decodeFinishedBody n.suite.hash.L)
          (bs msg.val))).bind fun f => Tls.Spec.onFinished n (bs msg.val) f) io x ⦄ := by
  have hkey : Keyed inst io := by
    obtain ⟨w, hwr, k, _, hiv, hp⟩ := hl.write
    exact keyed_some hwr hiv hp
  rw [decode_whole 20 _ msg.val hw ht]
  unfold handshake.finished
  step with hash_spec k.suite as ⟨alg, halg⟩
  have halg : specHash alg = n.suite.hash := by rw [halg, hr.suite]
  step with body_spec msg hw as ⟨s, hs⟩
  rw [← hs]
  step with SuiteP.len_spec alg as ⟨i, hi⟩
  rw [halg] at hi
  step with decode_finished_spec s i as ⟨r, hd⟩
  rw [hi] at hd
  cases r with
  | Err e =>
    question
    have := steps_decodeW (W := MsgWhy inst vinst env io.out.val.length (.waitFinished n)
      (bs msg.val)) (r := fun (_ : handshake.State P H K E D) (_ : Tls.Spec.Established × List ByteArray) => True)
      (fun f => Tls.Spec.onFinished n (bs msg.val) f) hd (fun h _ => h.elim)
    exact ⟨hl.cap, Or.imp (⟨·, rfl⟩) (⟨·, hkey⟩) this⟩
  | Ok received =>
  obtain ⟨rcv, hrun, hrcv⟩ := hd
  question
  rw [hrun, decoded_ok]
  step with current_spec hlaw hr.trans as ⟨d, hdl, hd48, hdb⟩
  step with digest_bytes hd48 as ⟨th, hthl, hth⟩
  rw [← hth] at hdb
  step with verify_data_from_hash_spec law alg k.server_hs hr.serverW th (by omega) as ⟨exp, hew, hel, hexp⟩
  rw [halg, hdb, hr.server] at hexp
  step with as_bytes_spec exp hew as ⟨s2, hs2, _⟩
  step with ct_equal_spec s2 received as ⟨b, hb⟩
  have hb : b = Tls.Spec.bytesEq (sec exp) rcv := by
    rw [hb, ← hrcv, ← sec_as_bytes exp s2 hs2, bytesEq_bs]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨hl.cap, Or.inl ⟨⟨_, onFinished_refused n _ _ _ hexp hb.symm, rfl⟩, rfl⟩⟩
  | true =>
  simp only [ite_true]
  step with update_spec hlaw hr.trans msg (Or.inl hr.two) hw.short (by omega) as ⟨t, hta, htr⟩
  have hr' : NegRep Abs env ({ k with transcript := t } : handshake.Keys P H K E D)
      { n with messages := n.messages ++ [bs msg.val] } :=
    { hr with trans := htr, two := by simp; have := hr.two; omega }
  step with application_secrets_spec law hlaw hr' as ⟨c, ms, ca, sa, ex, h1, h2, h3, h4, hcs, hc⟩
  step with protection_spec law klaw k.suite c.server_app hc.serverW as ⟨r1, hr1⟩
  cases r1 with
  | Err e =>
    question
    exact ⟨hl.cap, Or.inr ⟨by rw [hr1.1]; exact .provider hr1.2, hkey⟩⟩
  | Ok pr =>
  question
  step with protection_spec law klaw k.suite c.client_app hc.clientW as ⟨r2, hr2⟩
  cases r2 with
  | Err e =>
    question
    exact ⟨hl.cap, Or.inr ⟨by rw [hr2.1]; exact .provider hr2.2, hkey⟩⟩
  | Ok pw =>
  question
  rw [hr.suite, hc.server] at hr1
  rw [hr.suite, hc.client] at hr2
  simp only [connection.Io.install_read, bind_ok]
  step with ccs_spec inst { io with read := some pr } hl.cap as ⟨r3, io2, a1, a2, a3, a4⟩
  cases r3 with
  | Err e =>
    question
    obtain ⟨a4, a5, a6⟩ := a4
    refine ⟨a1, Or.inr ⟨?_, hkey.of_write a3⟩⟩
    rw [a4]
    exact .full (n := 74) (by rw [a5]; omega) (.finished ⟨n, rfl⟩ ht)
  | Ok u =>
  question
  obtain ⟨w, hwr, hk, hhk, hiv, hp⟩ := hl.write
  have hwr2 : io2.write = some w := a3.trans hwr
  have hb2 : bs io2.out.val = bs io.out.val ++ ccsRecord io.ccs_sent := a4
  cases hcr : k.certificate_requested with
  | false =>
    have hnr : n.certificateRequested = false := by rw [← hr.requested, hcr]
    simp only [Bool.false_eq_true, ite_false]
    apply WP.spec_mono (flight_end_spec law hlaw htr halg hr.clientW hi io2 a1 hwr2 hp hiv
      (by simp [Tls.Spec.maxSequenceNumber]) pw c)
    rintro ⟨res, io'⟩ ⟨b1, b2⟩
    refine ⟨b1, ?_⟩
    cases res with
    | Err e => exact Or.inr (flight_why (seq := 0) hhk ht (by simp [Tls.Spec.maxSequenceNumber]) (by exact b2))
    | Ok st =>
      obtain ⟨b2, b3, b4, vd, rec, b5, b6, b7⟩ := b2
      rw [hr.client] at b5
      refine ⟨_, onFinished_ok n _ _ _ _ _ _ _ vd hexp hb.symm h1 h2 h3 h4 (by rw [hnr]; simpa using b5),
        c, b2, hc, ⟨b1, ⟨pr, b3.trans a2, hr1⟩, ⟨pw, b4, hr2⟩⟩, hk, rec, hhk, ?_, ?_⟩
      · rw [hnr]
        simp [flight, b6]
      · rw [b7, hb2]
  | true =>
    have hnr : n.certificateRequested = true := by rw [← hr.requested, hcr]
    simp only [ite_true, lift, bind_ok]
    step with update_spec hlaw htr (Array.to_slice handshake.EMPTY_CERTIFICATE)
      (Or.inl hr'.two) (by simp [Array.to_slice]) (by simp; omega) as ⟨t1, ht1a, ht1⟩
    rw [empty_certificate] at ht1
    step with send_handshake_spec io2 a1 hwr2 hp hiv (by simp [Tls.Spec.maxSequenceNumber])
      (Array.to_slice handshake.EMPTY_CERTIFICATE) (by simp [Array.to_slice])
      (by simp [Array.to_slice]) as ⟨r4, io3, c1, c2, c3, c4⟩
    cases r4 with
    | Err e =>
      question
      refine ⟨c1, Or.inr ⟨?_, c4.2.1⟩⟩
      rw [c4.1]
      rcases c4.2.2 with ⟨rfl, hf⟩ | ⟨rfl, hn⟩
      · exact .full (n := 74) (by simp [Array.to_slice] at hf; omega) (.finished ⟨n, rfl⟩ ht)
      · exact .unsealed (suite := n.suite) rfl hhk (by simp [Tls.Spec.maxSequenceNumber])
          (by simp [Array.to_slice]) hn
    | Ok u =>
    obtain ⟨rc, d1, d2, w', d3, d4⟩ := c4
    rw [empty_certificate] at d1
    question
    apply WP.spec_mono (flight_end_spec law hlaw ht1 halg hr.clientW hi io3 c1 d3 d4 hiv
      (by simp [Tls.Spec.maxSequenceNumber]) pw c)
    rintro ⟨res, io'⟩ ⟨b1, b2⟩
    refine ⟨b1, ?_⟩
    cases res with
    | Err e => exact Or.inr (flight_why (seq := 0 + 1) hhk ht (by simp [Tls.Spec.maxSequenceNumber]) (by exact b2))
    | Ok st =>
      obtain ⟨b2, b3, b4, vd, rec, b5, b6, b7⟩ := b2
      rw [hr.client] at b5
      refine ⟨_, onFinished_ok n _ _ _ _ _ _ _ vd hexp hb.symm h1 h2 h3 h4 (by rw [hnr]; simpa using b5),
        c, b2, hc, ⟨b1, ⟨pr, (b3.trans c2).trans a2, hr1⟩, ⟨pw, b4, hr2⟩⟩, hk, rc ++ rec, hhk, ?_, ?_⟩
      · rw [hnr]
        simp [flight, b6, d1]
      · rw [b7, d2, hb2, ByteArray.append_assoc]

end TlsClient.SessionP
