import TlsClient.Proofs.HelloOut

/-!
# HelloRetryRequest (RFC 9846 sections 4.2.2, 4.2.4 and 4.1)

`hello_retry_request` is `Tls.Spec.onHelloRetryRequest`: the second ClientHello is the first with
the selected group's share and the request's cookie, and the transcript starts from section 4.1's
`message_hash`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open tls_client

namespace TlsClient.SessionP

open TlsClient.CodecP TlsClient.RecordP TlsClient.MessageP TlsClient.ChecksP TlsClient.SuiteP
  TlsClient.ProtectP TlsClient.AgreeP TlsClient.ScheduleP TlsClient.EncodeP

variable {P V H K E D : Type}

/-! ## A handshake message in plaintext records -/

/-- Section 5.1: the records that carry `msg`, each with a fragment of 1 to 2^14 octets ("Zero-length
fragments of Handshake types are not permitted"). -/
def PlainRecords (version : Nat) (msg out : ByteArray) : Prop :=
  ∃ frags : List ByteArray, Tls.Spec.concatAll frags = msg ∧
    (∀ f ∈ frags, 1 ≤ f.size ∧ f.size ≤ 2 ^ 14) ∧
    out = Tls.Spec.concatAll (frags.map (Tls.Spec.encodeRecord 22 version))

theorem fragment_end_at (at_ len : Std.Usize) (h : at_.val < len.val) :
    connection.fragment_end at_ len ⦃ e => at_.val < e.val ∧ e.val ≤ len.val ∧
      e.val ≤ at_.val + 2 ^ 14 ⦄ := by
  unfold connection.fragment_end
  step as ⟨i, hi⟩
  step with max_plaintext_spec as ⟨m, hm⟩
  have e14 : (2 : Nat) ^ 14 = 16384 := by norm_num
  split
  · step as ⟨e, he⟩
    scalar_tac
  · rw [WP.spec_ok]; scalar_tac

theorem send_plaintext_spec (inst : provider.Provider P H K E D) (io : connection.Io P H K E D)
    (h : io.out.val.length ≤ outCap) (msg : Slice Std.U8) (version : Std.U16) :
    connection.Io.send_plaintext_handshake inst io msg version ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.write = io.write ∧
      x.2.ccs_sent = io.ccs_sent ∧ match x.1 with
      | .Ok _ => ∃ r, PlainRecords version.val (bs msg.val) r ∧
          bs x.2.out.val = bs io.out.val ++ r
      | .Err e => e = .BufferFull ∧ outCap < x.2.out.val.length + 2 ^ 14 + 5 ⦄ := by
  unfold connection.Io.send_plaintext_handshake connection.Io.send_plaintext_handshake_loop
  apply loop.spec_decr_nat
    (fun x : connection.Io P H K E D × Std.Usize × core.result.Result Unit error.Error =>
      msg.val.length - x.2.1.val)
    (fun x => x.1.out.val.length ≤ outCap ∧ x.1.read = io.read ∧ x.1.write = io.write ∧
      x.1.ccs_sent = io.ccs_sent ∧ x.2.1.val ≤ msg.val.length ∧ match x.2.2 with
      | .Ok _ => ∃ r, PlainRecords version.val (bs (msg.val.take x.2.1.val)) r ∧
          bs x.1.out.val = bs io.out.val ++ r
      | .Err e => e = .BufferFull ∧ outCap < x.1.out.val.length + 2 ^ 14 + 5)
  · rintro ⟨io1, at_, res⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6 ⊢
    unfold connection.Io.send_plaintext_handshake_loop.body
    cases res with
    | Err e =>
      simp only [core.result.Result.is_ok, bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨h1, h2, h3, h4, h6⟩
    | Ok u =>
      simp only [core.result.Result.is_ok, bind_ok, ite_true]
      have hl : (Slice.len msg).val = msg.val.length := by rw [Slice.len_val]
      by_cases hlt : at_ < Slice.len msg
      swap
      · rw [ite_of_neg hlt, WP.spec_ok]
        have : at_.val = msg.val.length := by scalar_tac
        rw [this, List.take_length] at h6
        exact ⟨h1, h2, h3, h4, h6⟩
      rw [ite_of_pos hlt]
      have hlt' : at_.val < (Slice.len msg).val := hlt
      step with fragment_end_at at_ (Slice.len msg) hlt' as ⟨e, he1, he2, he3⟩
      step as ⟨s, hs, hsl⟩
      have hs : s.val = (msg.val.drop at_.val).take (e.val - at_.val) := by
        rw [hs]; simp [List.slice]
      have hsl : s.val.length = e.val - at_.val := hsl
      step with plaintext_record_spec inst io1 h1 .Handshake version s (by omega) as ⟨r, io2, q1, q2, q3, q4, q5⟩
      refine ⟨q1, q2.trans h2, q3.trans h3, q4.trans h4, by omega, ?_, by omega⟩
      cases r with
      | Err e =>
        obtain ⟨q5, q6, q7⟩ := q5
        refine ⟨q5, ?_⟩
        rw [q6]; omega
      | Ok u =>
        obtain ⟨r, ⟨frags, f1, f2, f3⟩, hr⟩ := h6
        refine ⟨_, ⟨frags ++ [bs s.val], ?_, ?_, rfl⟩, ?_⟩
        · rw [concatAll_append, f1]
          simp only [Tls.Spec.concatAll, ByteArray.append_empty, List.foldl]
          rw [show e.val = at_.val + (e.val - at_.val) by omega, List.take_add, bs_append, hs]
          simp
        · intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact f2 f hf
          · obtain rfl : f = bs s.val := (by simpa using hf)
            rw [bs_size]; omega
        · rw [q5, hr, f3, List.map_append, concatAll_append, ByteArray.append_assoc]
          simp [Tls.Spec.concatAll, specCT, Tls.Spec.ContentType.code]
  · refine ⟨h, rfl, rfl, rfl, by simp, ByteArray.empty, ⟨[], ?_, by simp, rfl⟩, by simp⟩
    simp [Tls.Spec.concatAll]

/-! ## The transcript -/

/-- The 24-bit length field bounds an encoded ClientHello. -/
theorem encoded_short {h : Tls.Spec.ClientHello} {l : List Std.U8}
    (hx : Tls.Spec.encodeClientHello h = .ok (bs l)) : l.length ≤ 2 ^ 32 := by
  unfold Tls.Spec.encodeClientHello Tls.Spec.encodeHandshake Tls.Spec.Encoder.uint at hx
  obtain ⟨b, -, hx⟩ := except_inv hx
  obtain ⟨t, ht, hx⟩ := except_inv hx
  obtain ⟨n, hn, hx⟩ := except_inv hx
  split at ht
  · cases ht
    split at hn
    · rename_i hb
      cases hn
      have hs := congrArg ByteArray.size (Except.ok.inj hx)
      have e : ∀ w x, (Tls.Spec.uintBytes w x).size = w := fun w x => by
        simp [Tls.Spec.uintBytes, ByteArray.size]
      simp only [ByteArray.size_append, bs_size, e] at hs
      omega
    · cases hn
  · cases ht

theorem after_retry_spec {inst : provider.Provider P H K E D} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (law : HashLaw inst p Abs)
    (alg : suite.HashAlg) (ch msg : Slice Std.U8)
    (hm : Tls.Spec.isHelloRetryRequest (bs msg.val) = true) (hc : ch.val.length ≤ 2 ^ 32)
    (hs : msg.val.length ≤ 2 ^ 32) :
    transcript.after_retry inst p alg ch msg ⦃ t =>
      TransRep Abs t (specHash alg) [bs ch.val, bs msg.val] ⦄ := by
  unfold transcript.after_retry
  step with start_spec law alg ch hc as ⟨t, ha, ht⟩
  step with current_spec law ht as ⟨d, hd1, hd2, hd3⟩
  step with law.new alg as ⟨h0, hh0⟩
  have hlen : suite.HashAlg.len_u8 alg ⦃ i => i.val = (specHash alg).L ⦄ := by
    cases alg <;> simp [suite.HashAlg.len_u8, specHash] <;> rfl
  step with hlen as ⟨i, hi⟩
  simp only [lift, bind_ok]
  step with law.update alg [] h0 _ hh0 as ⟨h1, hh1⟩
  step with digest_bytes hd2 as ⟨s, hs1, hs2⟩
  step with law.update alg _ h1 s hh1 as ⟨h2, hh2⟩
  step with law.update alg _ h2 msg hh2 as ⟨h3, hh3⟩
  refine ⟨rfl, _, hh3, by
    simp only [List.length_append, List.length_cons, List.length_nil, hs2, List.length_take]
    simp [Array.make, Array.to_slice]; omega, ?_⟩
  simp only [Tls.Spec.transcriptMessages, hm, ite_true]
  rw [bs_append, bs_append, hs2, hd3]
  simp only [Tls.Spec.concatAll, List.foldl, Tls.Spec.messageHash]
  have hhead : Tls.Spec.u8 Tls.Spec.messageHashType ++ Tls.Spec.u24 (specHash alg).L =
      bs [transcript.MESSAGE_HASH, 0#u8, 0#u8, i] := by
    cases alg <;> simp only [suite.HashAlg.len_u8, WP.spec_ok] at hlen
    · obtain rfl : i = 32#u8 := UScalar.val_eq_imp _ _ (by rw [hi]; rfl)
      simp only [transcript.MESSAGE_HASH]; decide +kernel
    · obtain rfl : i = 48#u8 := UScalar.val_eq_imp _ _ (by rw [hi]; rfl)
      simp only [transcript.MESSAGE_HASH]; decide +kernel
  rw [hhead]
  simp [Array.make, Array.to_slice, Tls.Spec.transcriptHash, Tls.Spec.transcriptMessages,
    Tls.Spec.concatAll]

/-! ## The second ClientHello -/

/-- Section 4.2.2: the second ClientHello is the first with the share and the cookie changed. -/
theorem retry_hello (env : handshake.Env P V) (o : handshake.OfferData)
    (es : List Tls.Spec.KeyShareEntry) (r : Tls.Spec.RetryRequest)
    (share : Option Tls.Spec.KeyShareEntry) :
    Tls.Spec.retryHello (builtHello env o es none) r share =
      builtHello env o (match share with | none => es | some e => [e]) r.cookie := by
  unfold Tls.Spec.retryHello builtHello
  cases dnsOf env.server <;> cases share <;> cases r.cookie <;>
    by_cases ha : env.config.alpn.val = [] <;> simp only [ha, ite_true, ite_false] <;> rfl

theorem vector_size {floor ceiling : Nat} {c c' : Tls.Spec.Cursor} {b : ByteArray}
    (h : StateT.run (Tls.Spec.Decoder.vector floor ceiling) c = .ok (b, c')) :
    floor ≤ b.size ∧ b.size ≤ ceiling := by
  rw [vector_run] at h
  split at h
  · rename_i len c1 _
    by_cases h1 : floor ≤ len
    · rw [ite_of_pos h1] at h
      by_cases h2 : len ≤ ceiling
      · rw [ite_of_pos h2, take_run] at h
        split at h
        · cases h; simp only [ByteArray.size_extract]; omega
        · cases h
      · rw [ite_of_neg h2] at h; cases h
    · rw [ite_of_neg h1] at h; cases h
  · cases h

/-- Section 4.3.2's floor and ceiling on a decoded cookie. -/
theorem cookie_size {k : Tls.Spec.MessageKind} {e : messages.Extensions}
    {vs : List Tls.Spec.ExtensionValue} (h : Holds k e vs) {c : ByteArray}
    (hf : Tls.Spec.findExtension 44 vs = some (.cookie c)) : 1 ≤ c.size ∧ c.size < 65536 := by
  have hm := List.mem_of_find?_eq_some hf
  obtain ⟨i, hi, hv⟩ := List.getElem_of_mem hm
  obtain ⟨x, -, -, -, hrun⟩ := h.item i hi
  rw [hv, show (Tls.Spec.ExtensionValue.cookie c).type = 44 from rfl, data_cookie, decoder_run,
    run_map] at hrun
  cases hrv : StateT.run (Tls.Spec.Decoder.vector 1 65535)
      (⟨bodyOf e.block x, 0⟩ : Tls.Spec.Cursor) with
  | error e => rw [hrv] at hrun; simp at hrun
  | ok a =>
    obtain ⟨a, c'⟩ := a
    rw [hrv] at hrun
    have hac : a = c := by
      simp only at hrun
      split at hrun
      · simpa using hrun
      · cases hrun
    subst hac
    have := vector_size hrv
    omega

/-! ## The state -/

/-- The first ClientHello `ch` holds the shares at `sa`, and `h`'s hello is the one the offer
builds. -/
abbrev FirstShares (env : handshake.Env P V) (w : handshake.WaitServerHello P H K E D)
    (h : Tls.Spec.Hello) (ch : alloc.vec.Vec Std.U8) (sa : Option Std.Usize) : Prop :=
  ∃ (at_ : Std.Usize) (pubs : List ByteArray),
    sa = some at_ ∧ pubs.length = w.offer.n_shares.val ∧ (∀ p ∈ pubs, 1 ≤ p.size) ∧
    h.hello = builtHello env w.offer (entriesOf w.offer pubs) none ∧ h.cookieAt = none ∧
    SharesIn (alloc.vec.Vec.deref ch).val at_.val pubs

/-- What a first ClientHello holds: `FirstShares`, and for the client that offers TLS 1.2 too
(`dual`), whose ClientHello the TLS 1.3 state doesn't encode, possibly no place for the shares. -/
@[reducible] def FirstRep : Bool → handshake.Env P V → handshake.WaitServerHello P H K E D →
    Tls.Spec.Hello → alloc.vec.Vec Std.U8 → Option Std.Usize → Prop
  | false, env, w, h, ch, sa => FirstShares env w h ch sa
  | true, env, w, h, ch, sa => sa = none ∨ FirstShares env w h ch sa

/-- A client in `WAIT_SH` holds the specification's; `dual` is `FirstRep`'s. -/
structure HelloRepG (dual : Bool) (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (w : handshake.WaitServerHello P H K E D) (h : Tls.Spec.Hello) : Prop where
  bounds : OfferOk w.offer
  offer : OfferRep w.offer h
  shares : SharesRep inst w.shares h.keys
  prior : PriorRep Abs w.prior h
  first : ∀ ch sa, w.prior = .First ch sa → FirstRep dual env w h ch sa

/-- A client in `WAIT_SH` holds the specification's. -/
abbrev HelloRep (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (w : handshake.WaitServerHello P H K E D) (h : Tls.Spec.Hello) : Prop :=
  HelloRepG false inst Abs env w h

/-- A dual client's `WAIT_SH` whose first ClientHello has its shares' place is the TLS 1.3
client's. -/
theorem HelloRepG.committed {dual : Bool} {inst : provider.Provider P H K E D}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} {env : handshake.Env P V}
    {w : handshake.WaitServerHello P H K E D} {h : Tls.Spec.Hello}
    (hr : HelloRepG dual inst Abs env w h)
    (hs : ∀ ch sa, w.prior = .First ch sa → FirstShares env w h ch sa) :
    HelloRep inst Abs env w h :=
  ⟨hr.bounds, hr.offer, hr.shares, hr.prior, hs⟩

/-- Sending the second ClientHello: the transcript takes it, and the output gets the
change_cipher_spec and the message's records. -/
theorem retry_tail_spec {inst : provider.Provider P H K E D} {p : P}
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst p Abs)
    (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap)
    {t : transcript.Transcript H} {Hs : Sha2.Spec.HashFunction} {ms : List ByteArray}
    (ht : TransRep Abs t Hs ms) (hms : 2 ≤ ms.length ∧ ms.length ≤ 3)
    (ch2 : alloc.vec.Vec Std.U8) (hc2 : ch2.val.length ≤ 2 ^ 32)
    (mk : transcript.Transcript H → handshake.State P H K E D) :
    (do
      let running1 ← transcript.Transcript.update inst.TranscriptHashInst t
        (alloc.vec.Vec.deref ch2)
      let (r2, io1) ← connection.Io.send_change_cipher_spec inst io
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r3, io2) ← connection.Io.send_plaintext_handshake inst io1
          (alloc.vec.Vec.deref ch2) messages.TLS12
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok (mk running1), io2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
          ok (r4, io2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (handshake.State P H K E D) (core.convert.FromSame error.Error) residual
        ok (r3, io1)) ⦃ x =>
      x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.write = io.write ∧
      match x.1 with
      | .Ok st => ∃ t', st = mk t' ∧ TransRep Abs t' Hs (ms ++ [bs ch2.val]) ∧
          ∃ r, PlainRecords 0x0303 (bs ch2.val) r ∧
            bs x.2.out.val = bs io.out.val ++ ccsRecord io.ccs_sent ++ r
      | .Err e => e = .BufferFull ∧ outCap < x.2.out.val.length + 2 ^ 14 + 5 ⦄ := by
  step with update_spec hlaw ht (alloc.vec.Vec.deref ch2) (Or.inl hms.1)
    (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hc2) (by omega) as ⟨t', _, ht'⟩
  step with ccs_spec inst io hcap as ⟨r, io1, q1, q2, q3, q4⟩
  cases r with
  | Err e => question; exact ⟨q1, q2, q3, q4.1, by rw [q4.2.1]; omega⟩
  | Ok u =>
  question
  step with send_plaintext_spec inst io1 q1 (alloc.vec.Vec.deref ch2) messages.TLS12
    as ⟨r, io2, s1, s2, s3, _, s4⟩
  cases r with
  | Err e => question; exact ⟨s1, s2.trans q2, s3.trans q3, s4⟩
  | Ok u =>
  question
  obtain ⟨r, hr, hout⟩ := s4
  have hd : (alloc.vec.Vec.deref ch2).val = ch2.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  rw [hd] at ht' hr
  refine ⟨s1, s2.trans q2, s3.trans q3, t', rfl, ht', r, ?_, ?_⟩
  · simpa [messages.TLS12] using hr
  · rw [hout, q4]

/-- `onHelloRetryRequest` as one chain of requirements. -/
theorem onRetry_eq (fresh : Tls.Spec.NamedGroup → Tls.Spec.ClientKey) (h : Tls.Spec.Hello)
    (msg : ByteArray) (b : Tls.Spec.ServerHello) :
    Tls.Spec.onHelloRetryRequest fresh h msg b =
      (Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello h.hello) b).bind fun r =>
      (Tls.Spec.ensure (Tls.Spec.CipherSuite.ofCode? r.cipherSuite).isSome .illegalParameter).bind
        fun _ =>
      (match r.selectedGroup with
        | none => Except.ok (none, h.keys)
        | some c => match Tls.Spec.NamedGroup.ofCode? c with
          | none => Except.error Tls.Spec.AlertDescription.illegalParameter
          | some g => (Tls.Spec.computed (Tls.Spec.clientShare g (fresh g))).bind fun pub =>
              .ok (some (Tls.Spec.KeyShareEntry.mk c pub), [(g, fresh g)])).bind fun x =>
      (Tls.Spec.computed
        (Tls.Spec.encodeClientHello (Tls.Spec.retryHello h.hello r x.1 h.cookieAt)).toOption).bind
        fun ch2 =>
      .ok { hello := Tls.Spec.retryHello h.hello r x.1 h.cookieAt,
            messages := h.messages ++ [msg, ch2],
            keys := x.2, retry := some r } := by
  unfold Tls.Spec.onHelloRetryRequest
  cases Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello h.hello) b with
  | error e => rfl
  | ok r =>
    obtain ⟨c, v, g, k⟩ := r
    cases g with
    | none => rfl
    | some c =>
      cases hg : Tls.Spec.NamedGroup.ofCode? c <;> simp only [Bind.bind, Except.bind, hg] <;>
        cases Tls.Spec.ensure (Tls.Spec.CipherSuite.ofCode? _).isSome .illegalParameter <;>
        first
        | rfl
        | (cases Tls.Spec.computed (Tls.Spec.clientShare _ (fresh _)) <;> rfl)

/-- The request's cookie is the message's. -/
theorem retry_cookie_found {o : Tls.Spec.Offer} {b : Tls.Spec.ServerHello}
    {r : Tls.Spec.RetryRequest} (h : Tls.Spec.checkHelloRetryRequest o b = .ok r) (c : ByteArray)
    (hc : r.cookie = some c) : Tls.Spec.findExtension 44 b.extensions = some (.cookie c) := by
  unfold Tls.Spec.checkHelloRetryRequest at h
  obtain ⟨v, -, h⟩ := except_inv h
  have : (match Tls.Spec.findExtension Tls.Spec.ExtensionType.cookie b.extensions with
      | some (.cookie c) => some c
      | _ => none) = r.cookie := by
    dsimp only at h
    repeat' first
      | (obtain ⟨_, -, h⟩ := except_inv h)
      | split at h
    all_goals (cases h; simp_all)
  rw [← this] at hc
  split at hc
  · rename_i c' hf; cases hc; exact hf
  · cases hc

theorem drop_split {l : List Std.U8} {q r : ByteArray} (h : bs l = q ++ r) :
    bs (l.drop q.size) = r := by
  have h1 := congrArg (fun b : ByteArray => b.data.toList.drop q.size) h
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa [bs, List.map_drop, ← ByteArray.size_data] using h1

theorem none_lens : LensOk handshake.Publics.NONE := by
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [handshake.Publics.NONE]

/-- What a transition on a HelloRetryRequest `msg` gives: the specification's `WAIT_SH` for some
fresh private key, with its ClientHello sent, or a refusal that is the specification's for every
key, or one of the client's own: a bound of its own on `msg`, a call of the provider's that
returned `Err`, a second ClientHello that the specification can't encode either for the key that
the client drew, or no room for a record of it. -/
def RetryStep (inst : provider.Provider P H K E D)
    (Abs : suite.HashAlg → List Std.U8 → H → Prop) (env : handshake.Env P V)
    (io : connection.Io P H K E D) (msg : ByteArray)
    (spec : (Tls.Spec.NamedGroup → Tls.Spec.ClientKey) →
      Except Tls.Spec.AlertDescription Tls.Spec.Hello)
    (x : core.result.Result (handshake.State P H K E D) error.Error × connection.Io P H K E D) :
    Prop :=
  x.2.out.val.length ≤ outCap ∧ x.2.read = io.read ∧ x.2.write = io.write ∧ match x.1 with
  | .Ok st => ∃ fresh h' w', spec fresh = .ok h' ∧ st = .WaitServerHello w' ∧
      HelloRep inst Abs env w' h' ∧ ∃ ch2 r, h'.messages.getLast? = some ch2 ∧
        PlainRecords 0x0303 ch2 r ∧ bs x.2.out.val = bs io.out.val ++ ccsRecord io.ccs_sent ++ r
  | .Err e => ((∀ fresh, Refused (spec fresh) e) ∧ x.2 = io) ∨ (Beyond e msg ∧ x.2 = io) ∨
      (e = .Provider ∧ ProviderFails inst env.p) ∨ (e = .Config ∧ ∃ fresh a, spec fresh = .error a) ∨
      (e = .BufferFull ∧ outCap < x.2.out.val.length + 2 ^ 14 + 5)

theorem hello_retry_request_spec {inst : provider.Provider P H K E D}
    {vinst : verify.Authenticator V P H K E D} {env : handshake.Env P V} (henv : EnvOk env)
    {Abs : suite.HashAlg → List Std.U8 → H → Prop} (hlaw : HashLaw inst env.p Abs)
    (glaw : GenLaw inst env.p) (io : connection.Io P H K E D) (hcap : io.out.val.length ≤ outCap)
    {w : handshake.WaitServerHello P H K E D} {h : Tls.Spec.Hello}
    (hrep : HelloRep inst Abs env w h) (msg : Slice Std.U8) (hmsg : msg.val.length ≤ 2 ^ 32)
    (hhrr : Tls.Spec.isHelloRetryRequest (bs msg.val) = true)
    (hrr : messages.ServerHello) (b : Tls.Spec.ServerHello) (hb : HelloOk hrr b)
    (hr : b.random.size = 32) (hk : helloKind b.random = .helloRetryRequest)
    {ch : alloc.vec.Vec Std.U8} {sa : Option Std.Usize} (hpr : w.prior = .First ch sa) :
    handshake.hello_retry_request inst vinst w env io msg hrr ⦃ x =>
      RetryStep inst Abs env io (bs msg.val)
        (fun fresh => Tls.Spec.onHelloRetryRequest fresh h (bs msg.val) b) x ⦄ := by
  obtain ⟨o, ho, hoo⟩ := hrep.offer
  have hprior := hrep.prior
  rw [hpr] at hprior
  obtain ⟨hret, hmsgs, hchl⟩ := hprior
  obtain ⟨at_, pubs, rfl, hpn, hpne, hhello, hca, ks, hks1, hks2, q, s, post, hks3, hks4, hks5⟩ :=
    hrep.first ch sa hpr
  have b1 := hrep.bounds
  simp only [onRetry_eq]
  unfold handshake.hello_retry_request
  rw [hpr]
  dsimp only
  rw [ho]; simp only [bind_ok]
  step with check_hello_retry_request_spec o hrr b hb hr hk as ⟨r, hc⟩
  rw [hoo] at hc
  cases r with
  | Err e =>
    question
    cases hch : Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello h.hello) b with
    | ok r => rw [hch] at hc; exact hc.elim
    | error a =>
      rw [hch] at hc
      exact ⟨hcap, rfl, rfl, Or.inl ⟨fun _ => ⟨a, rfl, hc⟩, rfl⟩⟩
  | Ok rr =>
  cases hch : Tls.Spec.checkHelloRetryRequest (Tls.Spec.Offer.ofClientHello h.hello) b with
  | error a => rw [hch] at hc; exact hc.elim
  | ok r =>
  rw [hch] at hc
  have hc : RetryOk rr r := hc
  simp only [ok_bind']
  question
  step with suite_from_code_spec rr.cipher_suite as ⟨o1, ho1⟩
  rw [hc.suite] at ho1
  cases o1 with
  | none =>
    dsimp only
    step with illegal_spec as ⟨e, he⟩
    refine ⟨hcap, rfl, rfl, Or.inl ⟨fun _ => ⟨.illegalParameter, ?_, he⟩, rfl⟩⟩
    rw [← ho1]; rfl
  | some cs =>
  have hcs : Tls.Spec.CipherSuite.ofCode? r.cipherSuite = some (specSuite cs) := by rw [← ho1]; rfl
  have hens : (Tls.Spec.CipherSuite.ofCode? r.cipherSuite).isSome = true := by rw [hcs]; rfl
  simp only [ensure_true hens]
  step with SuiteP.hash_spec cs as ⟨alg, halg⟩
  step with after_retry_spec hlaw alg (alloc.vec.Vec.deref ch) msg hhrr
    (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using hchl) hmsg as ⟨t, ht⟩
  rw [halg] at ht
  have hcap2 : 2 ≤ ([bs (alloc.vec.Vec.deref ch).val, bs msg.val] : List ByteArray).length := by simp
  have hfloor : ∀ c, rr.cookie = some c → 1 ≤ c.val.length ∧ c.val.length < 65536 := by
    intro c hcc
    have h1 := retry_cookie_found hch
    have h2 := hc.cookie
    rw [hcc] at h2
    have := cookie_size hb.extensions (h1 _ h2.symm)
    simpa using this
  have hhr : ∀ share, Tls.Spec.retryHello h.hello r share h.cookieAt = _ := fun share => by
    rw [hhello, hca, retry_hello]
  simp only [hhr]
  have hpriorOf : ∀ t' ch2, TransRep Abs t' (specSuite cs).hash
      ([bs (alloc.vec.Vec.deref ch).val, bs msg.val] ++ [ch2]) → ∀ hello keys,
      PriorRep Abs (P := P) (K := K) (E := E) (D := D) (.Retried t'
        { cipher_suite := rr.cipher_suite, version := rr.version, group := rr.group })
        { hello, messages := h.messages ++ [bs msg.val, ch2], keys, retry := some r } := by
    intro t' ch2 ht' hello keys
    refine ⟨r, specSuite cs, rfl, hc.suite, hc.version, hc.group, hcs, ?_, ?_⟩
    · rw [hmsgs]; exact ht'
    · rw [hmsgs]; simp
  have hck : (rr.cookie.map fun c => bs c.val) = r.cookie := hc.cookie
  cases hg : rr.group with
  | none =>
    have hsg : r.selectedGroup = none := by rw [← hc.group, hg]; rfl
    simp only [hsg, ok_bind']
    have hkl : ks.length = pubs.length := by rw [← hks1, List.length_map]
    have hb3 := b1.shares
    have hql : bs ((alloc.vec.Vec.deref ch).val.drop at_.val) = s ++ post := by
      rw [← hks5]; exact drop_split (by rw [hks4, ByteArray.append_assoc])
    have hatl : at_.val ≤ (alloc.vec.Vec.deref ch).val.length := by
      have := congrArg ByteArray.size hks4
      simp only [bs_size, ByteArray.size_append] at this; omega
    step with copy_publics_spec (alloc.vec.Vec.deref ch) w.offer ks (by omega) (by omega) hks2 at_
      hks3 hql hatl handshake.Publics.NONE none_lens as ⟨pu, hpu⟩
    rw [hks1] at hpu
    step with encode_hello_spec henv w.offer b1 pu hpu hpn hpne rr.cookie hfloor as ⟨r1, next, hr1⟩
    cases r1 with
    | Err e =>
      obtain ⟨rfl, hn⟩ := hr1
      rw [hck] at hn
      question
      refine ⟨hcap, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        fun _ => ⟨ByteArray.empty, ByteArray.empty⟩, .internalError, ?_⟩)))⟩
      dsimp only
      cases hc : Tls.Spec.encodeClientHello (builtHello env w.offer (entriesOf w.offer pubs) r.cookie) with
      | ok c => exact (hn c hc).elim
      | error x => rfl
    | Ok val =>
    obtain ⟨ch2, at2⟩ := val
    obtain ⟨henc, ⟨ext, n, hnext⟩, hoffs, -⟩ := hr1
    rw [hck] at henc hoffs
    question
    refine WP.spec_mono (retry_tail_spec hlaw io hcap ht ⟨hcap2, by simp⟩ ch2 (encoded_short henc) (fun t' =>
      .WaitServerHello
        { prior := .Retried t'
            { cipher_suite := rr.cipher_suite, version := rr.version, group := none }
          shares := w.shares
          offer := next })) ?_
    rintro ⟨r, io2⟩ ⟨s1, s2, s3, s4⟩
    refine ⟨s1, s2, s3, ?_⟩
    cases r with
    | Err e => exact Or.inr (Or.inr (Or.inr (Or.inr s4)))
    | Ok st =>
    obtain ⟨t', rfl, ht', r', hr', hout⟩ := s4
    refine ⟨fun _ => ⟨ByteArray.empty, ByteArray.empty⟩,
      { hello := builtHello env w.offer (entriesOf w.offer pubs) r.cookie,
        messages := h.messages ++ [bs msg.val, bs ch2.val], keys := h.keys, retry := some r },
      _, by dsimp only; rw [henc]; rfl, rfl,
      ⟨?_, ?_, hrep.shares, ?_, ?_⟩, bs ch2.val, r', by simp, hr', hout⟩
    · rw [hnext]; exact ⟨b1.suites, b1.groups, b1.shares⟩
    · exact hoffs
    · have := hpriorOf t' _ ht'; rw [hg] at this; exact this _ _
    · intro c a h; cases h
  | some code =>
    have hsg : r.selectedGroup = some code.val := by rw [← hc.group, hg]; rfl
    simp only [hsg]
    step with group_from_code_spec code as ⟨o2, ho2⟩
    cases o2 with
    | none =>
      dsimp only
      step with illegal_spec as ⟨e, he⟩
      refine ⟨hcap, rfl, rfl, Or.inl ⟨fun _ => ⟨.illegalParameter, ?_, he⟩, rfl⟩⟩
      simp only [← ho2, Option.map_none]; rfl
    | some g =>
    simp only [← ho2, Option.map_some]
    step as ⟨x, back, hx, hback⟩
    step with generate_shares_spec glaw (Array.repeat 3#usize g) 1#usize (by simp)
      handshake.Publics.NONE none_lens as ⟨r1, pu, hr1⟩
    cases r1 with
    | Err e =>
      question
      exact ⟨hcap, rfl, rfl, Or.inr (Or.inr (Or.inl hr1))⟩
    | Ok shares =>
    obtain ⟨l, keys, pubs2, hl, hsh, hf, hp, hpu, hgr⟩ := hr1
    question
    have hg0 : (Array.repeat 3#usize g).val = [g, g, g] := by simp [Array.repeat]
    rw [hg0] at hgr
    obtain ⟨k, rfl⟩ : ∃ k, keys = [(specGroup g, k)] := by
      match keys, hgr with
      | [], h => simp at h
      | [(a, k)], h => exact ⟨k, by simp at h; rw [h]⟩
      | _ :: _ :: _, h => simp at h
    obtain ⟨pub, rfl, hpub1, hpub2⟩ : ∃ pub, pubs2 = [pub] ∧
        Tls.Spec.clientShare (specGroup g) k = some pub ∧ 1 ≤ pub.size := by
      cases hp with
      | cons h1 h2 => cases h2; exact ⟨_, rfl, h1⟩
    let o' : handshake.OfferData := { w.offer with share_groups := back code, n_shares := 1#usize }
    have ho' : OfferOk o' := ⟨b1.suites, b1.groups, by simp [o']⟩
    have hent : entriesOf o' [pub] = [⟨code.val, pub⟩] := by
      have hb0 : (back code).val[0]? = some code := by
        rw [hback]
        have := w.offer.share_groups.property
        simp [this]
      have : (back code).val.take 1 = [code] := by
        cases hbv : (back code).val with
        | nil => rw [hbv] at hb0; simp at hb0
        | cons a m => rw [hbv] at hb0; simp at hb0; simp [hb0]
      unfold entriesOf
      rw [show o'.share_groups.val.take o'.n_shares.val = [code] from this]
      rfl
    step with encode_hello_spec henv o' ho' pu hpu (by simp [o']) (by simpa using hpub2) rr.cookie
      hfloor as ⟨r1, next, hr1⟩
    cases r1 with
    | Err e =>
      obtain ⟨rfl, hn⟩ := hr1
      rw [hck, hent] at hn
      question
      refine ⟨hcap, rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun _ => k, .internalError, ?_⟩)))⟩
      dsimp only
      rw [hpub1]
      show (Tls.Spec.computed (Tls.Spec.encodeClientHello (builtHello env o' _ _)).toOption).bind _ = _
      cases hc : Tls.Spec.encodeClientHello (builtHello env o' [⟨code.val, pub⟩] r.cookie) with
      | ok c => exact (hn c hc).elim
      | error x => rfl
    | Ok val =>
    obtain ⟨ch2, at2⟩ := val
    obtain ⟨henc, ⟨ext, n, hnext⟩, hoffs, -⟩ := hr1
    rw [hck, hent] at henc hoffs
    question
    refine WP.spec_mono (retry_tail_spec hlaw io hcap ht ⟨hcap2, by simp⟩ ch2 (encoded_short henc) (fun t' =>
      .WaitServerHello
        { prior := .Retried t'
            { cipher_suite := rr.cipher_suite, version := rr.version, group := some code }
          shares := shares
          offer := next })) ?_
    rintro ⟨r, io2⟩ ⟨s1, s2, s3, s4⟩
    refine ⟨s1, s2, s3, ?_⟩
    cases r with
    | Err e => exact Or.inr (Or.inr (Or.inr (Or.inr s4)))
    | Ok st =>
    obtain ⟨t', rfl, ht', r', hr', hout⟩ := s4
    refine ⟨fun _ => k,
      { hello := builtHello env o' [⟨code.val, pub⟩] r.cookie,
        messages := h.messages ++ [bs msg.val, bs ch2.val], keys := [(specGroup g, k)],
        retry := some r },
      _, ?_, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, bs ch2.val, r', by simp, hr', hout⟩
    · dsimp only
      rw [hpub1]
      show (Tls.Spec.computed (Tls.Spec.encodeClientHello (builtHello env o' _ _)).toOption).bind _ = _
      rw [henc]; rfl
    · rw [hnext]; exact ⟨ho'.suites, ho'.groups, ho'.shares⟩
    · exact hoffs
    · exact ⟨l, by omega, by rw [hsh, hl], hf⟩
    · have := hpriorOf t' _ ht'; rw [hg] at this; exact this _ _
    · intro c a h; cases h

end TlsClient.SessionP
